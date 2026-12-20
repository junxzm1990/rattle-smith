"""Emitting the AnTT side of a generated crate: specs, invariants and proofs.

This is what makes rattle-smith different from a C fuzzer. A random C program
is only a program; a random Rattle program is a program *and a claim about it*.
The generator knows the claim exactly -- it built the code from it -- so it can
write the specification, the loop invariants and a proof skeleton at the same
time, and then ask the compiler whether it agrees.

Three things can come back, and all three are interesting:

  it verifies            the boring, expected answer
  it leaves open goals   the prover is incomplete here, or our spec table is
                         wrong: either way worth a look
  it verifies a mutant   see mutate.py -- that one is a soundness bug
"""

from __future__ import annotations

from typing import Dict, List, Optional, Sequence

from .emit import render
from .ir import (Call, Const, Count, Expr, Filter, Flow, Fold, FnCall, Mutate,
                 Program, Pure, Relate, Shape, Var)
from .ops import I32

# Pasted from skills/rattle/SKILL.md. An AnTT file imports nothing by itself,
# unused imports are harmless, and missing ones are the most common error.
IMPORTS = """from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use
    Bool, Err, List, None, Ok, Option, Result, Some, [], bit_and, bit_or, bit_xor, cond, drop, eqb, false,
    inl, inr, leb, length, ltb, max, min, not, pos, refl, take, true, ℕ, ℤ, ⊤, ◌%◌, ◌&&◌, ◌*◌, ◌*ℤ◌, ◌++◌,
    ◌+◌, ◌+ℤ◌, ◌-◌, ◌-ℤ◌, ◌/◌, ◌<◌, ◌<ℤ◌, ◌>◌, ◌^◌, ◌||◌, ◌↔◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌≤ℤ◌, ◌≥◌, ◌⊎◌
from Rattle.core.specs.Lemmas.Unsafe.Elements use
    at_back, at_bound, at_front, at_set, at_set_other, at_set_same, at_take, drop_next, has_some,
    swap_permutes, take_next
from native.List use
    elements, get_elem?, get_elem?-eq-get_or, get_elem?-eq-none, get_or, lengths, replicate, set
from std.List use Perm, append-nil, append_assoc, map, reverse
use std.List.Perm
from std.Path use ap, subst, sym, ◌∙◌"""

INLINE_CAP = 400


# ---------------------------------------------------------------------------
# Specifications
# ---------------------------------------------------------------------------


def _substitute(expr: Expr, bound: Dict[str, Expr]) -> Expr:
    """Inlines the let-bound variables, so a spec is one closed term."""
    if isinstance(expr, Var):
        return bound.get(expr.name, expr)
    if isinstance(expr, Call):
        from .ir import rebuilt_call
        return rebuilt_call(expr.op, [_substitute(a, bound) for a in expr.args],
                            expr)
    if isinstance(expr, FnCall):
        return FnCall(expr.fn, [_substitute(a, bound) for a in expr.args])
    return expr


def _spec_expr(expr: Expr) -> str:
    """Renders an expression into AnTT, naming other specs for calls."""
    if isinstance(expr, FnCall):
        args = " ".join(_spec_expr(a) for a in expr.args)
        return "({}_spec {})".format(expr.fn, args)
    if isinstance(expr, Call):
        from .ops import OPS
        op = OPS[expr.op]
        parts = []
        for position, arg in enumerate(expr.args):
            if position in op.const_args and isinstance(arg, Const):
                parts.append(str(arg.value))
            else:
                parts.append(_spec_expr(arg))
        return op.antt(*parts)
    return render(expr, "antt")


def _as_antt(ty: str) -> str:
    return "ℤ" if ty == I32 else "ℕ"


def _used_more_than_once(fn: Pure) -> bool:
    """Whether inlining would duplicate a binding.

    Inlining a let that is read twice copies its whole subtree, and the spec
    stops looking anything like the code: the tactic then has to match a
    step-by-step computation against one monolithic term, across calls and
    branches. The compiler left `goal returns` open on exactly that shape. A
    let-chain keeps the spec parallel to the body.
    """
    counts: Dict[str, int] = {name: 0 for name, _ in fn.lets}

    def walk(expr: Expr) -> None:
        if isinstance(expr, Var) and expr.name in counts:
            counts[expr.name] += 1
        for child in expr.children():
            walk(child)

    for _, expr in fn.lets:
        walk(expr)
    walk(fn.result)
    return any(count > 1 for count in counts.values())


def _inlined_size(fn: Pure, cap: int) -> int:
    """How big the inlined spec *would* be, without building it.

    `INLINE_CAP` was checked against `whole.size()` -- but `whole` is the
    fully substituted tree, so the check happened only after paying to build
    the very thing it was meant to prevent. With bindings that read earlier
    bindings the expansion is exponential, and a 716-node function took over a
    hundred seconds to turn into a spec, with the cap sitting right there
    unable to help. The guard was after the cost.

    This counts the same number bottom-up instead, reusing each binding's
    count, and saturates at `cap` so an exponential case is cheap to reject.
    """
    counted: Dict[str, int] = {}

    def size_of(expr: Expr) -> int:
        if isinstance(expr, Var) and expr.name in counted:
            return counted[expr.name]
        total = 1
        for child in expr.children():
            total += size_of(child)
            if total > cap:
                return cap + 1
        return total

    for name, expr in fn.lets:
        counted[name] = min(size_of(expr), cap + 1)
    return size_of(fn.result)


def pure_spec(fn: Pure, style: str = "inline") -> str:
    arrows = " → ".join([_as_antt(p.ty) for p in fn.params] + [_as_antt(fn.ret)])
    head = "{}_spec {}".format(fn.name, " ".join(p.name for p in fn.params))
    # Decided before substituting, never after.
    too_big = _inlined_size(fn, INLINE_CAP) > INLINE_CAP
    if style == "let" or too_big or _used_more_than_once(fn):
        lines = []
        for name, expr in fn.lets:
            # Not always ℕ: a signed function's locals are ℤ, and the compiler
            # says so -- "expected type `ℕ`, but this has type `ℤ`".
            lines.append("  let {} : {} = {} in".format(
                name, _as_antt(expr.ty), _spec_expr(expr)))
        lines.append("  {}".format(_spec_expr(fn.result)))
        body = "\n".join(lines)
        return "abbrev pub {}_spec : {}\n{} =\n{}".format(fn.name, arrows, head, body)
    bound: Dict[str, Expr] = {}
    for name, expr in fn.lets:
        bound[name] = _substitute(expr, bound)
    whole = _substitute(fn.result, bound)
    return "abbrev pub {}_spec : {}\n{} = {}".format(
        fn.name, arrows, head, _spec_expr(whole))


def fold_spec(fn: Fold) -> str:
    step = _spec_expr(fn.step)
    return ("abbrev pub {name}_spec : ℕ → List ℕ → ℕ\n"
            "{name}_spec {acc} [] = {acc}\n"
            "{name}_spec {acc} ({item} ∷ rest) = {name}_spec {step} rest").format(
                name=fn.name, acc=fn.acc, item=fn.item, step=step)


def filter_spec(fn: Filter) -> str:
    return ("abbrev pub {name}_spec : List ℕ → List ℕ\n"
            "{name}_spec [] = []\n"
            "{name}_spec ({item} ∷ rest) = cond {keep} [ {emit} ] [] ++ {name}_spec rest").format(
                name=fn.name, item=fn.item,
                keep=_spec_expr(fn.keep), emit=_spec_expr(fn.emit))


def mutate_spec(fn: Mutate) -> str:
    return "abbrev pub {name}_spec : ℕ → ℕ → ℕ\n{name}_spec {old} {extra} = {step}".format(
        name=fn.name, old=fn.value, extra=fn.extra, step=_spec_expr(fn.step))


def count_spec(fn: Count) -> str:
    """A helper that recurs on the remaining count, and the spec that starts it.

    Recursion in AnTT is structural, so the loop's specification counts down on
    a ℕ rather than up to the limit. That is also what makes the invariant
    propagate: `go (limit - i) i acc` is the same term before and after a step.
    """
    return ("abbrev pub {name}_go : ℕ → ℕ → ℕ → ℕ\n"
            "{name}_go zero _ {acc} = {acc}\n"
            "{name}_go (suc n) {index} {acc} = {name}_go n ({index} + 1) {step}\n"
            "\n"
            "abbrev pub {name}_spec : ℕ → ℕ → ℕ\n"
            "{name}_spec {limit} {seed} = {name}_go {limit} 0 {seed}").format(
                name=fn.name, acc=fn.acc, index=fn.index, limit=fn.limit,
                seed=fn.seed, step=_spec_expr(fn.step))


def spec_of(fn, style: str = "inline") -> str:
    if isinstance(fn, (Shape, Flow)):
        # Only generated without contracts, so there is nothing to say here.
        return ""
    if isinstance(fn, Relate):
        # Its contract is written out in the clause itself: nothing to define.
        return ""
    from .floats import Floats as _Floats
    from .wide import Wide as _Wide
    from .narrow import Narrow as _Narrow
    from .simd import Simd as _Simd
    if isinstance(fn, (_Narrow, _Simd)):
        return False
    if getattr(fn, "kind", "") == "bits":
        return ""
    if isinstance(fn, (_Floats, _Wide)):
        # A `MaybeNan<f64>` function states nothing and raises no goal, so it
        # has no spec to define. A plain `f64` one only ever appears in a crate
        # without contracts, where this is not reached at all. A `u64` one
        # wraps throughout, so it raises nothing either.
        return ""
    if isinstance(fn, Count):
        return count_spec(fn)
    if isinstance(fn, Mutate):
        return mutate_spec(fn)
    if isinstance(fn, Pure):
        return pure_spec(fn, style)
    if isinstance(fn, Fold):
        return fold_spec(fn)
    if isinstance(fn, Filter):
        return filter_spec(fn)
    raise TypeError(fn)


# Schemas that are a `Pure` in shape but claim nothing, so `isinstance` cannot
# tell them apart. Two additions to `states_a_spec` were made by a `replace`
# that silently matched nothing -- `Narrow` and `Simd` were both classified as
# claiming for a while, which would have let a claiming caller name a spec that
# was never defined. `test_spec_emission_matches_the_predicate` now checks the
# invariant directly for every schema the generator can produce, so a miss is
# caught rather than noticed.
SILENT_KINDS = frozenset({"bits"})


def states_a_spec(fn) -> bool:
    """Whether `fn` defines a `NAME_spec` that its contract then states.

    A schema that writes no contract has nothing to define: `Relate` puts its
    claim in the clause itself, `Shape`/`Flow` have no AnTT spelling for a
    struct or a mutable local, and a `Floats` function states nothing because
    `MaybeNan` raises no goal. The mutation oracle needs the same answer -- a
    mutant of a function that claims nothing proves nothing when it is
    rejected, and reports a false `UNSOUND` when it is not.
    """
    from .ir import Flow as _Flow, Relate as _Relate, Shape as _Shape
    from .floats import Floats as _Floats
    from .narrow import Narrow as _Narrow
    from .simd import Simd as _Simd
    from .wide import Wide as _Wide
    if getattr(fn, "kind", "") in SILENT_KINDS:
        # A `Pure` in shape, but it states nothing: the operators it is built
        # from have no AnTT spelling, so there is no spec to write.
        return False
    return not isinstance(fn, (_Relate, _Shape, _Flow, _Floats, _Wide,
                               _Narrow, _Simd))


def specs_file(prog: Program, style: str = "inline") -> str:
    if not prog.contracts:
        # Nothing claims anything, so there is nothing to define.
        return "-- rattle-smith seed {}: no contracts\n".format(prog.seed)
    parts = ["-- rattle-smith seed {}".format(prog.seed), "", IMPORTS]
    parts.extend(_core_imports(prog))
    parts.append("")
    for fn in prog.functions:
        text = spec_of(fn, style)
        if text:
            parts.append(text)
            parts.append("")
    return "\n".join(parts)


# ---------------------------------------------------------------------------
# Invariants
# ---------------------------------------------------------------------------


def _uses(prog: Program, names) -> bool:
    """Whether any expression in the program uses one of these operators."""
    found = [False]

    def walk(expr) -> None:
        if isinstance(expr, Call):
            if expr.op in names:
                found[0] = True
            for child in expr.children():
                walk(child)
        elif isinstance(expr, FnCall):
            for child in expr.children():
                walk(child)

    for fn in prog.functions:
        for root in _expressions_of(fn):
            walk(root)
    return found[0]


def _expressions_of(fn):
    if isinstance(fn, (Pure, Relate)):
        from .shapes import step_expr
        return [step_expr(s) for s in fn.lets] + [fn.result]
    if isinstance(fn, (Fold, Mutate, Count)):
        return [fn.step]
    if isinstance(fn, Filter):
        return [fn.keep, fn.emit]
    return []


def _core_imports(prog: Program) -> List[str]:
    """The core specs a generated crate needs, and only those it needs.

    An unused import is harmless, but a *wrong* one is not, so each of these
    only appears when the program actually uses the operator that needs it --
    which keeps a failure pointing at the operator that caused it.
    """
    out = []
    if _has_signed(prog):
        out.append("from Rattle.core.specs.Numbers.Int use wrapped")
    bits = [name for name in ("count_ones", "rotate_left") if _uses(prog, {name})]
    if bits:
        out.append("from Rattle.core.specs.Numbers.Bits use {}".format(
            ", ".join(bits)))
    return out


def _has_signed(prog: Program) -> bool:
    return any(isinstance(fn, Pure)
               and (fn.ret == I32 or any(p.ty == I32 for p in fn.params))
               for fn in prog.functions)


def invariant_of(fn) -> Optional[str]:
    """The loop invariant for a schema, or None when the schema has no loop.

    A left fold's invariant propagates by definition -- `spec acc rest` is the
    same term before and after one step -- so no lemma is needed. The filter's
    does need the append lemma below, exactly as the skill's `below` example.
    """
    if isinstance(fn, Fold):
        body = ("fold-spec now.{acc} now.{item}-iterator ≡ "
                "fold-spec now.init_{acc} now.items.now").replace(
                    "fold-spec", fn.name + "_spec").format(acc=fn.acc, item=fn.item)
        return "abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}\n{name} = record {{\n  loop-{item} = λ now. {body};\n}}".format(
            name=fn.name, item=fn.item, body=body)
    if isinstance(fn, Count):
        # The bound is part of the invariant because `i = i + 1` has to be
        # proved not to overflow, and nothing outside the loop says so.
        body = ("(now.{index} ≤ now.{limit}) × ({name}_go (now.{limit} - now.{index}) "
                "now.{index} now.{acc} ≡ {name}_go now.{limit} 0 now.{seed})").format(
                    name=fn.name, index=fn.index, limit=fn.limit, acc=fn.acc,
                    seed=fn.seed)
        return ("abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}\n"
                "{name} = record {{\n  loop-{index} = λ now. {body};\n"
                "  loop-{index}-measure = λ now. now.{limit} - now.{index};\n}}").format(
                    name=fn.name, index=fn.index, limit=fn.limit, body=body)
    if isinstance(fn, Filter):
        body = "now.out ++ {name}_spec now.{item}-iterator ≡ {name}_spec now.items.now".format(
            name=fn.name, item=fn.item)
        return "abbrev pub {name} {{𝓁}} : {name}-given {{𝓁, _}}\n{name} = record {{\n  loop-{item} = λ now. {body};\n}}".format(
            name=fn.name, item=fn.item, body=body)
    return None


def invariants_file(prog: Program) -> str:
    if not prog.contracts:
        return ""
    looping = [fn for fn in prog.functions if invariant_of(fn) is not None]
    if not looping:
        return ""
    given = ", ".join("{}-given".format(fn.name) for fn in looping)
    names = []
    for fn in looping:
        names.append("{}_spec".format(fn.name))
        if isinstance(fn, Count):
            names.append("{}_go".format(fn.name))
    specs = ", ".join(names)
    parts = [
        "from RattleGenerated.Prelude use ThisTarget",
        "mod invariants ⦃this_target : ThisTarget⦄ where",
        "",
        "from Rattle.{}.crate.given use {}".format(prog.crate, given),
        "from Rattle.{}.specs use {}".format(prog.crate, specs),
        IMPORTS,
        "",
    ]
    for fn in looping:
        parts.append(invariant_of(fn))
        parts.append("")
    return "\n".join(parts)


# ---------------------------------------------------------------------------
# Proofs
# ---------------------------------------------------------------------------


def append_lemma(fn: Filter) -> str:
    """`spec (xs ++ ys) ≡ spec xs ++ spec ys`, by induction on xs."""
    name = "{}_spec-append".format(fn.name)
    return ("pub {name} : (xs ys : List ℕ) → {spec} (xs ++ ys) ≡ {spec} xs ++ {spec} ys\n"
            "{name} [] _ = refl\n"
            "{name} (x ∷ xs) ys = grind (append_assoc, {name} xs ys)").format(
                name=name, spec=fn.name + "_spec")


def _needs_bit_lemmas(prog: Program) -> bool:
    """Whether a goal here will need bit-level reasoning.

    A relational bound over `bit_or`/`bit_xor`/`bit_and` is true but not
    obvious: the compiler left `⟦result ≤ 127⟧` open on exactly such a function.
    The skill names the remedy -- `digit_laws` and `bit_laws` from
    `native.Bits` -- so they go in the rule set when the program can reach it.
    """
    return _uses(prog, {"bit_and", "bit_or", "bit_xor", "bit_not", "shl_k",
                        "shr_k", "wrapping_shl", "count_ones", "rotate_left"})


def proofs_file(prog: Program) -> str:
    if not prog.contracts:
        # No specs are written, but a spec-less program can still carry
        # obligations from its operators -- a widening `as u32` wants its
        # value below 2^32, which is true but needs discharging before the
        # build gets a verdict. The library's `auto` tactic, named as the
        # default, tries every such goal. A *false* obligation (the UB of a
        # narrowing cast out of range) stays open, which is correct: `auto`
        # discharges what holds and refuses what doesn't.
        return ("-- rattle-smith seed {}: no contracts; auto discharges "
                "operator obligations\n"
                "pub from Rattle.core.specs.Lemmas.Auto use auto as "
                "default_tactic\n").format(prog.seed)
    filters = [fn for fn in prog.functions if isinstance(fn, Filter)]
    rules = ["auto", "with_elements", "with_lists", "with_powers",
             "append-nil", "append_assoc"]
    if _needs_bit_lemmas(prog):
        rules += ["bit_laws", "digit_laws"]
    rules += ["{}_spec-append".format(fn.name) for fn in filters]
    parts = [
        "from RattleGenerated.Prelude use ThisTarget",
        "mod proofs ⦃this_target : ThisTarget⦄ where",
        "",
        "from Rattle.core.specs.Lemmas.Auto use auto, with_elements, with_lists, with_powers",
    ]
    named = [fn for fn in prog.functions if states_a_spec(fn)]
    if named:
        parts.append("from Rattle.{}.specs use {}".format(
            prog.crate, ", ".join("{}_spec".format(fn.name) for fn in named)))
    parts.append(IMPORTS)
    parts.extend(_core_imports(prog))
    if _needs_bit_lemmas(prog):
        parts.append("from native.Bits use bit_laws, digit_laws")
    parts.append("")
    for fn in filters:
        parts.append(append_lemma(fn))
        parts.append("")
    parts.append("pub ruleset default_tactic = ({})".format(", ".join(rules)))
    parts.append("")
    return "\n".join(parts)
