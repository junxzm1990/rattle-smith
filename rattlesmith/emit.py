"""Rendering the IR as Rattle or as Rust.

The two dialects differ only in the header and in whether contracts are
printed, so the same walk serves both. Keeping them this close is the point:
the Rust rendering is the twin compiler's copy of the same program, which gives
a second opinion on every value the Rattle one computes.
"""

from __future__ import annotations

from typing import List, Optional, Sequence

from .ir import (Call, CallSite, Const, Count, Expr, Filter, Flow, Fold,
                 FnCall, GlobalGet, Mutate, Param, Program, Pure, Recurse,
                 Relate, Shape, Var)
from .shapes import (Arm, Build, Choose, Field, MakeEnum, MakeStruct, Match,
                     Project, Unpack, declarations, render_pattern,
                     spell_build, spell_project)
from .ops import BOOL, I32, I32_MAX, OPS, U32, U64

HEADER_RATTLE = '#![targets("x86_64-linux")]\n#![allow(unused_parens)]\n'
HEADER_RUST = ("#![allow(unused_parens, unused_mut, unused_variables, "
               "unused_assignments, dead_code)]\n")

PRELUDE_RATTLE = '''
#[total]
fn mix(h: u64, v: u64) -> u64 {
    (h ^ v).wrapping_mul(0x0000_0100_0000_01b3)
}

#[total]
fn fold_slice(items: &[u32], init: u64) -> u64 {
    let mut h: u64 = init;
    for &e in items {
        h = mix(h, e as u64);
    }
    h
}
'''

PRELUDE_RUST = PRELUDE_RATTLE.replace("#[total]\n", "")
PRELUDE_PARTIAL = PRELUDE_RATTLE.replace("#[total]\n", "")


# How integer literals are spelled. Set by `restyled`, never by hand: the same
# program re-rendered in another style has to compile and print the same
# checksum, which is what `rsmith restyle` checks. It lives here rather than
# being threaded through `render` because every one of its dozen callers would
# have to carry a purely cosmetic argument.
_STYLE = "plain"


def restyled(style: str):
    """A context manager that renders literals in `style`."""
    import contextlib

    @contextlib.contextmanager
    def chosen():
        global _STYLE
        was = _STYLE
        _STYLE = style
        try:
            yield
        finally:
            _STYLE = was

    return chosen()


def _lit(value: int, ty: str) -> str:
    """A literal in the current style, for the places that build one directly.

    `main`'s call arguments are formatted here rather than through `render`, so
    without this the literal styles reached almost nothing: on a typical seed
    every literal in the file is a call argument, and `hex` produced a file
    identical to `plain`.
    """
    from .restyle import const_text
    return const_text(value, ty, _STYLE)


def render(expr: Expr, dialect: str) -> str:
    if isinstance(expr, GlobalGet):
        return "{}.load(Ordering::Relaxed)".format(expr.name)
    if isinstance(expr, Build):
        return spell_build(expr, dialect,
                           [render(p, dialect) for p in expr.parts])
    if isinstance(expr, Project):
        return spell_project(expr, dialect, render(expr.value, dialect))
    if isinstance(expr, MakeStruct):
        inner = ", ".join("{}: {}".format(name, render(e, dialect))
                          for name, e in expr.fields)
        return "{} {{ {} }}".format(expr.struct, inner)
    if isinstance(expr, Field):
        return "{}.{}".format(render(expr.value, dialect), expr.name)
    if isinstance(expr, MakeEnum):
        if not expr.variant.fields:
            return "{}::{}".format(expr.enum, expr.variant.name)
        parts = [render(a, dialect) for a in expr.args]
        if expr.variant.record:
            inner = ", ".join("{}: {}".format(f, p)
                              for f, p in zip(expr.variant.fields, parts))
            return "{}::{} {{ {} }}".format(expr.enum, expr.variant.name, inner)
        return "{}::{}({})".format(expr.enum, expr.variant.name, ", ".join(parts))
    if isinstance(expr, Choose):
        return "(if {} {{ {} }} else {{ {} }})".format(
            render(expr.cond, dialect), render(expr.left, dialect),
            render(expr.right, dialect))
    if isinstance(expr, Match):
        arms = []
        for arm in expr.arms:
            pattern = render_pattern(expr.enum_name, arm.variant, arm.binds)
            arms.append("        {} => {},".format(pattern,
                                                   render(arm.body, dialect)))
        return "match {} {{\n{}\n    }}".format(
            render(expr.scrutinee, dialect), "\n".join(arms))
    if isinstance(expr, Const):
        if expr.ty == BOOL:
            return "true" if expr.value else "false"
        if dialect == "antt":
            # A contract sees an `i32` as a ℤ, where `pos` lifts a ℕ into one.
            return "(pos {})".format(expr.value) if expr.ty == I32 else str(expr.value)
        from .restyle import const_text
        return const_text(expr.value, expr.ty, _STYLE)
    if isinstance(expr, Var):
        return expr.name
    if isinstance(expr, FnCall):
        args = ", ".join(render(a, dialect) for a in expr.args)
        return "{}({})".format(expr.fn, args)
    if isinstance(expr, Call):
        op = OPS[expr.op]
        parts = []
        for position, arg in enumerate(expr.args):
            text = render(arg, dialect)
            if position in op.const_args and isinstance(arg, Const):
                text = str(arg.value)  # shift amounts and divisors are plain
            if _STYLE == "parens":
                # Redundant brackets around every operand. Declared as a style
                # before it was implemented, which made its rendering identical
                # to `plain` -- a sixth of the renderings compared a file with
                # itself and reported agreement.
                text = "({})".format(text)
            parts.append(text)
        return op.spell(dialect, parts)
    raise TypeError(expr)


def _signature(fn, dialect: str) -> str:
    from .floats import Floats as _Floats
    from .wide import Wide as _Wide
    from .simd import Simd as _Simd
    if isinstance(fn, _Simd):
        args = ", ".join("{}: u32".format(p.name) for p in fn.params)
        return "pub fn {}({}) -> u32".format(fn.name, args)
    from .narrow import Narrow as _Narrow
    if isinstance(fn, _Narrow):
        # `u32` in and `u32` out, with the narrowing done inside. That is what
        # lets it be called from an ordinary expression; see `narrow.render`.
        args = ", ".join("{}: u32".format(p.name) for p in fn.params)
        return "pub fn {}({}) -> u32".format(fn.name, args)
    if isinstance(fn, _Wide):
        args = ", ".join("{}: u32".format(p.name) for p in fn.params)
        return "pub fn {}({}) -> u64".format(fn.name, args)
    if isinstance(fn, _Floats):
        args = ", ".join("{}: u32".format(p.name) for p in fn.params)
        return "pub fn {}({}) -> {}".format(fn.name, args, fn.spell(dialect))
    if isinstance(fn, Pure):
        args = ", ".join("{}: {}".format(p.name, p.ty) for p in fn.params)
        return "pub fn {}({}) -> {}".format(fn.name, args, fn.ret)
    if isinstance(fn, Fold):
        return "pub fn {}(items: &[u32], {}: u32) -> u32".format(fn.name, _init(fn))
    if isinstance(fn, Flow):
        # A parameter that gets assigned has to be declared `mut`, in both
        # dialects. Which ones those are is a property of the body.
        changed = _reassigned(fn.body)
        args = ", ".join("{}{}: {}".format("mut " if p.name in changed else "",
                                           p.name, p.ty) for p in fn.params)
        return "pub fn {}({}) -> {}".format(fn.name, args, fn.ret)
    if isinstance(fn, (Relate, Shape)):
        args = ", ".join("{}: {}".format(p.name, p.ty) for p in fn.params)
        return "pub fn {}({}) -> {}".format(fn.name, args, fn.ret)
    if isinstance(fn, Recurse):
        return "pub fn {}({}: u32, {}: u32) -> u32".format(
            fn.name, fn.counter, fn.carried)
    if isinstance(fn, Count):
        return "pub fn {}({}: u32, {}: u32) -> u32".format(
            fn.name, fn.limit, fn.seed)
    if isinstance(fn, Mutate):
        return "pub fn {}({}: &mut u32, {}: u32)".format(
            fn.name, fn.pointer, fn.extra)
    if isinstance(fn, Filter):
        return "pub fn {}(items: &[u32]) -> Vec<u32>".format(fn.name)
    if getattr(fn, "kind", "") == "traits":
        args = ", ".join("{}: {}".format(p.name, p.ty) for p in fn.params)
        return "pub fn {}({}) -> {}".format(fn.name, args, fn.ret)
    if getattr(fn, "kind", "") == "infer":
        return "pub fn {}(seed: {}) -> u32".format(fn.name, fn.width)
    if getattr(fn, "kind", "") == "generic":
        return "pub fn {}() -> u32".format(fn.name)
    raise TypeError(fn)


def _reassigned(stmts) -> set:
    """Names that are assigned somewhere in these statements."""
    from .flow import Assign, If, Let, While
    found = set()
    for stmt in stmts:
        if isinstance(stmt, Assign):
            found.add(stmt.name)
        elif isinstance(stmt, If):
            found |= _reassigned(stmt.then) | _reassigned(stmt.otherwise)
        elif isinstance(stmt, While):
            found |= _reassigned(stmt.body)
    # Deliberately not subtracting shadowed names: a parameter assigned before
    # it is shadowed still needs `mut`, and an unnecessary `mut` is only a
    # warning while a missing one is an error.
    return found


def _init(fn: Fold) -> str:
    return "init_" + fn.acc


def _contract(fn, dialect: str, contracts: bool = True) -> List[str]:
    if dialect != "rattle" or not contracts:
        return []
    from .antt import states_a_spec
    from .ir import Relate as _Relate
    if not states_a_spec(fn) and not isinstance(fn, _Relate):
        # It defines no `NAME_spec`, so it cannot state `result ≡ specs.NAME_spec`.
        # `bits` is the case that needs saying: it is a `Pure` in shape, so the
        # branch below would happily write a clause naming a spec that was
        # never defined -- "module .. has no bits8_spec that can be named from
        # here". `Relate` is the exception, writing its claim inline instead.
        return []
    lines = []
    if isinstance(fn, Pure):
        for p in fn.params:
            if p.bound is None:
                continue
            if p.ty == I32:
                lines.append("    requires {{ pos 0 ≤ℤ {} × {} ≤ℤ pos {} }}".format(
                    p.name, p.name, p.bound))
            else:
                lines.append("    requires {{ {} < {} }}".format(p.name, p.bound))
        spec_args = " ".join(p.name for p in fn.params)
        lines.append("    ensures {{ result ≡ specs.{}_spec {} }}".format(fn.name, spec_args))
    elif isinstance(fn, Fold):
        lines.append("    ensures {{ result ≡ specs.{}_spec {} items.now }}".format(
            fn.name, _init(fn)))
    elif isinstance(fn, Relate):
        for p in fn.params:
            if p.bound is not None:
                lines.append("    requires {{ {} < {} }}".format(p.name, p.bound))
        lines.append("    ensures bounds {{ {} }}".format(
            " × ".join(c.antt for c in fn.claims)))
    elif isinstance(fn, Count):
        lines.append("    requires {{ {} < {} }}".format(fn.limit, fn.bound))
        lines.append("    ensures {{ result ≡ specs.{}_spec {} {} }}".format(
            fn.name, fn.limit, fn.seed))
    elif isinstance(fn, Mutate):
        lines.append("    ensures {{ {}.new ≡ specs.{}_spec {}.old {} }}".format(
            fn.pointer, fn.name, fn.pointer, fn.extra))
    elif isinstance(fn, Filter):
        lines.append("    ensures {{ result ≡ specs.{}_spec items.now }}".format(fn.name))
    return lines


def _hint(name: str, expr: Expr, contracts: bool, dialect: str) -> List[str]:
    """`prove!` the interval of a local, so the prover gets the chain in steps.

    The generator's interval analysis reasons across a whole expression tree;
    the tactic reasons locally and will not chain six steps of exact arithmetic
    to see that `1135646105 ≤ v19`. Stating each local's bounds where they are
    still one step away turns one unreachable goal into several easy ones. The
    guide's own advice: "If several goals need the same fact, state it once in
    the function's body with `prove!`."
    """
    if dialect != "rattle" or not contracts:
        return []
    if getattr(expr, "bit_derived", False):
        return []          # that bound is not provable; see ir.BIT_DERIVED
    if expr.ty == I32:
        # Signed lets got no hint at all, because this returned early on any
        # type but `u32`. Exact *unsigned* arithmetic is provable precisely
        # *because* of these hints -- so the moment `mul_exact_i` could be
        # generated it was certain to leave `goal overflow_mul-w17 : InRange
        # (int_sort i32) (w16 *ℤ w15)` open, which is what campaign 9 found.
        #
        # Only the `pos` spelling is confirmed (by the `signed_bound` probe),
        # so a bound is stated only while it stays non-negative. An interval
        # that reaches below zero gets no hint, and `ir` refuses to let such a
        # value license exact signed arithmetic in the first place.
        if expr.lo < 0:
            return []
        parts = []
        if expr.lo > 0:
            parts.append("pos {} ≤ℤ {}".format(expr.lo, name))
        if expr.hi < I32_MAX:
            parts.append("{} ≤ℤ pos {}".format(name, expr.hi))
        if not parts:
            return []
        return ["    prove! {{ {} }};".format(" × ".join(parts))]
    if expr.ty != U32:
        return []
    parts = []
    if expr.lo > 0:
        parts.append("{} ≤ {}".format(expr.lo, name))
    if expr.hi < 0xFFFF_FFFF:
        parts.append("{} ≤ {}".format(name, expr.hi))
    if not parts:
        return []
    return ["    prove! {{ {} }};".format(" × ".join(parts))]


def _body(fn, dialect: str, contracts: bool = True) -> List[str]:
    lines = []
    from . import floats as _f
    from . import wide as _w
    from . import simd as _s
    if isinstance(fn, _s.Simd):
        if dialect == "rattle":
            for name, expr in fn.lets:
                lines.append("    let {}: {} = {};".format(
                    name, fn.vector, _s.render(expr, dialect, fn.lanes)))
            lines.append("    let whole: {} = {};".format(
                fn.vector, _s.render(fn.result, dialect, fn.lanes)))
            lines.append("    let parts: [u32; {}] = whole.to_array();".format(
                fn.lanes))
            lines.append("    let mut out: u32 = 0;")
            lines.append("    for lane in parts {")
            lines.append("        out = (out ^ lane).wrapping_mul(16777619);")
            lines.append("    }")
            lines.append("    out")
            return lines
        # The twin has no vectors -- `std::simd` is nightly -- so it does the
        # same computation one lane at a time. That is the oracle, not a
        # workaround: see `simd.scalar_lines`.
        return _s.scalar_lines(fn)
    from . import narrow as _n
    if isinstance(fn, _n.Narrow):
        for name, expr in fn.lets:
            lines.append("    let {}: {} = {};".format(
                name, fn.width, _n.render(expr, dialect, fn.width)))
        lines.append("    ({}) as u32".format(
            _n.render(fn.result, dialect, fn.width)))
        return lines
    if isinstance(fn, _w.Wide):
        for name, expr in fn.lets:
            lines.append("    let {}: u64 = {};".format(
                name, _w.render(expr, dialect)))
        lines.append("    {}".format(_w.render(fn.result, dialect)))
        return lines
    if isinstance(fn, _f.Floats):
        ty = fn.spell(dialect)
        for name, expr in fn.lets:
            lines.append("    let {}: {} = {};".format(
                name, ty, _f.render(expr, dialect, fn.nan, fn.width)))
        lines.append("    {}".format(
            _f.render(fn.result, dialect, fn.nan, fn.width)))
        return lines
    if isinstance(fn, Pure):
        for name, expr in fn.lets:
            lines.append("    let {}: {} = {};".format(name, expr.ty, render(expr, dialect)))
            lines.extend(_hint(name, expr, contracts, dialect))
        lines.append("    {}".format(render(fn.result, dialect)))
    elif isinstance(fn, Fold):
        lines.append("    let mut {}: u32 = {};".format(fn.acc, _init(fn)))
        lines.append("    for &{} in items {{".format(fn.item))
        lines.append("        {} = {};".format(fn.acc, render(fn.step, dialect)))
        lines.append("    }")
        lines.append("    {}".format(fn.acc))
    elif isinstance(fn, Flow):
        from . import flow as flow_mod
        lines.extend(flow_mod.emit(fn.body, render, dialect))
        lines.append("    {}".format(render(fn.result, dialect)))
    elif getattr(fn, "kind", "") == "traits":
        from . import traits as traits_mod
        lines.extend(traits_mod.body(fn, dialect, render))
    elif getattr(fn, "kind", "") == "infer":
        from . import infer as infer_mod
        lines.extend(infer_mod.render(fn))
    elif getattr(fn, "kind", "") == "generic":
        from . import generic as generic_mod
        lines.extend(generic_mod.render(fn))
    elif isinstance(fn, Shape):
        for step in fn.lets:
            if isinstance(step, Unpack):
                lines.append("    {}".format(
                    step.spell(dialect, render(step.value, dialect))))
                continue
            name, expr = step
            spelled = (expr.ty if dialect == "rattle"
                       else expr.ty.replace("<T: Drop>", "<T>"))
            lines.append("    let {}: {} = {};".format(name, spelled,
                                                       render(expr, dialect)))
        lines.append("    {}".format(render(fn.result, dialect)))
    elif isinstance(fn, Relate):
        for name, expr in fn.lets:
            lines.append("    let {}: {} = {};".format(name, expr.ty,
                                                       render(expr, dialect)))
        lines.append("    let {}: {} = {};".format(fn.outcome, fn.ret,
                                                   render(fn.result, dialect)))
        if dialect == "rust":
            # The -O0 twin checks every claim the contract makes. Our names are
            # all `aN`/`vN`, so no argument can contain the word `result`.
            for claim in fn.claims:
                lines.append("    debug_assert!({});".format(
                    claim.rust.replace("result", fn.outcome)))
        lines.append("    {}".format(fn.outcome))
    elif isinstance(fn, Recurse):
        lines.append("    if {} == 0 {{".format(fn.counter))
        lines.append("        {}".format(fn.carried))
        lines.append("    } else {")
        lines.append("        {}({}.wrapping_sub(1), {})".format(
            fn.name, fn.counter, render(fn.step, dialect)))
        lines.append("    }")
    elif isinstance(fn, Count):
        lines.append("    let mut {}: u32 = 0;".format(fn.index))
        lines.append("    let mut {}: u32 = {};".format(fn.acc, fn.seed))
        lines.append("    while {} < {} {{".format(fn.index, fn.limit))
        lines.append("        {} = {};".format(fn.acc, render(fn.step, dialect)))
        # `+` leaves an overflow goal. With contracts the `requires` and the
        # loop invariant discharge it; without them nothing can, so the
        # counter wraps instead -- which it never actually does, since the
        # call site bounds the limit well below 2^32.
        if dialect == "rattle" and not contracts:
            lines.append("        {} = {}.wrapping_add(1);".format(fn.index, fn.index))
        else:
            lines.append("        {} = {} + 1;".format(fn.index, fn.index))
        lines.append("    }")
        lines.append("    {}".format(fn.acc))
    elif isinstance(fn, Mutate):
        # Reading the old value into a local keeps the spec and the code the
        # same shape, and keeps `*x` out of the middle of an expression.
        lines.append("    let {}: u32 = *{};".format(fn.value, fn.pointer))
        lines.append("    *{} = {};".format(fn.pointer, render(fn.step, dialect)))
    elif isinstance(fn, Filter):
        lines.append("    let mut out: Vec<u32> = Vec::new();")
        lines.append("    for &{} in items {{".format(fn.item))
        lines.append("        if {} {{".format(render(fn.keep, dialect)))
        lines.append("            out.push({});".format(render(fn.emit, dialect)))
        lines.append("        }")
        lines.append("    }")
        lines.append("    out")
    return lines


def function(fn, dialect: str, contracts: bool = True) -> str:
    lines = []
    # `#[total]` is a claim, and a claim needs something behind it: a function
    # with a `while` loop needs a termination measure to prove it. A schema
    # that states no spec and writes no clause has neither, so marking it
    # `#[total]` asks the prover for something nothing supplies.
    #
    # Decided from the function rather than from a list of kinds, so the next
    # silent schema gets this right without being added anywhere: if it writes
    # no clause and defines no spec, it makes no claim at all. `Relate` is the
    # case that makes the distinction necessary -- it defines no spec but does
    # write `ensures bounds`, so it is claiming and keeps its mark.
    if contracts and dialect == "rattle":
        from .antt import states_a_spec
        if not states_a_spec(fn) and not _contract(fn, dialect, contracts):
            contracts = False
    if dialect == "rattle" and contracts:
        # `#[total]` is a claim that needs proving. Without contracts we make no
        # claim at all: a function with no clauses may panic or not return, and
        # `#[partial]` would only be meaningful against a crate-level
        # `#![total]`, which we do not write.
        lines.append("#[total]")
    lines.append(_signature(fn, dialect))
    lines.extend(_contract(fn, dialect, contracts))
    lines.append("{")
    lines.extend(_body(fn, dialect, contracts))
    lines.append("}")
    return "\n".join(lines)


def _literal_slice(items: Sequence[int]) -> str:
    if not items:
        return "Vec::new()"
    return "vec![{}]".format(", ".join(_lit(i, "u32") for i in items))


def main_fn(prog: Program, dialect: str) -> str:
    lines = []
    if dialect == "rattle":
        lines.append("#[unconfined]")
    lines.append("fn main() {")
    lines.append("    let mut h: u64 = 0xcbf2_9ce4_8422_2325;")
    for index, site in enumerate(prog.calls):
        fn = prog.by_name(site.fn)
        if isinstance(fn, Pure):
            args = ", ".join(_lit(a, p.ty)
                             for a, p in zip(site.args, fn.params))
            # `cast_unsigned` is total and has no obligation, so a signed
            # result reaches the checksum without a proof.
            bridge = ".cast_unsigned()" if fn.ret == I32 else ""
            lines.append("    h = mix(h, {}({}){} as u64);".format(
                fn.name, args, bridge))
        elif isinstance(fn, Fold):
            lines.append("    let data{}: Vec<u32> = {};".format(index, _literal_slice(site.args[0])))
            lines.append("    h = mix(h, {}(&data{}, {}u32) as u64);".format(
                fn.name, index, site.args[1]))
        elif getattr(fn, "kind", "") == "simd":
            args = ", ".join(_lit(a, "u32") for a in site.args)
            lines.append("    h = mix(h, {}({}) as u64);".format(fn.name, args))
        elif getattr(fn, "kind", "") == "narrow":
            args = ", ".join("{}u32".format(a) for a in site.args)
            lines.append("    h = mix(h, {}({}) as u64);".format(fn.name, args))
        elif getattr(fn, "ret", "") == "u64":
            args = ", ".join(_lit(a, "u32") for a in site.args)
            # Already the checksum's width: no cast, so no `cast-h` goal.
            lines.append("    h = mix(h, {}({}));".format(fn.name, args))
        elif getattr(fn, "ret", "") == "f64":
            args = ", ".join(_lit(a, "u32") for a in site.args)
            if getattr(fn, "nan", False):
                # A NaN payload and the sign of a zero are both unspecified,
                # so `nan_bits` folds them away before they reach the sum.
                helper = "nan_bits32" if fn.width == "f32" else "nan_bits"
                lines.append("    h = mix(h, {}({}({})));".format(
                    helper, fn.name, args))
            else:
                # Through the same normaliser as a `MaybeNan`: a plain `f64`
                # can still be a zero whose sign `min`/`max` leaves open.
                helper = "nan_bits32" if fn.width == "f32" else "nan_bits"
                lines.append("    h = mix(h, {}({}({})));".format(
                    helper, fn.name, args))
        elif isinstance(fn, (Relate, Shape, Flow)):
            args = ", ".join(_lit(a, p.ty)
                             for a, p in zip(site.args, fn.params))
            lines.append("    h = mix(h, {}({}) as u64);".format(fn.name, args))
        elif isinstance(fn, Recurse):
            lines.append("    h = mix(h, {}({}u32, {}u32) as u64);".format(
                fn.name, site.args[0], site.args[1]))
        elif isinstance(fn, Count):
            lines.append("    h = mix(h, {}({}u32, {}u32) as u64);".format(
                fn.name, site.args[0], site.args[1]))
        elif isinstance(fn, Mutate):
            lines.append("    let mut cell{}: u32 = {}u32;".format(index, site.args[0]))
            lines.append("    {}(&mut cell{}, {}u32);".format(fn.name, index, site.args[1]))
            lines.append("    h = mix(h, cell{} as u64);".format(index))
        elif isinstance(fn, Filter):
            lines.append("    let data{}: Vec<u32> = {};".format(index, _literal_slice(site.args[0])))
            lines.append("    let kept{} = {}(&data{});".format(index, fn.name, index))
            lines.append("    h = mix(h, kept{}.len() as u64);".format(index))
            lines.append("    h = fold_slice(&kept{}, h);".format(index))
        elif getattr(fn, "kind", "") == "traits":
            args = ", ".join(_lit(a, p.ty)
                             for a, p in zip(site.args, fn.params))
            lines.append("    h = mix(h, {}({}) as u64);".format(fn.name, args))
        elif getattr(fn, "kind", "") == "infer":
            lines.append("    h = mix(h, {}({}{}) as u64);".format(
                fn.name, fn.seed, fn.width))
        elif getattr(fn, "kind", "") == "generic":
            lines.append("    h = mix(h, {}() as u64);".format(fn.name))
        else:
            # Silence here is the dangerous kind. An unhandled function kind
            # emitted *no call*, while the oracle went on counting one -- so
            # every program using a new schema would have reported
            # `RUN_MISMATCH`, which is indistinguishable from the
            # miscompilations this project exists to find. A false finding that
            # looks exactly like a true one is worse than a crash.
            raise TypeError(
                "main_fn has no case for {!r} (kind {!r}); a call site that "
                "emits nothing becomes a spurious RUN_MISMATCH".format(
                    type(fn).__name__, getattr(fn, "kind", "")))
    for name in prog.globals:
        lines.append("    h = mix(h, {}.load(Ordering::Relaxed) as u64);".format(name))
    lines.append('    println!("checksum {:016x}", h);')
    lines.append("}")
    return "\n".join(lines)


def source(prog: Program, dialect: str) -> str:
    head = HEADER_RATTLE if dialect == "rattle" else HEADER_RUST
    parts = [
        "// rattle-smith seed {} ({} operators)".format(prog.seed, ",".join(prog.tiers)),
        head,
        ((PRELUDE_RATTLE if prog.contracts else PRELUDE_PARTIAL)
         if dialect == "rattle" else PRELUDE_RUST).strip(),
        "",
    ]
    # Every import has to precede every declaration, so these come first.
    if (dialect == "rattle"
            and any(getattr(fn, "kind", "") == "simd" for fn in prog.functions)):
        parts.append("use core::simd::prelude::*;")
        parts.append("")
    uses_maybe_nan = any(getattr(fn, "nan", False) for fn in prog.functions)
    if uses_maybe_nan and dialect == "rattle":
        parts.append("use core::num::MaybeNan;")
        parts.append("")
    if prog.globals:
        parts.append("use std::sync::atomic::{AtomicU32, Ordering};")
        parts.append("")
        for name in prog.globals:
            parts.append("static {}: AtomicU32 = AtomicU32::new(0);".format(name))
        parts.append("")
    # Folded into the checksum in place of raw bits. A NaN payload is not
    # promised to agree between any two compilers, and the sign of a zero out
    # of `min`/`max` is left open by IEEE-754 minNum, so comparing either one
    # would be comparing something undetermined. One helper per width in use.
    for width in ("f64", "f32"):
        # Previously only `MaybeNan` functions got a normaliser, and a plain
        # `f64` went to the checksum through `to_bits()` directly. The sign of
        # a zero out of `min`/`max` is left open by IEEE-754 minNum whatever
        # the wrapper type, so a plain `f64` returning `-0.0` made the oracle
        # and rustc disagree on one bit of the checksum -- which this harness
        # files as a finding. One seed in 2,738 did exactly that.
        if not any(getattr(fn, "kind", "") == "floats" and fn.width == width
                   for fn in prog.functions):
            continue
        ty = "MaybeNan<{}>".format(width) if dialect == "rattle" else width
        quiet = "0x7ff8_0000_0000_0000u64" if width == "f64" else "0x7fc0_0000u64"
        name = "nan_bits" if width == "f64" else "nan_bits32"
        parts.append("fn {}(v: {}) -> u64 {{".format(name, ty))
        parts.append("    if v.is_nan() {")
        parts.append("        {}".format(quiet))
        parts.append("    } else if v == 0.0 {")
        parts.append("        0u64")
        parts.append("    } else {")
        # `f32::to_bits` is a u32, so it is widened to join the checksum.
        parts.append("        v.to_bits() as u64")
        parts.append("    }")
        parts.append("}")
        parts.append("")
    seen = set()
    for ty in prog.types:
        for text in declarations(ty, dialect, seen):
            parts.append(text)
            parts.append("")
    for declared in list(prog.structs) + list(prog.enums):
        parts.append(declared.declare(dialect))
        parts.append("")
    # A trait, its structs and its impls all precede the function that boxes
    # one of them.
    from . import traits as traits_mod
    for fn in prog.functions:
        if getattr(fn, "kind", "") == "traits":
            for text in traits_mod.declarations(fn, dialect, render):
                parts.append(text)
    if any(getattr(fn, "kind", "") == "generic" for fn in prog.functions):
        from . import generic as generic_mod
        for h in generic_mod.helpers():
            parts.append(h)
        parts.append("")
    for fn in prog.functions:
        parts.append(function(fn, dialect, prog.contracts))
        parts.append("")
    parts.append(main_fn(prog, dialect))
    return "\n".join(parts) + "\n"
