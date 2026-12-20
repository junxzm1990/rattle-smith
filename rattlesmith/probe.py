"""Minimal crates, one per assumption, for the first run on a real compiler.

Fuzzing a compiler you have never built is a good way to collect four hundred
copies of the same mistake. Every program rattle-smith emits rests on the same
thirty-odd guesses about Rattle -- the crate layout, the contract spellings, the
loop invariant field names -- and if one of them is wrong, every seed fails
identically and the campaign tells you nothing you could not learn from one
build.

So: fifteen small crates, each isolating a single assumption, each saying what
a rejection would mean. Run `rsmith probe` first. It fills in calibration.md,
and then the campaign is worth starting.

Most probes come out of the generator under a narrow configuration, so they
exercise the same emitters a real seed would. A few are written by hand,
because what they test is the scaffolding itself.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional

from .gen import Config, generate
from .ir import (Call, CallSite, Const, Count, Filter, Fold, Mutate, Param,
                 Program, Pure, Relate, Var)
from .ops import I32, I32_MAX, I32_MIN, MASK32

ACCEPT = "accept"
REJECT = "reject"
# Either answer is defensible; only a crash is a finding. For the cases where
# the documentation itself says a program "may compile and then abort at run
# time", which is neither acceptance nor a clean rejection.
EITHER = "either"


@dataclass
class Probe:
    name: str
    question: str          # the assumption, in one line
    means: str             # what a wrong verdict tells us
    section: str           # which part of calibration.md it settles
    expects: str = ACCEPT
    program: Optional[Program] = None
    files: Dict[str, str] = field(default_factory=dict)
    extra_rt: str = ""
    spec_style: str = "inline"
    # Replaces proofs/Lib.antt. `{crate}` is filled in at write time.
    proofs: Optional[str] = None
    # Whether the crate is built with its proofs. A probe about how the
    # *compiler* handles a program wants this off: otherwise an unrelated
    # proof obligation refuses the build and the question is never reached.
    # That happened to both of the self-eating-type probes on their first run:
    # `rounds - 1` wanted an overflow proof and the recursion was never seen.
    proved: bool = True
    # For a probe whose value is in the rejection: what to read out of it.
    harvest: str = ""

    @property
    def crate(self) -> str:
        return "rsmith_probe_" + self.name


def _deep_chain(levels: int) -> str:
    """A function whose local is `Deep<Deep<..<u32>>>`, `levels` deep."""
    ty = "u32"
    build = "7u32"
    for _ in range(levels):
        ty = "Deep<{}>".format(ty)
        build = "Deep {{ it: {} }}".format(build)
    read = "value" + ".it" * levels
    return ("fn deepest() -> u32 {{\n    let value: {} = {};\n    {}\n}}\n"
            .format(ty, build, read))


def _one(name: str, fn, calls: List[CallSite]) -> Program:
    prog = Program(seed=0, crate="rsmith_probe_" + name, functions=[fn], calls=calls)
    return prog


def _pure(name: str, params: List[Param], lets, result) -> Program:
    fn = Pure(name="f", params=params, lets=list(lets), result=result)
    args = [p.hi if p.ty != I32 else min(p.hi, 7) for p in params]
    return _one(name, fn, [CallSite("f", args)])


def _u32(name: str, lo: int = 0, hi: int = MASK32, bound: Optional[int] = None) -> Param:
    return Param(name, "u32", lo, hi, bound)


def probes() -> List[Probe]:
    out: List[Probe] = []
    # Filled in below; the relational probe needs its claims derived the same
    # way the generator derives them.

    # ---- B. the scaffolding ------------------------------------------------

    out.append(Probe(
        name="empty", section="B",
        question="a generated Bazel module resolves `@rattle//library/std` at all",
        means="the MODULE.bazel or BUILD.bazel shape is wrong, and nothing else "
              "in this list means anything until it is fixed",
        files={"src/main.rt": "fn main() {}\n"}))

    out.append(Probe(
        name="main", section="C",
        question="an #[unconfined] main may println! a hex u64, and mix/fold_slice verify",
        means="the checksum scaffolding every program shares is wrong; try a "
              "different format spec or a plain `{}`",
        program=Program(seed=0, crate="rsmith_probe_main", functions=[], calls=[])))

    out.append(Probe(
        name="vec_and_slice", section="F",
        question="`vec![..]` works in plain Rattle and `&data` reaches a `&[u32]`",
        means="emit.py needs `Vec::new()` plus `push`, or `&data[..]` at the call",
        program=_one("vec_and_slice",
                     Fold(name="f", acc="acc", item="x",
                          step=Call("wrapping_add", [Var("acc"), Var("x")])),
                     [CallSite("f", [[1, 2, 3], 0])])))

    # ---- A/C. contracts and operator spellings -----------------------------

    out.append(Probe(
        name="total_pure", section="C",
        question="#[total] + `ensures { result ≡ specs.f_spec a }` over an inlined spec",
        means="the contract shape itself is wrong -- every schema depends on it",
        program=_pure("total_pure", [_u32("a")], [],
                      Call("wrapping_add", [Var("a"), Const(7)]))))

    out.append(Probe(
        name="bit_ops", section="A",
        question="`&`, `|`, `^` and `!` read as bit_and/bit_or/bit_xor/2^32-1-x",
        means="the skill's table of how clauses see values is out of date, or "
              "the prelude names differ",
        program=_pure("bit_ops", [_u32("a"), _u32("b")], [],
                      Call("bit_xor", [
                          Call("bit_and", [Var("a"), Var("b")]),
                          Call("bit_or", [Call("bit_not", [Var("a")]), Var("b")])]))))

    out.append(Probe(
        name="shifts", section="A",
        question="`a >> k` is `a / 2 ^ k` and `a << k` is `a * 2 ^ k % 2 ^ 32`, "
                 "with only the amount to prove",
        means="shifts either need more proof than the guide says, or spell out "
              "differently",
        program=_pure("shifts", [_u32("a")], [],
                      Call("bit_xor", [Call("shr_k", [Var("a"), Const(5)]),
                                       Call("shl_k", [Var("a"), Const(3)])]))))

    out.append(Probe(
        name="division", section="A",
        question="`a % K` and `a / K` with a literal divisor: the tactic can "
                 "discharge `K ≠ 0`",
        means="a nonzero divisor needs a hand-written answer, so `div_k`/`mod_k` "
              "have to carry one",
        program=_pure("division", [_u32("a")], [],
                      Call("div_k", [Call("mod_k", [Var("a"), Const(1000)]),
                                     Const(7)]))))

    out.append(Probe(
        name="abs_and_mid", section="A",
        question="`abs_diff` is `(a - b) + (b - a)` and `midpoint` is "
                 "`(a + b) / 2`, both in ℕ with no import",
        means="two contracts quoted straight from the library do not hold as "
              "written, which would be a surprise worth chasing",
        program=_pure("abs_and_mid", [_u32("a"), _u32("b")], [],
                      Call("midpoint", [
                          Call("abs_diff", [Var("a"), Var("b")]), Var("b")]))))

    out.append(Probe(
        name="bits_import", section="A",
        question="`count_ones` and `rotate_left` resolve from "
                 "`Rattle.core.specs.Numbers.Bits`",
        means="the import path is wrong; the contracts themselves are quoted, "
              "so suspect the path before the spec",
        program=_pure("bits_import", [_u32("a")], [],
                      Call("count_ones", [Call("rotate_left", [Var("a"),
                                                              Const(7)])]))))

    out.append(Probe(
        name="exact_arith", section="A",
        question="an exact `a + b` verifies when the ranges already rule out "
                 "overflow, with only the default tactic",
        means="the whole interval-analysis idea needs `omega` in the rule set, "
              "or a `prove!` hint per operator",
        program=_pure("exact_arith", [_u32("a"), _u32("b")],
                      [("v", Call("mod_k", [Var("a"), Const(1000)])),
                       ("w", Call("mod_k", [Var("b"), Const(1000)]))],
                      Call("add_exact", [Var("v", "u32", 0, 999),
                                         Var("w", "u32", 0, 999)]))))

    out.append(Probe(
        name="requires_bound", section="C",
        question="`requires { a < 100 }` reads as ℕ, and a literal call site can "
                 "discharge it",
        means="bounded parameters have to go, which costs most of the exact "
              "arithmetic",
        program=_pure("requires_bound", [_u32("a", 0, 99, 100)], [],
                      Call("add_exact", [Var("a", "u32", 0, 99),
                                         Var("a", "u32", 0, 99)]))))

    out.append(Probe(
        name="let_spec", section="F2",
        question="a spec body may be a `let x : ℕ = e in ..` chain",
        means="the inlining cap has to go to infinity, and deep programs with it",
        spec_style="let",
        program=_pure("let_spec", [_u32("a")],
                      [("v", Call("wrapping_mul", [Var("a"), Const(3)])),
                       ("w", Call("wrapping_add", [Var("v"), Const(1)]))],
                      Call("bit_xor", [Var("v"), Var("w")]))))

    # ---- D. loops ----------------------------------------------------------

    out.append(Probe(
        name="fold_invariant", section="D",
        question="`loop-x`, `now.x-iterator`, `now.items.now` and `now.init_acc` "
                 "are the right names, and a left fold's invariant propagates",
        means="read the field list the compiler prints and fix antt.py; the fold "
              "schema is the one that should verify most easily",
        program=_one("fold_invariant",
                     Fold(name="f", acc="acc", item="x",
                          step=Call("wrapping_mul", [
                              Call("wrapping_add", [Var("acc"), Var("x")]),
                              Const(3)])),
                     [CallSite("f", [[1, 2, 3, 4], 5])])))

    out.append(Probe(
        name="filter_lemma", section="D",
        question="the filter invariant plus a generated `spec-append` lemma closes",
        means="either the invariant shape or the lemma is wrong; the lemma is "
              "copied from the skill's `below` example, so suspect the invariant",
        program=_one("filter_lemma",
                     Filter(name="f", item="x",
                            keep=Call("lt", [Var("x"), Const(1000)]),
                            emit=Call("wrapping_mul", [Var("x"), Const(2)])),
                     [CallSite("f", [[1, 2000, 3]])])))

    out.append(Probe(
        name="mut_contract", section="C",
        question="a `&mut` contract reads `x.new ≡ specs.f_spec x.old by`",
        means="the only schema that touches change is wrong; check whether the "
              "old value has to be read some other way than `let v = *x;`",
        program=_one("mut_contract",
                     Mutate(name="f", pointer="p", value="old", extra="by",
                            step=Call("wrapping_add", [Var("old"), Var("by")])),
                     [CallSite("f", [40, 2])])))

    out.append(Probe(
        name="count_measure", section="D",
        question="a `while` in total code closes with `loop-i-measure`, a "
                 "conjunctive invariant, and a spec that recurs on ℕ",
        means="the only schema with a termination proof is wrong. Watch for two "
              "separate things: the measure's field name, and whether `i + 1` "
              "and `suc i` join in the invariant",
        program=_one("count_measure",
                     Count(name="f", index="i", acc="acc", limit="limit",
                           seed="seed", bound=64,
                           step=Call("wrapping_add", [Var("acc"), Var("i")])),
                     [CallSite("f", [10, 1])])))

    out.append(Probe(
        name="relational", section="C",
        question="a contract may state a property -- `ensures bounds "
                 "{ lo ≤ result × result ≤ hi × result ≤ a }` -- with no "
                 "`specs` definition at all",
        means="inequalities in a clause do not work the way the library's own "
              "`saturating_add` suggests, and the relate schema is off",
        program=_one("relational",
                     Relate(name="f",
                            params=[_u32("a", 0, 99, 100)],
                            lets=[],
                            result=Call("mod_k", [Var("a", "u32", 0, 99),
                                                  Const(7)]),
                            claims=[]),
                     [CallSite("f", [40])])))

    # ---- A. signed ---------------------------------------------------------

    out.append(Probe(
        name="signed", section="A",
        question="`wrapped 32 (a +ℤ b)` with `wrapped` imported from "
                 "`Rattle.core.specs.Numbers.Int`, and `cast_unsigned` in main",
        means="the import path is wrong, or signed wrapping is stated some other "
              "way; the i32 schema is off until it is fixed",
        program=_pure("signed", [Param("s", I32, I32_MIN, I32_MAX)], [],
                      Call("wrapping_add_i", [Var("s", I32, I32_MIN, I32_MAX),
                                              Const(7, I32)]))))

    out.append(Probe(
        name="signed_bound", section="C",
        question="`requires { pos 0 ≤ℤ s × s ≤ℤ pos 1000 }` parses and lets an "
                 "exact `+ℤ` through",
        means="this one is a guess, and `--signed-bounds` stays off; wrapping "
              "i32 arithmetic is unaffected",
        program=_pure("signed_bound", [Param("s", I32, 0, 1000, 1000)], [],
                      Call("add_exact_i", [Var("s", I32, 0, 1000),
                                           Const(1000, I32)]))))

    # ---- E. branches -------------------------------------------------------

    out.append(Probe(
        name="branch", section="E",
        question="an `if` inside a total function closes with only the default "
                 "tactic",
        means="expected to leave a goal: the skill says the tactic does not "
              "split branches. The output names the step, which is what antt.py "
              "needs to emit `elim known.if-..`. Not a bug either way",
        program=_pure("branch", [_u32("a"), _u32("b")], [],
                      Call("select", [Call("lt", [Var("a"), Var("b")]),
                                      Var("b"), Var("a")]))))

    # ---- types that eat themselves -----------------------------------------
    # Taken from the Move compiler v2's regression corpus, which has
    # `cyclic-instantiation-checker/recursive_type_instantiation.move`, and
    # matched by Rattle's own warning that a type which "contains itself or
    # nests too deeply" may compile and then abort at run time.

    out.append(Probe(
        name="cyclic_instantiation", section="G", expects=ACCEPT, proved=False,
        question="a generic function that instantiates itself at a bigger type "
                 "compiles and runs, because monomorphisation is optional",
        means="this one COMPILES, which a Rust intuition gets wrong: the guide "
              "says the compiler may lay a generic out at run time rather than "
              "monomorphise, so a recursion that Rust would reject as infinite "
              "expansion is fine here. A rejection now would be the regression",
        files={"src/main.rt": """#![allow(unused_parens)]

#[derive(Drop)]
struct Wrap<T: Drop> {
    it: T,
}

// `grow<T>` calls `grow<Wrap<T>>`, so the type argument grows at every step
// and no finite instantiation closes the recursion.
fn grow<T: Drop>(value: T, rounds: u32) -> u32 {
    if rounds == 0 {
        0
    } else {
        grow(Wrap { it: value }, rounds - 1)
    }
}

#[unconfined]
fn main() {
    println!("checksum {:016x}", grow(1u32, 8) as u64);
}
"""}))

    out.append(Probe(
        name="past_the_depth_limit", section="G", expects=REJECT, proved=False,
        question="a type nested past the documented depth limit of 128 is "
                 "refused at compile time, with a diagnostic that says so",
        means="the guide only promises it `may compile and then abort at run "
              "time`; in fact the object step refuses it outright -- `uses a "
              "type that is too large, or nests too deeply`. Accepting it "
              "would be a regression against the better behaviour",
        files={"src/main.rt": "#![allow(unused_parens)]\n\n"
                              "#[derive(Drop)]\nstruct Deep<T: Drop> {\n"
                              "    it: T,\n}\n\n"
                              + _deep_chain(160) +
                              "\n#[unconfined]\nfn main() {\n"
                              "    println!(\"checksum {:016x}\", deepest() as u64);\n}\n"}))

    # ---- the canary --------------------------------------------------------

    out.extend(interrogations())

    out.append(Probe(
        name="canary", section="harness", expects=REJECT,
        question="a function whose contract is false is rejected *on a proof "
                 "goal*, not on a type error",
        means="if this is accepted the prover is unsound; if it is rejected for "
              "some other reason, the harness is not reading the output right, "
              "and every mutant verdict in a campaign is worthless",
        program=_pure("canary", [_u32("a")], [],
                      Call("wrapping_add", [Var("a"), Const(1)])),
        extra_rt="\n#[total]\npub fn claims(a: u32) -> u32\n"
                 "    ensures { result ≡ a + 1 }\n{\n    a\n}\n"))

    return _fill_claims(out)


# ---------------------------------------------------------------------------
# Interrogation. These four are *meant* to be rejected: the answer is in the
# error text. The skill says a wrong record field makes the compiler list the
# right ones, importing `f-zzz` lists the names that begin alike, and a wrong
# `known.zzz` lists every fact in scope -- so instead of guessing the names
# this whole file depends on, we can simply ask.
# ---------------------------------------------------------------------------

# Every `from`/`use` line has to stand above every declaration, fixity line and
# block -- the compiler says so in as many words -- so the rule set cannot come
# before an import. Learned from the first real run, where all four of these
# failed on that and nothing else.
_HEADER = """from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

from Rattle.core.specs.Lemmas.Auto use auto
"""

_RULESET = """
pub ruleset default_tactic = (auto)
"""

ASK_NEEDS = _HEADER + """
-- Asking, not proving: this import is deliberately wrong, so that the error
-- lists the real names in the generated `needs` module.
from Rattle.{crate}.crate.needs use rattlesmith-asks-zzz
""" + _RULESET

# No default tactic here on purpose: the hand-written answer is the only thing
# that can close the goal, so the probe tests that path and nothing else.
ANSWER_SHAPE = """from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

from Rattle.{crate}.crate.needs use f-returns-goal

pub f-returns {{𝓁}} : f-returns-goal {{𝓁}}
f-returns known = grind_qf
"""

ASK_KNOWN = _HEADER + """
from Rattle.{crate}.crate.needs use f-returns-goal
""" + _RULESET + """
-- A wrong field on `known` lists every fact in scope at this goal, including
-- the real name of the `if` step.
pub f-returns {{𝓁}} : f-returns-goal {{𝓁}}
f-returns known = grind only (known.rattlesmith-asks-zzz)
"""

ASK_UNFINISHED = _HEADER + """
from Rattle.{crate}.crate.needs use f-returns-goal
""" + _RULESET + """
-- `?` is the guide's way to say "not finished": the build prints what belongs
-- here, with the facts it may use.
pub f-returns {{𝓁}} : f-returns-goal {{𝓁}}
f-returns known = ?
"""


def interrogations() -> List[Probe]:
    """Builds that are supposed to fail, usefully."""
    branchy = _pure("ask", [_u32("a"), _u32("b")], [],
                    Call("select", [Call("lt", [Var("a"), Var("b")]),
                                    Var("b"), Var("a")]))
    plain = _pure("ask", [_u32("a")], [],
                  Call("wrapping_add", [Var("a"), Const(7)]))
    return [
        Probe(name="ask_needs", section="E", expects=REJECT,
              question="what is in the generated `needs` module?",
              means="an import of a name that does not exist, so that the error "
                    "lists the ones that do",
              harvest="the real names in Rattle.CRATE.crate.needs -- confirms "
                      "whether a goals record is called `f-needs`",
              program=plain, proofs=ASK_NEEDS),
        Probe(name="answer_shape", section="E",
              question="a goal answered by hand closes, in the shape the "
                       "compiler prints: `pub f-returns {𝓁} : f-returns-goal "
                       "{𝓁}` with no default tactic at all",
              means="the hand-written answer path does not work as printed, "
                    "which blocks answering any goal the tactic leaves",
              program=plain, proofs=ANSWER_SHAPE),
        Probe(name="ask_known", section="E", expects=REJECT,
              question="what facts are in scope at a branchy function's goal?",
              means="a wrong field on `known`, so that the error lists them all",
              harvest="the real step name for the `if` (we guess `if-a-b`), "
                      "which is what antt.py needs to emit `elim`",
              program=branchy, proofs=ASK_KNOWN),
        Probe(name="ask_unfinished", section="E", expects=REJECT,
              question="what does the compiler say belongs in an unfinished proof?",
              means="`?` in place of the proof, per the guide",
              harvest="the goal statement and the facts it may use, printed in "
                      "the compiler's own words",
              program=branchy, proofs=ASK_UNFINISHED),
    ]


def _fill_claims(out: List[Probe]) -> List[Probe]:
    """Derives the relational probe's claims from the interval analysis."""
    from .gen import claims_for
    for probe in out:
        if probe.program is None:
            continue
        for fn in probe.program.functions:
            if isinstance(fn, Relate) and not fn.claims:
                fn.claims = claims_for(fn.result, fn.params)

    # ---- T. which u64 operations actually exist ----------------------------
    #
    # `mix` and `fold_slice` prove that `^`, `wrapping_mul` and `as u64` work
    # on a u64. Everything else the `wide` schema could use is a guess about a
    # standard integer method. One probe each, not one combined: a combined
    # one would only say "something failed", and the whole point is to learn
    # which name is wrong before a campaign fails 25,000 seeds over it.
    for _op, _expr in (("wrapping_add", "a.wrapping_add(b)"),
                       ("wrapping_sub", "a.wrapping_sub(b)"),
                       ("bit_and", "(a & b)"),
                       ("bit_or", "(a | b)")):
        out.append(Probe(
            name="u64_" + _op, section="T",
            question="`{}` on a u64".format(_expr),
            means="that operation has a different name on a u64, and the "
                  "`wide` schema must not generate it; keep it behind "
                  "Config.wide_guessed",
            # The question is whether the compiler knows the method, so the
            # proofs are off: an unrelated obligation would refuse the build
            # and the probe would never reach its own question.
            proved=False,
            files={"src/main.rt": (
                "#![allow(unused_parens)]\n"
                "\n"
                "pub fn combine(a: u64, b: u64) -> u64 {\n"
                "    " + _expr + "\n"
                "}\n"
                "\n"
                "#[unconfined]\n"
                "fn main() {\n"
                "    let v: u64 = combine(7u64, 9u64);\n"
                '    println!("v {:016x}", v);\n'
                "}\n")}))


    # ---- U. the two-sided i32 `requires`, which gates signed exact arithmetic
    #
    # `add_exact_i`, `sub_exact_i` and `mul_exact_i` are the only operators
    # never generated with contracts on. They need a bound on an `i32`
    # parameter, and the clause that would give one is unconfirmed syntax
    # behind `--signed-bounds`. With the flag they generate immediately, so a
    # probe is the only thing in the way.
    out.append(Probe(
        name="signed_bounds", section="U",
        question="`requires { pos 0 ≤ℤ a × a ≤ℤ pos 1000 }` bounds an i32 parameter",
        means="the two-sided i32 bound is spelled differently, and signed "
              "exact arithmetic stays ungeneratable until it is right; try "
              "`-1000 ≤ℤ a` or a `neg` form",
        # The question is whether the *clause* is accepted. Without the default
        # tactic the build fails on `overflow_add-result` and `returns`, which
        # are the ordinary proof burden and say nothing about the syntax -- the
        # first run reported BROKEN for exactly that reason while the clause
        # itself had parsed and produced a sensible goal.
        proofs="from RattleGenerated.Prelude use ThisTarget\n"
               "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n"
               "mod proofs ⦃this_target : ThisTarget⦄ where\n",
        files={"src/main.rt": (
            "#![allow(unused_parens)]\n"
            "\n"
            "#[total]\n"
            "pub fn bounded(a: i32) -> i32\n"
            "    requires { pos 0 ≤ℤ a × a ≤ℤ pos 1000 }\n"
            "    ensures { result ≡ specs.bounded_spec a }\n"
            "{\n"
            "    (a + a)\n"
            "}\n"
            "\n"
            "#[unconfined]\n"
            "fn main() {\n"
            "    let v: i32 = bounded(7i32);\n"
            '    println!("v {}", v);\n'
            "}\n"),
               "specs/Lib.antt": (
            "from RattleGenerated.Prelude use ℤ, ◌+ℤ◌\n"
            "mod specs where\n"
            "\n"
            "abbrev pub bounded_spec : ℤ → ℤ\n"
            "bounded_spec a = (a +ℤ a)\n")}))


    # ---- AF. do the scalar narrow widths exist, spelled as Rust spells them
    #
    # `u8x16` and `u16x8` appear in the SIMD tests, so the element types exist.
    # The scalar methods are a guess. One probe per width, and the body uses
    # every operation the `narrow` schema generates, so a missing one is found
    # here rather than in a campaign.
    for _w in ("u8", "u16"):
        out.append(Probe(
            name="narrow_" + _w, section="AF",
            question="wrapping arithmetic, bit operations and rotate on a {}".format(_w),
            means="that width is spelled differently for scalars, and the "
                  "`narrow` schema must stay behind --narrow-widths",
            proved=False,
            files={"src/main.rt": (
                "#![allow(unused_parens)]\n"
                "\n"
                "pub fn churn(a: {w}, b: {w}) -> u32 {{\n"
                "    let c: {w} = a.wrapping_add(b).wrapping_mul(b);\n"
                "    let d: {w} = (c & a) | (!b) ^ c.wrapping_sub(a);\n"
                "    let e: {w} = d.rotate_left(3).wrapping_shl(2);\n"
                "    (e) as u32\n"
                "}}\n"
                "\n"
                "#[unconfined]\n"
                "fn main() {{\n"
                "    let v: u32 = churn(7{w}, 9{w});\n"
                '    println!("v {{}}", v);\n'
                "}}\n").format(w=_w)}))


    # ---- AI. does Simd<u32, N> work, spelled as the tests spell it ----------
    out.append(Probe(
        name="simd_u32", section="AI",
        question="u32x4 arithmetic, splat, from_array and to_array in plain Rattle",
        means="the vector API differs from the tests, and the `simd` schema "
              "must stay behind --simd-lanes",
        proved=False,
        files={"src/main.rt": (
            "#![allow(unused_parens)]\n"
            "\n"
            "use core::simd::prelude::*;\n"
            "\n"
            "pub fn churn(a: u32, b: u32) -> u32 {\n"
            "    let x: u32x4 = u32x4::splat(a) + u32x4::from_array([1u32, 2u32, 3u32, 4u32]);\n"
            "    let y: u32x4 = (x ^ u32x4::splat(b)) * x;\n"
            "    let parts: [u32; 4] = (y | x).to_array();\n"
            "    let mut out: u32 = 0;\n"
            "    for lane in parts {\n"
            "        out = (out ^ lane).wrapping_mul(16777619);\n"
            "    }\n"
            "    out\n"
            "}\n"
            "\n"
            "#[unconfined]\n"
            "fn main() {\n"
            "    let v: u32 = churn(7u32, 9u32);\n"
            '    println!("v {}", v);\n'
            "}\n")}))

    return out


def by_name(name: str) -> Optional[Probe]:
    for probe in probes():
        if probe.name == name:
            return probe
    return None
