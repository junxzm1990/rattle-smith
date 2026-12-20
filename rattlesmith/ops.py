"""The operator table: one row per operator, four views of the same semantics.

Every row knows how to spell itself in Rattle, in Rust, in AnTT (for the
contract), and in Python (for the oracle), plus how to propagate an interval so
the generator can tell when an *exact* operator is safe.

The `tier` says how much we trust the AnTT column:

  pinned      copied from the Rattle library's own contracts; `cite` says where
  documented  from docs/GUIDE.md or skills/rattle/SKILL.md tables
  guessed     plausible, unconfirmed; only generated under --wild

A disagreement between the compiler and a `pinned` row is a compiler bug or a
library bug. A disagreement with a `documented` row might just be a doc bug.
Either way it is worth a finding, so the tier travels with the report.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple

U32 = "u32"
U64 = "u64"
I32 = "i32"
BOOL = "bool"

MASK32 = 0xFFFF_FFFF
TWO32 = 1 << 32

Interval = Tuple[int, int]

FULL32: Interval = (0, MASK32)

I32_MIN = -(1 << 31)
I32_MAX = (1 << 31) - 1
FULL_I32: Interval = (I32_MIN, I32_MAX)


def wrapped32(n: int) -> int:
    """`specs.int.wrapped 32`: an integer back into the `i32` range."""
    return ((n + (1 << 31)) % (1 << 32)) - (1 << 31)


def _bitmask_above(n: int) -> int:
    """The smallest all-ones mask that covers `n`."""
    return (1 << n.bit_length()) - 1 if n else 0


@dataclass(frozen=True)
class Claim:
    """A true proposition about a function's result, in two spellings.

    `antt` goes in the contract and the compiler has to prove it. `rust` becomes
    a `debug_assert!` in the twin, so the -O0 build checks every claim against
    real values before we ever ask the prover to establish it.
    """

    antt: str
    rust: str
    why: str = ""


@dataclass(frozen=True)
class Op:
    name: str
    params: Sequence[str]
    ret: str
    rust: Callable[..., str]
    antt: Callable[..., str]
    py: Callable[..., int]
    tier: str = "documented"
    cite: str = ""
    # Argument positions that must be literal constants (shift amounts, divisors).
    const_args: Sequence[int] = ()
    # Allowed literal range for each const argument, by position.
    const_range: Dict[int, Interval] = field(default_factory=dict)
    # None -> always applicable. Otherwise: given argument intervals, return the
    # result interval, or None when this operator is not provably safe here.
    interval: Optional[Callable[..., Optional[Interval]]] = None
    # Human-readable note for the calibration table.
    note: str = ""
    # Whether using this operator leaves the compiler a proof obligation. These
    # are the interesting ones, so the generator goes out of its way to fit them.
    obligation: bool = False
    # True relations between this operator's result and its arguments, for a
    # contract that states a *property* rather than a value. Takes the argument
    # spellings; only usable when they are things a clause can see, which means
    # parameters and literals, never a let-bound local.
    facts: Optional[Callable[..., List["Claim"]]] = None
    rt: Optional[Callable[..., str]] = None

    def spell(self, dialect: str, args: Sequence[str]) -> str:
        if dialect == "antt":
            return self.antt(*args)
        if dialect == "rattle" and self.rt is not None:
            return self.rt(*args)
        return self.rust(*args)


OPS: Dict[str, Op] = {}


def _add(op: Op) -> None:
    OPS[op.name] = op


# ---------------------------------------------------------------------------
# Wrapping and saturating arithmetic.  Specs pinned to the library's contracts.
# ---------------------------------------------------------------------------

_ARITH = "rattle/library/core/src/num/unsigned/arithmetic.rt"

_add(Op(
    name="wrapping_add", params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.wrapping_add({})".format(a, b),
    antt=lambda a, b: "(({} + {}) % (2 ^ 32))".format(a, b),
    py=lambda a, b: (a + b) % TWO32,
    tier="pinned", cite=_ARITH + ":16 (ensures value)",
    interval=lambda x, y: (x[0] + y[0], x[1] + y[1]) if x[1] + y[1] <= MASK32 else FULL32,
))

_add(Op(
    name="wrapping_sub", params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.wrapping_sub({})".format(a, b),
    antt=lambda a, b: "(({} + (2 ^ 32) - {}) % (2 ^ 32))".format(a, b),
    py=lambda a, b: (a - b) % TWO32,
    tier="pinned", cite=_ARITH + ":26 (ensures value)",
    interval=lambda x, y: (x[0] - y[1], x[1] - y[0]) if x[0] >= y[1] else FULL32,
))

_add(Op(
    name="wrapping_mul", params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.wrapping_mul({})".format(a, b),
    antt=lambda a, b: "(({} * {}) % (2 ^ 32))".format(a, b),
    py=lambda a, b: (a * b) % TWO32,
    tier="pinned", cite=_ARITH + ":36 (ensures value)",
    interval=lambda x, y: (x[0] * y[0], x[1] * y[1]) if x[1] * y[1] <= MASK32 else FULL32,
))

_add(Op(
    name="saturating_sub",
    facts=lambda a, b: [Claim("result ≤ {}".format(a), "result <= {}".format(a))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.saturating_sub({})".format(a, b),
    # A `u32` is an ℕ in a contract, and ℕ subtraction stops at zero, so the
    # library states this one with a bare `-`.
    antt=lambda a, b: "({} - {})".format(a, b),
    py=lambda a, b: max(a - b, 0),
    tier="pinned", cite=_ARITH + ":174",
    interval=lambda x, y: (max(x[0] - y[1], 0), max(x[1] - y[0], 0)),
))

_add(Op(
    name="saturating_add",
    facts=lambda a, b: [Claim("{} ≤ result".format(a), "{} <= result".format(a),
                          "the library states exactly this, in `ensures bounds`"),
                  Claim("{} ≤ result".format(b), "{} <= result".format(b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.saturating_add({})".format(a, b),
    antt=lambda a, b: "(min ({} + {}) ((2 ^ 32) - 1))".format(a, b),
    py=lambda a, b: min(a + b, MASK32),
    tier="pinned", cite=_ARITH + ":162 (ensures value)",
    interval=lambda x, y: (min(x[0] + y[0], MASK32), min(x[1] + y[1], MASK32)),
))

_add(Op(
    name="wrapping_shl", params=(U32, U32), ret=U32,
    rust=lambda a, k: "{}.wrapping_shl({})".format(a, k),
    antt=lambda a, k: "(({} * (2 ^ ({} % 32))) % (2 ^ 32))".format(a, k),
    py=lambda a, k: (a << (k % 32)) % TWO32,
    tier="pinned", cite="rattle/library/core/src/num/unsigned/shifts.rt:15",
    const_args=(1,), const_range={1: (0, 63)},
    interval=lambda x, k: FULL32,
))

# ---------------------------------------------------------------------------
# Exact arithmetic.  These carry a proof obligation, and the generator only
# emits them where its interval analysis has already shown they cannot overflow
# -- the Rattle counterpart of Csmith's safe-math wrappers, except that here
# the compiler has to prove it rather than us hiding it behind a helper.
# ---------------------------------------------------------------------------

_GUIDE = "rattle/docs/GUIDE.md#operators-need-proofs"

_add(Op(
    name="add_exact", obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} + {})".format(a, b),
    antt=lambda a, b: "({} + {})".format(a, b),
    py=lambda a, b: a + b,
    tier="documented", cite=_GUIDE, note="obligation: no overflow",
    interval=lambda x, y: (x[0] + y[0], x[1] + y[1]) if x[1] + y[1] <= MASK32 else None,
))

_add(Op(
    name="sub_exact", obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} - {})".format(a, b),
    antt=lambda a, b: "({} - {})".format(a, b),
    py=lambda a, b: a - b,
    tier="documented", cite=_GUIDE, note="obligation: no underflow",
    interval=lambda x, y: (x[0] - y[1], x[1] - y[0]) if x[0] >= y[1] else None,
))

_add(Op(
    name="mul_exact", obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} * {})".format(a, b),
    antt=lambda a, b: "({} * {})".format(a, b),
    py=lambda a, b: a * b,
    tier="documented", cite=_GUIDE, note="obligation: no overflow",
    interval=lambda x, y: (x[0] * y[0], x[1] * y[1]) if x[1] * y[1] <= MASK32 else None,
))

_add(Op(
    name="div_or1",
    # Division by a *variable* forced nonzero with `| 1`. Unlike `div_k`, whose
    # constant divisor makes "divisor nonzero" trivial, here the prover must
    # reason that `x | 1` has its low bit set and so is >= 1 -- the nonzero
    # obligation that `div_k` never exercises. A coverage sample showed the
    # division proof was effectively unexercised; this is the enhancement.
    facts=lambda a, b: [Claim("result ≤ {}".format(a), "result <= {}".format(a),
                        "a nonzero divisor cannot increase a natural number")],
    obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} / (({}) | 1))".format(a, b),
    antt=lambda a, b: "({} / (bit_or ({}) 1))".format(a, b),
    py=lambda a, b: a // ((b | 1)),
    tier="documented", cite=_GUIDE, note="obligation: (x | 1) is nonzero",
    interval=lambda x, y: (0, x[1]),
))

_add(Op(
    name="mod_or1",
    facts=lambda a, b: [Claim("result ≤ {}".format(a), "result <= {}".format(a),
                        "a remainder never exceeds the dividend in ℕ")],
    obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} % (({}) | 1))".format(a, b),
    antt=lambda a, b: "({} % (bit_or ({}) 1))".format(a, b),
    py=lambda a, b: a % ((b | 1)),
    tier="documented", cite=_GUIDE, note="obligation: (x | 1) is nonzero",
    interval=lambda x, y: (0, x[1]),
))

_add(Op(
    name="div_k",
    facts=lambda a, k: [Claim("{} ≤ {}".format("result", a), "result <= {}".format(a),
                        "a nonzero divisor cannot increase a natural number")], obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, k: "({} / {})".format(a, k),
    antt=lambda a, k: "({} / {})".format(a, k),
    py=lambda a, k: a // k,
    tier="documented", cite=_GUIDE, note="obligation: divisor is nonzero",
    const_args=(1,), const_range={1: (1, 1 << 16)},
    interval=lambda x, k: (x[0] // k[1], x[1] // k[0]) if k[0] >= 1 else None,
))

_add(Op(
    name="mod_k",
    facts=lambda a, k: [Claim("result < {}".format(k), "result < {}".format(k),
                        "a remainder is below its divisor"),
                  Claim("result ≤ {}".format(a), "result <= {}".format(a),
                        "and never above the dividend, in ℕ")], obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, k: "({} % {})".format(a, k),
    antt=lambda a, k: "({} % {})".format(a, k),
    py=lambda a, k: a % k,
    tier="documented", cite=_GUIDE, note="obligation: divisor is nonzero",
    const_args=(1,), const_range={1: (1, 1 << 16)},
    interval=lambda x, k: (0, min(x[1], k[1] - 1)) if k[0] >= 1 else None,
))

# ---------------------------------------------------------------------------
# Bit twiddling.  The AnTT column comes from the skill's "How clauses see
# values" table.
# ---------------------------------------------------------------------------

_SKILL = "skills/rattle/SKILL.md#how-clauses-see-values"

_add(Op(
    name="bit_and",
    facts=lambda a, b: [Claim("result ≤ {}".format(a), "result <= {}".format(a),
                          "clearing bits of an unsigned number cannot raise it"),
                  Claim("result ≤ {}".format(b), "result <= {}".format(b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} & {})".format(a, b),
    antt=lambda a, b: "(bit_and {} {})".format(a, b),
    py=lambda a, b: a & b,
    tier="documented", cite=_SKILL,
    interval=lambda x, y: (0, min(x[1], y[1])),
))

_add(Op(
    name="bit_or",
    facts=lambda a, b: [Claim("{} ≤ result".format(a), "{} <= result".format(a),
                          "setting bits cannot lower it"),
                  Claim("{} ≤ result".format(b), "{} <= result".format(b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} | {})".format(a, b),
    antt=lambda a, b: "(bit_or {} {})".format(a, b),
    py=lambda a, b: a | b,
    tier="documented", cite=_SKILL,
    interval=lambda x, y: (max(x[0], y[0]), _bitmask_above(max(x[1], y[1]))),
))

_add(Op(
    name="bit_xor", params=(U32, U32), ret=U32,
    rust=lambda a, b: "({} ^ {})".format(a, b),
    antt=lambda a, b: "(bit_xor {} {})".format(a, b),
    py=lambda a, b: a ^ b,
    tier="documented", cite=_SKILL,
    interval=lambda x, y: (0, _bitmask_above(max(x[1], y[1]))),
))

_add(Op(
    name="bit_not", params=(U32,), ret=U32,
    rust=lambda a: "(!{})".format(a),
    antt=lambda a: "((2 ^ 32) - 1 - {})".format(a),
    py=lambda a: a ^ MASK32,
    tier="documented", cite=_SKILL,
    interval=lambda x: (MASK32 - x[1], MASK32 - x[0]),
))

_add(Op(
    name="shr_k",
    facts=lambda a, k: [Claim("result ≤ {}".format(a), "result <= {}".format(a),
                        "shifting right cannot raise an unsigned number")], obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, k: "({} >> {})".format(a, k),
    antt=lambda a, k: "({} / (2 ^ {}))".format(a, k),
    py=lambda a, k: a >> k,
    tier="documented", cite=_SKILL, note="obligation: amount below the width",
    const_args=(1,), const_range={1: (1, 31)},
    interval=lambda x, k: (x[0] >> k[1], x[1] >> k[0]),
))

_add(Op(
    name="shl_k", obligation=True, params=(U32, U32), ret=U32,
    rust=lambda a, k: "({} << {})".format(a, k),
    antt=lambda a, k: "(({} * (2 ^ {})) % (2 ^ 32))".format(a, k),
    py=lambda a, k: (a << k) % TWO32,
    tier="documented", cite=_SKILL, note="obligation: amount below the width",
    const_args=(1,), const_range={1: (1, 31)},
    interval=lambda x, k: (x[0] << k[0], x[1] << k[1]) if (x[1] << k[1]) <= MASK32 else FULL32,
))

_add(Op(
    name="min",
    facts=lambda a, b: [Claim("result ≤ {}".format(a), "result <= {}".format(a)),
                  Claim("result ≤ {}".format(b), "result <= {}".format(b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.min({})".format(a, b),
    antt=lambda a, b: "(min {} {})".format(a, b),
    py=lambda a, b: min(a, b),
    tier="documented", cite=_SKILL + " (prelude `min`)",
    interval=lambda x, y: (min(x[0], y[0]), min(x[1], y[1])),
))

_add(Op(
    name="max",
    facts=lambda a, b: [Claim("{} ≤ result".format(a), "{} <= result".format(a)),
                  Claim("{} ≤ result".format(b), "{} <= result".format(b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.max({})".format(a, b),
    antt=lambda a, b: "(max {} {})".format(a, b),
    py=lambda a, b: max(a, b),
    tier="documented", cite=_SKILL + " (prelude `max`)",
    interval=lambda x, y: (max(x[0], y[0]), max(x[1], y[1])),
))

# ---------------------------------------------------------------------------
# Comparisons, booleans and choice.
# ---------------------------------------------------------------------------

_add(Op(
    name="lt", params=(U32, U32), ret=BOOL,
    rust=lambda a, b: "({} < {})".format(a, b),
    antt=lambda a, b: "(ltb {} {})".format(a, b),
    py=lambda a, b: a < b, tier="documented", cite=_SKILL,
))

_add(Op(
    name="le", params=(U32, U32), ret=BOOL,
    rust=lambda a, b: "({} <= {})".format(a, b),
    antt=lambda a, b: "(leb {} {})".format(a, b),
    py=lambda a, b: a <= b, tier="documented", cite=_SKILL,
))

_add(Op(
    name="eq", params=(U32, U32), ret=BOOL,
    rust=lambda a, b: "({} == {})".format(a, b),
    antt=lambda a, b: "(eqb {} {})".format(a, b),
    py=lambda a, b: a == b, tier="documented", cite=_SKILL,
))

_add(Op(
    name="and", params=(BOOL, BOOL), ret=BOOL,
    rust=lambda a, b: "({} && {})".format(a, b),
    antt=lambda a, b: "({} && {})".format(a, b),
    py=lambda a, b: a and b, tier="documented", cite=_SKILL,
))

_add(Op(
    name="or", params=(BOOL, BOOL), ret=BOOL,
    rust=lambda a, b: "({} || {})".format(a, b),
    antt=lambda a, b: "({} || {})".format(a, b),
    py=lambda a, b: a or b, tier="documented", cite=_SKILL,
))

_add(Op(
    name="not", params=(BOOL,), ret=BOOL,
    rust=lambda a: "(!{})".format(a),
    antt=lambda a: "(not {})".format(a),
    py=lambda a: not a, tier="documented", cite=_SKILL,
))

_add(Op(
    name="select", params=(BOOL, U32, U32), ret=U32,
    rust=lambda c, a, b: "(if {} {{ {} }} else {{ {} }})".format(c, a, b),
    antt=lambda c, a, b: "(cond {} {} {})".format(c, a, b),
    py=lambda c, a, b: a if c else b,
    tier="documented", cite="rattle/docs/GUIDE.md (max example)",
    note="generates an `if-x-y` branch step that the tactic may need split",
    interval=lambda _c, x, y: (min(x[0], y[0]), max(x[1], y[1])),
))

# `u32 as u64` is a widening, so it needs no proof and is the identity on ℕ.
_add(Op(
    name="widen", params=(U32,), ret=U64,
    rust=lambda a: "({} as u64)".format(a),
    antt=lambda a: "{}".format(a),
    py=lambda a: a,
    tier="documented", cite=_SKILL,
    note="main's checksum uses it; expressions stay inside u32",
    interval=lambda x: x,
))

# ---------------------------------------------------------------------------
# More of the library, with its contracts quoted. `abs_diff` and `midpoint` are
# the interesting pair: both are stated in ℕ arithmetic that needs no import,
# and `midpoint`'s `(self + other) / 2` is an *exact* sum that a `u32` could
# not hold -- the implementation cannot overflow, and the prover has to see
# why.
# ---------------------------------------------------------------------------

_add(Op(
    name="abs_diff",
    facts=lambda a, b: [Claim("result ≤ max {} {}".format(a, b),
                        "result <= {}.max({})".format(a, b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.abs_diff({})".format(a, b),
    antt=lambda a, b: "(({} - {}) + ({} - {}))".format(a, b, b, a),
    py=lambda a, b: abs(a - b),
    tier="pinned", cite=_ARITH + ":195",
    note="ℕ subtraction stops at zero, so the two halves add up",
    interval=lambda x, y: (0 if (x[0] <= y[1] and y[0] <= x[1])
                           else min(abs(x[0] - y[1]), abs(x[1] - y[0])),
                           max(abs(x[1] - y[0]), abs(x[0] - y[1]))),
))

_add(Op(
    name="midpoint",
    facts=lambda a, b: [Claim("min {} {} ≤ result".format(a, b),
                        "result >= {}.min({})".format(a, b),
                        "a midpoint lies between its ends"),
                  Claim("result ≤ max {} {}".format(a, b),
                        "result <= {}.max({})".format(a, b))], params=(U32, U32), ret=U32,
    rust=lambda a, b: "{}.midpoint({})".format(a, b),
    antt=lambda a, b: "(({} + {}) / 2)".format(a, b),
    py=lambda a, b: (a + b) // 2,
    tier="pinned", cite=_ARITH + ":202",
    note="the ℕ sum is exact, and no u32 could hold it",
    interval=lambda x, y: ((x[0] + y[0]) // 2, (x[1] + y[1]) // 2),
))

_add(Op(
    name="count_ones",
    facts=lambda a: [Claim("result ≤ 32", "result <= 32",
                     "the library's own contract says `× result ≤ $bits`")], params=(U32,), ret=U32,
    rust=lambda a: "{}.count_ones()".format(a),
    antt=lambda a: "(count_ones 32 {})".format(a),
    py=lambda a: bin(a).count("1"),
    tier="documented", cite="rattle/library/core/src/num/bits.rt:16, "
                            "rattle/library/core/specs/Numbers/Bits.antt:49",
    note="contract quoted; the import path for `count_ones` is inferred",
    interval=lambda x: (0, 32),
))

_add(Op(
    name="rotate_left", obligation=False, params=(U32, U32), ret=U32,
    rust=lambda a, k: "{}.rotate_left({})".format(a, k),
    antt=lambda a, k: "(rotate_left 32 {} {})".format(a, k),
    py=lambda a, k: ((a << (k % 32)) | (a >> ((32 - (k % 32)) % 32))) & MASK32,
    tier="documented", cite="rattle/library/core/src/num/bits.rt:37, "
                            "rattle/library/core/specs/Numbers/Bits.antt:57",
    note="contract quoted; the import path is inferred",
    const_args=(1,), const_range={1: (0, 31)},
    interval=lambda x, k: FULL32,
))


# ---------------------------------------------------------------------------
# Signed arithmetic.  A contract sees an `i32` as a ℤ, with its own operators,
# and the library states the wrapping ones through `specs.int.wrapped`, which a
# generated crate has to import from core.
# ---------------------------------------------------------------------------

_SIGNED = "rattle/library/core/src/num/signed/arithmetic.rt"
_INT = "rattle/library/core/specs/Numbers/Int.antt:75"

_add(Op(
    name="wrapping_add_i", params=(I32, I32), ret=I32,
    rust=lambda a, b: "{}.wrapping_add({})".format(a, b),
    antt=lambda a, b: "(wrapped 32 ({} +ℤ {}))".format(a, b),
    py=lambda a, b: wrapped32(a + b),
    tier="documented", cite=_SIGNED + ":15, " + _INT,
    note="the contract is quoted; the import path for `wrapped` is inferred",
    interval=lambda x, y: FULL_I32,
))

_add(Op(
    name="wrapping_sub_i", params=(I32, I32), ret=I32,
    rust=lambda a, b: "{}.wrapping_sub({})".format(a, b),
    antt=lambda a, b: "(wrapped 32 ({} -ℤ {}))".format(a, b),
    py=lambda a, b: wrapped32(a - b),
    tier="documented", cite=_SIGNED + ":22, " + _INT,
    interval=lambda x, y: FULL_I32,
))

_add(Op(
    name="wrapping_mul_i", params=(I32, I32), ret=I32,
    rust=lambda a, b: "{}.wrapping_mul({})".format(a, b),
    antt=lambda a, b: "(wrapped 32 ({} *ℤ {}))".format(a, b),
    py=lambda a, b: wrapped32(a * b),
    tier="documented", cite=_SIGNED + ":29, " + _INT,
    interval=lambda x, y: FULL_I32,
))

_add(Op(
    name="add_exact_i", obligation=True, params=(I32, I32), ret=I32,
    rust=lambda a, b: "({} + {})".format(a, b),
    antt=lambda a, b: "({} +ℤ {})".format(a, b),
    py=lambda a, b: a + b,
    tier="documented", cite=_GUIDE, note="obligation: no signed overflow",
    interval=lambda x, y: (x[0] + y[0], x[1] + y[1])
    if I32_MIN <= x[0] + y[0] and x[1] + y[1] <= I32_MAX else None,
))

_add(Op(
    name="sub_exact_i", obligation=True, params=(I32, I32), ret=I32,
    rust=lambda a, b: "({} - {})".format(a, b),
    antt=lambda a, b: "({} -ℤ {})".format(a, b),
    py=lambda a, b: a - b,
    tier="documented", cite=_GUIDE, note="obligation: no signed overflow",
    interval=lambda x, y: (x[0] - y[1], x[1] - y[0])
    if I32_MIN <= x[0] - y[1] and x[1] - y[0] <= I32_MAX else None,
))

_add(Op(
    name="mul_exact_i", obligation=True, params=(I32, I32), ret=I32,
    rust=lambda a, b: "({} * {})".format(a, b),
    antt=lambda a, b: "({} *ℤ {})".format(a, b),
    py=lambda a, b: a * b,
    tier="documented", cite=_GUIDE, note="obligation: no signed overflow",
    interval=lambda x, y: _mul_span(x, y),
))


def _mul_span(x: Interval, y: Interval) -> Optional[Interval]:
    corners = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    low, high = min(corners), max(corners)
    return (low, high) if I32_MIN <= low and high <= I32_MAX else None


# ---------------------------------------------------------------------------
# Operators with no contract.  Their run-time meaning is known and tested
# against rustc, but we have no AnTT spelling for them, so they can only appear
# when the generator is not writing contracts -- which is the right trade when
# the hunt is for crashes and miscompiles rather than for proofs.
# ---------------------------------------------------------------------------

_add(Op(
    name="leading_zeros", params=(U32,), ret=U32,
    rust=lambda a: "{}.leading_zeros()".format(a),
    antt=lambda a: "(no spec)", py=lambda a: 32 - a.bit_length(),
    tier="runtime", cite="rattle/library/core/src/num/bits.rt:23 (a predicate)",
    interval=lambda x: (0, 32),
))

_add(Op(
    name="trailing_zeros", params=(U32,), ret=U32,
    rust=lambda a: "{}.trailing_zeros()".format(a),
    antt=lambda a: "(no spec)",
    py=lambda a: 32 if a == 0 else (a & -a).bit_length() - 1,
    tier="runtime", cite="rattle/library/core/src/num/bits.rt:30 (a predicate)",
    interval=lambda x: (0, 32),
))

_add(Op(
    name="count_zeros", params=(U32,), ret=U32,
    rust=lambda a: "{}.count_zeros()".format(a),
    antt=lambda a: "(no spec)", py=lambda a: 32 - bin(a).count("1"),
    tier="runtime", interval=lambda x: (0, 32),
))

_add(Op(
    name="swap_bytes", params=(U32,), ret=U32,
    rust=lambda a: "{}.swap_bytes()".format(a),
    antt=lambda a: "(no spec)",
    py=lambda a: int.from_bytes(a.to_bytes(4, "big"), "little"),
    tier="runtime", interval=lambda x: FULL32,
))

_add(Op(
    name="reverse_bits", params=(U32,), ret=U32,
    rust=lambda a: "{}.reverse_bits()".format(a),
    antt=lambda a: "(no spec)",
    py=lambda a: int(format(a, "032b")[::-1], 2),
    tier="runtime", interval=lambda x: FULL32,
))

_add(Op(
    name="rotate_right", params=(U32, U32), ret=U32,
    rust=lambda a, k: "{}.rotate_right({})".format(a, k),
    antt=lambda a, k: "(no spec)",
    py=lambda a, k: ((a >> (k % 32)) | (a << ((32 - (k % 32)) % 32))) & MASK32,
    tier="runtime", const_args=(1,), const_range={1: (0, 31)},
    interval=lambda x, k: FULL32,
))

_add(Op(
    name="wrapping_pow", params=(U32, U32), ret=U32,
    rust=lambda a, k: "{}.wrapping_pow({})".format(a, k),
    antt=lambda a, k: "(no spec)",
    py=lambda a, k: pow(a, k, 1 << 32) if k else 1,
    tier="runtime", const_args=(1,), const_range={1: (0, 12)},
    interval=lambda x, k: FULL32,
))

_add(Op(
    name="isqrt", params=(U32,), ret=U32,
    rust=lambda a: "{}.isqrt()".format(a),
    antt=lambda a: "(no spec)",
    py=lambda a: int(a ** 0.5) if a < (1 << 26) else _isqrt(a),
    tier="runtime", cite="rattle/library/core/src/num/unsigned/powers.rt:152 "
                         "(relational, so no term to equate)",
    interval=lambda x: (0, 65535),
))


def _isqrt(n: int) -> int:
    low, high = 0, 65536
    while low < high:
        mid = (low + high + 1) // 2
        if mid * mid <= n:
            low = mid
        else:
            high = mid - 1
    return low


def rows(tiers: Sequence[str]) -> List[Op]:
    return [op for op in OPS.values() if op.tier in tiers]


def by_result(tiers: Sequence[str], ret: str) -> List[Op]:
    return [op for op in rows(tiers) if op.ret == ret]
