"""Floating point, compared bit for bit.

IEEE 754 is exacting and widely got wrong, which makes it good hunting ground:
the same program compiled two ways has to produce not merely a close answer but
the identical one. Python's floats are IEEE doubles, so the oracle is exact
rather than approximate, and `to_bits()` folds the result into the checksum
without a narrowing cast to argue about.

Everything here is built so that no operation can reach a NaN from finite
inputs, because a NaN payload is the one place where "identical" is not
guaranteed to mean anything:

  * values start as `u32 % 1000`, which a double represents exactly;
  * a divisor is always at least one;
  * `sqrt` is not generated, since a subtraction can go negative;
  * magnitudes stay far below the overflow threshold, so no infinity arises
    and therefore no `inf - inf`.

The second mode drops every one of those restrictions. `MaybeNan<f64>` is the
type for arithmetic that is allowed to reach a NaN, and the reference is blunt
about what that buys: "`Simd` and `MaybeNan` have no goals about NaN"
(skills/rattle/references/large.md), and `errors.md` lists `MaybeNan<f64>` as
the answer to an open `not_nan_mul-result`. So a `MaybeNan` function raises no
proof obligation at all, which is what lets float code appear in a crate that
also writes contracts -- an `f64` one cannot, because every operator leaves a
`NotNan` goal that this generator has no way to discharge.

That mode generates `sqrt` of a negative, `inf - inf` and `0.0 / 0.0` on
purpose. Two things are then unspecified and must not reach the checksum:

  * a NaN payload, which no dialect promises to agree on; and
  * the sign of a zero out of `min`/`max`, which IEEE-754 minNum leaves open.

`nan_bits` folds both to a fixed value, in the emitted program and in the
oracle alike, so what is compared is only what is actually specified.
"""

from __future__ import annotations

import math
import struct
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

F64 = "f64"
F32 = "f32"

NAN = float("nan")
INF = float("inf")


def _signed(whole, of: float) -> float:
    """`whole` as a float, carrying `of`'s sign when the result is zero."""
    value = float(whole)
    return math.copysign(value, of) if value == 0.0 else value


def to_bits(value: float) -> int:
    """`f64::to_bits`, the same way both dialects compute it."""
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def to_bits32(value: float) -> int:
    """`f32::to_bits`. The value is already single-precision; this reads it."""
    return struct.unpack("<I", struct.pack("<f", value))[0]


def narrow(value: float) -> float:
    """Round a double to the nearest `f32`, which is what an `f32` op returns.

    Python has only doubles, so a single-precision program is modelled by
    narrowing after every operation. That is exact rather than approximate:
    for `+`, `-`, `*`, `/` and `sqrt`, rounding in a format with at least
    `2p + 2` bits and then to the target is the same as rounding once, and a
    double's 53 bits clear the 50 that `f32`'s 24-bit significand asks for.
    So no double-rounding error can hide here.
    """
    if math.isnan(value):
        return NAN
    try:
        return struct.unpack("<f", struct.pack("<f", value))[0]
    except OverflowError:
        # Beyond f32's range the pack raises where the hardware gives infinity.
        return math.copysign(INF, value)


# name -> (arity, Rust/Rattle spelling, Python semantics)
OPS: Dict[str, Tuple[int, object, object]] = {
    "add_f": (2, lambda a, b: "({} + {})".format(a, b), lambda a, b: a + b),
    "sub_f": (2, lambda a, b: "({} - {})".format(a, b), lambda a, b: a - b),
    "mul_f": (2, lambda a, b: "({} * {})".format(a, b), lambda a, b: a * b),
    "div_f": (2, lambda a, b: "({} / {})".format(a, b), lambda a, b: a / b),
    "min_f": (2, lambda a, b: "{}.min({})".format(a, b), lambda a, b: min(a, b)),
    "max_f": (2, lambda a, b: "{}.max({})".format(a, b), lambda a, b: max(a, b)),
    # `neg_f` is deliberately absent. It is the ready source of negative zero,
    # and `f64::min`/`max` on signed zeros is unspecified in IEEE-754 minNum --
    # Rust may return either operand while Python's builtins always return the
    # first. A program whose answer is not determined is not a test of anything,
    # and it showed up as a one-bit checksum difference: the sign bit.
    # `floor` and `trunc` keep the sign of a zero result, as IEEE requires:
    # `(-0.5).trunc()` is `-0.0`, not `0.0`. Python's `int()` throws that away,
    # which showed up as a one-bit checksum difference -- the sign bit again.
    "floor_f": (1, lambda a: "{}.floor()".format(a), lambda a: _signed(math.floor(a), a)),
    "trunc_f": (1, lambda a: "{}.trunc()".format(a), lambda a: _signed(math.trunc(a), a)),
}


# Python raises where IEEE returns a value, in four places that `MaybeNan` code
# reaches on purpose: `1.0 / 0.0` raises ZeroDivisionError, `math.sqrt(-4.0)`
# raises ValueError, and `math.floor`/`math.trunc` raise on an infinity or a
# NaN. Each wrapper below returns what the hardware returns instead.


def _rounds(value: float, how) -> float:
    """`floor`/`trunc`/`ceil`, which are the identity on a NaN or an infinity."""
    if math.isnan(value) or math.isinf(value):
        return value
    return _signed(how(value), value)


def _div(a: float, b: float) -> float:
    if math.isnan(a) or math.isnan(b):
        return NAN
    if b == 0.0:
        if a == 0.0:
            return NAN                       # 0/0, either sign
        return math.copysign(INF, a) * math.copysign(1.0, b)
    if math.isinf(a) and math.isinf(b):
        return NAN                           # inf/inf
    return a / b


def _sqrt(a: float) -> float:
    if math.isnan(a):
        return NAN
    if a < 0.0:
        return NAN                            # sqrt of a negative, but not -0.0
    return math.sqrt(a)                       # math.sqrt(-0.0) is -0.0 already


class Indeterminate(Exception):
    """This program's answer is not fixed by the standard, so it tests nothing.

    IEEE-754 `minNum` does not say which operand `min(-0.0, 0.0)` returns, and
    the two platforms genuinely differ:

        (-0.0).min(0.0)        arm64: -0.0      x86-64: +0.0

    Canonicalising a zero in `nan_bits` does not rescue this, because the
    undetermined sign escapes into a magnitude:

        1.0 / (-0.0).min(0.0)  arm64: -inf      x86-64: +inf

    `neg_f` was left out of the plain `f64` table for exactly this reason, and
    adding `nan_neg` for `MaybeNan` brought the hazard back -- it showed up as
    a `GEN_BUG` where the oracle and the twin agreed on this machine and
    disagreed on the campaign host. A seed that raises this is skipped: a
    program whose answer is not determined cannot be evidence either way.
    """


def _both_zero_opposite_signs(a: float, b: float) -> bool:
    return (a == 0.0 and b == 0.0
            and math.copysign(1.0, a) != math.copysign(1.0, b))


def _least(a: float, b: float) -> float:
    """`f64::min`: a NaN loses to a number, and only two NaNs give a NaN.

    The language test pins this: `wide.min(no_wide) == wide` and
    `no_wide.min(no_wide).is_nan()`. Python's `min` returns its first argument
    instead, so it cannot be used here.
    """
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    if _both_zero_opposite_signs(a, b):
        raise Indeterminate("min of +0.0 and -0.0")
    return min(a, b)


def _greatest(a: float, b: float) -> float:
    if math.isnan(a):
        return b
    if math.isnan(b):
        return a
    if _both_zero_opposite_signs(a, b):
        raise Indeterminate("max of +0.0 and -0.0")
    return max(a, b)


def _round_half_away(a: float) -> float:
    """`f64::round` rounds a half away from zero; Python's `round` is banker's."""
    if math.isnan(a) or math.isinf(a):
        return a
    return _signed(math.copysign(math.floor(abs(a) + 0.5), a), a)


def _clamp(a: float, lo: float, hi: float) -> float:
    """`f64::clamp`, which keeps a NaN and needs `lo <= hi` (the generator
    only ever emits literal bounds in that order)."""
    if math.isnan(a):
        return NAN
    return lo if a < lo else (hi if a > hi else a)


# The operators of `MaybeNan<f64>`, which exist only in that mode. They are
# free to reach a NaN or an infinity, so each one goes through the wrappers.
NAN_OPS: Dict[str, Tuple[int, object, object]] = {
    "nan_add": (2, lambda a, b: "({} + {})".format(a, b),
                lambda a, b: a + b),
    "nan_sub": (2, lambda a, b: "({} - {})".format(a, b),
                lambda a, b: a - b),
    "nan_mul": (2, lambda a, b: "({} * {})".format(a, b),
                lambda a, b: a * b),
    "nan_div": (2, lambda a, b: "({} / {})".format(a, b), _div),
    "nan_min": (2, lambda a, b: "{}.min({})".format(a, b), _least),
    "nan_max": (2, lambda a, b: "{}.max({})".format(a, b), _greatest),
    "nan_sqrt": (1, lambda a: "{}.sqrt()".format(a), _sqrt),
    "nan_abs": (1, lambda a: "{}.abs()".format(a), abs),
    "nan_neg": (1, lambda a: "(-{})".format(a), lambda a: -a),
    "nan_floor": (1, lambda a: "{}.floor()".format(a),
                  lambda a: _rounds(a, math.floor)),
    "nan_ceil": (1, lambda a: "{}.ceil()".format(a),
                 lambda a: _rounds(a, math.ceil)),
    "nan_trunc": (1, lambda a: "{}.trunc()".format(a),
                  lambda a: _rounds(a, math.trunc)),
    "nan_round": (1, lambda a: "{}.round()".format(a), _round_half_away),
}


def table(nan: bool) -> Dict[str, Tuple[int, object, object]]:
    return NAN_OPS if nan else OPS


# A NaN payload and the sign of a zero out of `min`/`max` are both unspecified,
# so neither may reach a checksum that two compilers are required to match on.
QUIET_NAN = 0x7FF8_0000_0000_0000
QUIET_NAN32 = 0x7FC0_0000


def nan_bits(value: float, width: str = F64) -> int:
    """What the emitted `nan_bits` helper computes, in Python."""
    if math.isnan(value):
        return QUIET_NAN32 if width == F32 else QUIET_NAN
    if value == 0.0:                          # also catches -0.0
        return 0
    return to_bits32(value) if width == F32 else to_bits(value)


@dataclass
class FloatExpr:
    """A float expression: an operator, a local, or a value from an argument."""

    kind: str                  # op | local | from_arg | literal
    op: str = ""
    args: List["FloatExpr"] = field(default_factory=list)
    name: str = ""
    arg: str = ""              # the u32 parameter a value comes from
    offset: int = 0            # `+ offset` before the cast, to keep it nonzero
    value: float = 0.0
    lo: float = 0.0            # `clamp` bounds, always emitted with lo <= hi
    hi: float = 0.0

    def children(self) -> Sequence["FloatExpr"]:
        return list(self.args)

    def size(self) -> int:
        return 1 + sum(child.size() for child in self.args)


@dataclass
class Floats:
    """`fn f(a: u32, ..) -> f64`, whose result reaches the checksum as bits."""

    name: str
    params: List[object]       # ir.Param, all u32
    lets: List[Tuple[str, FloatExpr]]
    result: FloatExpr
    kind: str = "floats"
    ret: str = F64
    # `MaybeNan<f64>` instead of `f64`: a NaN is allowed, and no goal is raised.
    nan: bool = False
    # "both widths have the same methods" (tests/language/maybe_nan). Single
    # precision rounds after every step, which is its own hunting ground:
    # excess precision and double rounding are classic ways to get this wrong.
    width: str = F64

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()

    def spell(self, dialect: str) -> str:
        """How this function's type is written in `dialect`."""
        if self.nan and dialect == "rattle":
            return "MaybeNan<{}>".format(self.width)
        return self.width


def render(expr: FloatExpr, dialect: str, nan: bool = False,
           width: str = F64) -> str:
    if expr.kind == "op":
        _, spell, _ = table(nan)[expr.op]
        return spell(*[render(a, dialect, nan, width) for a in expr.args])
    if expr.kind == "local":
        return expr.name
    if expr.kind == "clamp":
        inner = render(expr.args[0], dialect, nan, width)
        return "{}.clamp({:.1f}, {:.1f})".format(inner, expr.lo, expr.hi)
    if expr.kind == "literal":
        # The suffix matters: `43.0.max(x)` is an ambiguous numeric type, and
        # rustc refuses it. `43.0f64.max(x)` is fine in both dialects.
        # Under `MaybeNan` in Rattle the bare literal is what is wanted: "a
        # float literal with no suffix is a `MaybeNan` where one is expected"
        # (REFERENCE.md), and an `f64` suffix would be the wrong type there.
        if nan and dialect == "rattle":
            return "{:.1f}".format(expr.value)
        return "{:.1f}{}".format(expr.value, width)
    # A value drawn from a u32 argument. Outside `MaybeNan` mode `%` keeps it
    # small enough for a double to hold exactly and the offset keeps a divisor
    # away from zero; under `MaybeNan` neither is needed for soundness, but the
    # same shape is kept so the two modes stay comparable.
    # `+` leaves an `overflow_add` goal even here, where the value is plainly
    # below 1001. `wrapping_add` leaves none and is the same number, since
    # `a % 1000` is under 1000 and the offset is single-digit.
    cast = "(({} % 1000).wrapping_add({}) as {})".format(
        expr.arg, expr.offset, width)
    if nan and dialect == "rattle":
        # `as f32` gives an `f32`; `MaybeNan::new` is what lifts it. The test
        # spells the narrow one `MaybeNan::<f32>::new`, since `new` alone
        # cannot tell which width is meant.
        if width == F32:
            return "MaybeNan::<f32>::new({})".format(cast)
        return "MaybeNan::new({})".format(cast)
    return cast


def evaluate(expr: FloatExpr, env: Dict[str, float], ints: Dict[str, int],
             nan: bool = False, width: str = F64) -> float:
    # Narrowing after each step is what makes the oracle an `f32` machine
    # rather than a double one. See `narrow`.
    step = narrow if width == F32 else (lambda v: v)
    if expr.kind == "op":
        _, _, apply = table(nan)[expr.op]
        return step(apply(*[evaluate(a, env, ints, nan, width)
                            for a in expr.args]))
    if expr.kind == "local":
        return env[expr.name]
    if expr.kind == "clamp":
        return step(_clamp(evaluate(expr.args[0], env, ints, nan, width),
                           expr.lo, expr.hi))
    if expr.kind == "literal":
        return step(expr.value)
    return step(float((ints[expr.arg] % 1000) + expr.offset))
