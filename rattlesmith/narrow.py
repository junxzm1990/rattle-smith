"""Eight- and sixteen-bit arithmetic, which emits instructions nothing else does.

The width census said no `u8`, no `u16`, no `usize` had ever been generated, so
mixed-width arithmetic was untested. Whether that mattered was measured rather
than assumed, by compiling the same expression at each width and diffing the
opcodes of the emitted functions:

    u32 baseline          eor, mul, orr, ret
    the same at u8        + and, ubfx
    the same at u16       + and, ubfx

`ubfx` is an unsigned bitfield extract: the masking a narrow width forces, which
`u32` code never needs. That is the kind of widening that pays -- adding five
schemas moved machine-code coverage by 49%, while deepening expressions moved it
by nothing. New *kinds* of instruction count; more of the same does not. It is
also a classic place to get compilation wrong, since every operation has to
re-truncate and a missed mask is invisible until a value exceeds the width.

Two decisions keep this free of proof obligations, so it can sit in a crate that
writes contracts, as `bits`, `wide` and `MaybeNan` do:

  * **The parameters are already narrow.** A `u32` argument would need `as u8` to
    get here, and a narrowing cast has to prove the value fits. Taking `u8`
    directly means no narrowing cast exists to prove anything about.
  * **Only wrapping operations.** `wrapping_*` and the bit operations carry no
    obligation at any width, and the widening `as u32` at the end is free.

Whether Rattle spells these as Rust does is a *guess* until a probe says so --
`u8x16` and `u16x8` appear in its SIMD tests, so the types exist, but the scalar
methods are an assumption. `Config.narrow_widths` is off until the `narrow_u8`
and `narrow_u16` probes have run, for the reason the `u64` guesses were kept
behind a flag: a wrong method name fails every seed of a campaign for a reason
that has nothing to do with the compiler.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Sequence, Tuple

# Sub-register widths, and the two that are *wider* than a register. A 128-bit
# integer needs a register pair, which is a separate implementation in the
# backend -- `codegen/baseline/src/long.rt`, with `narrow_long`, `funnel` and
# `shifted_left` -- and nothing generated had ever been wider than `u64`. Since
# the widths needing an explicit extension are where every finding so far
# lives, the widths needing two registers are the natural next place. A probe
# confirmed `u128` and `i128` arithmetic against both compilers first.
WIDTHS = {"u8": 8, "u16": 16, "i8": 8, "i16": 16, "u128": 128, "i128": 128}


def mask_of(width: str) -> int:
    return (1 << WIDTHS[width]) - 1


def is_signed(width: str) -> bool:
    return width.startswith("i")


def as_signed(value: int, bits: int) -> int:
    """A bit pattern read as two's complement."""
    return value - (1 << bits) if value >> (bits - 1) else value


# Operations whose *signed* meaning differs from their unsigned one. Values are
# carried as bit patterns either way, because `wrapping_add`, the bit
# operations, the rotates and `wrapping_shl` are identical on the pattern in
# two's complement -- only comparison, saturation and the right shift read the
# sign.
#
# The sign-extend path is a separate implementation in the backend:
#
#     if scalar.is_signed() { self.extend_if_signed(scalar) }
#     else { self.zero_extend(scalar.width()) }
#
# and `extend_if_signed` emits `SignExtend` for `I8 | I16 | I32`. The confirmed
# defect is a missing `zero_extend`; nothing had ever exercised the other arm at
# a narrow width.
_SIGNED: Dict[str, object] = {
    "nmin": lambda a, b, bits, m: (a if as_signed(a, bits) <= as_signed(b, bits)
                                   else b),
    "nmax": lambda a, b, bits, m: (a if as_signed(a, bits) >= as_signed(b, bits)
                                   else b),
    "nsatadd": lambda a, b, bits, m: _saturate(
        as_signed(a, bits) + as_signed(b, bits), bits) & m,
    "nsatsub": lambda a, b, bits, m: _saturate(
        as_signed(a, bits) - as_signed(b, bits), bits) & m,
}


def _saturate(value: int, bits: int) -> int:
    low, high = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
    return low if value < low else high if value > high else value


# Not generated at a signed width, because their meaning changes rather than
# their arithmetic. `abs_diff` on `i8` returns `u8`, so it needs a cast this
# schema does not emit, and `midpoint` rounds towards zero for a signed type.
# Generating something this oracle cannot model exactly is how a tool starts
# reporting its own errors as findings.
_UNSIGNED_ONLY = ("nabsdiff", "nmid")


# name -> (arity, spelling, semantics on already-masked values)
OPS: Dict[str, Tuple[int, object, object]] = {
    "nadd": (2, lambda a, b: "{}.wrapping_add({})".format(a, b),
             lambda a, b, m: (a + b) & m),
    "nsub": (2, lambda a, b: "{}.wrapping_sub({})".format(a, b),
             lambda a, b, m: (a - b) & m),
    "nmul": (2, lambda a, b: "{}.wrapping_mul({})".format(a, b),
             lambda a, b, m: (a * b) & m),
    "nand": (2, lambda a, b: "({} & {})".format(a, b),
             lambda a, b, m: a & b),
    "nor": (2, lambda a, b: "({} | {})".format(a, b),
            lambda a, b, m: a | b),
    "nxor": (2, lambda a, b: "({} ^ {})".format(a, b),
             lambda a, b, m: a ^ b),
    "nnot": (1, lambda a: "(!{})".format(a),
             lambda a, m: (~a) & m),
    # Every finding so far has been a narrow-width program, so this is the
    # surface worth deepening. All of these are total at any width, so none
    # carries an obligation, and each is checked against rustc before use.
    "nmin": (2, lambda a, b: "{}.min({})".format(a, b),
             lambda a, b, m: min(a, b)),
    "nmax": (2, lambda a, b: "{}.max({})".format(a, b),
             lambda a, b, m: max(a, b)),
    "nabsdiff": (2, lambda a, b: "{}.abs_diff({})".format(a, b),
                 lambda a, b, m: abs(a - b) & m),
    "nsatadd": (2, lambda a, b: "{}.saturating_add({})".format(a, b),
                lambda a, b, m: min(a + b, m)),
    "nsatsub": (2, lambda a, b: "{}.saturating_sub({})".format(a, b),
                lambda a, b, m: max(a - b, 0)),
    # `midpoint` is in the first confirmed finding, so it earns its place.
    "nmid": (2, lambda a, b: "{}.midpoint({})".format(a, b),
             lambda a, b, m: (a & b) + ((a ^ b) >> 1)),
    "nrevbits": (1, lambda a: "{}.reverse_bits()".format(a), None),
    "nswap": (1, lambda a: "{}.swap_bytes()".format(a), None),
    # `rotate_left` and `wrapping_shl` take the amount modulo the width, which
    # is where the width shows up in the semantics rather than just the mask.
    "nrotl": (1, None, None),
    "nshl": (1, None, None),
}

# The two that carry a constant amount are spelled separately, so the amount
# can be rendered into the call and masked the way the width requires.
_AMOUNT_OPS = {"nrotl": ("rotate_left", lambda v, k, bits, m: ((v << (k % bits)) | (v >> ((bits - (k % bits)) % bits))) & m),
               "nrotr": ("rotate_right", lambda v, k, bits, m: ((v >> (k % bits)) | (v << ((bits - (k % bits)) % bits))) & m),
               "nshl": ("wrapping_shl", lambda v, k, bits, m: (v << (k % bits)) & m),
               "nshr": ("wrapping_shr", lambda v, k, bits, m: (v >> (k % bits)) & m)}


def _reverse_bits(value: int, bits: int) -> int:
    out = 0
    for _ in range(bits):
        out = (out << 1) | (value & 1)
        value >>= 1
    return out


def _swap_bytes(value: int, bits: int) -> int:
    out = 0
    for index in range(bits // 8):
        out = (out << 8) | ((value >> (8 * index)) & 0xFF)
    return out


# These two need the width rather than just the mask, so they are applied by
# name in `evaluate` instead of through the table's lambda.
_WIDTH_OPS = {"nrevbits": _reverse_bits, "nswap": _swap_bytes}


@dataclass
class NarrowExpr:
    kind: str                  # op | local | from_arg | literal | recast
    op: str = ""
    args: List["NarrowExpr"] = field(default_factory=list)
    name: str = ""
    arg: str = ""
    value: int = 0
    amount: int = 0            # for `nrotl` and `nshl`
    via: str = ""              # for `recast`: the width passed through

    def children(self) -> Sequence["NarrowExpr"]:
        return list(self.args)

    def size(self) -> int:
        return 1 + sum(child.size() for child in self.args)


@dataclass
class Narrow:
    """`fn f(a: u8, ..) -> u32`: narrow arithmetic, widened for the checksum."""

    name: str
    params: List[object]       # ir.Param, all of `width`
    lets: List[Tuple[str, NarrowExpr]]
    result: NarrowExpr
    width: str = "u8"
    kind: str = "narrow"
    ret: str = "u32"

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


def render(expr: NarrowExpr, dialect: str, width: str = "u8") -> str:
    """Vector-free narrow arithmetic. A `from_arg` now casts.

    The parameters were narrow at first, so that no narrowing cast existed to
    prove anything about. That had two costs. The function could not be called
    from an ordinary expression -- its arguments were `u8`, which the integer
    builder cannot produce -- and the *widening* `as u32` on the way out still
    raised `goal cast-result` under contracts, which was most of campaign 14's
    proof noise.
    """
    if expr.kind == "op":
        if expr.op in _AMOUNT_OPS:
            method = _AMOUNT_OPS[expr.op][0]
            return "{}.{}({})".format(render(expr.args[0], dialect, width),
                                      method, expr.amount)
        _, spell, _ = OPS[expr.op]
        return spell(*[render(a, dialect, width) for a in expr.args])
    if expr.kind == "local":
        return expr.name
    if expr.kind == "literal":
        return "{}{}".format(expr.value, width)
    if expr.kind == "recast":
        # `((x as u8) as u16)`: a second truncation boundary inside the
        # expression, and both narrow widths in one function.
        #
        # A truncation boundary is where the confirmed defect lives -- a narrow
        # value whose register was never masked -- so a schema with exactly one
        # boundary per function was testing the thinnest possible version of
        # it. The width census had also recorded mixed-width arithmetic as
        # never generated.
        return "(({} as {}) as {})".format(
            render(expr.args[0], dialect, width), expr.via, width)
    # `a as u8`: a narrowing cast, which a probe confirms is accepted where
    # nothing is proved. That is the configuration this schema now belongs to.
    return "({} as {})".format(expr.arg, width)


def evaluate(expr: NarrowExpr, env: Dict[str, int], ints: Dict[str, int],
             width: str = "u8") -> int:
    bits = WIDTHS[width]
    m = mask_of(width)
    if expr.kind == "op":
        if expr.op in _AMOUNT_OPS:
            inner = evaluate(expr.args[0], env, ints, width)
            if expr.op == "nshr" and is_signed(width):
                # Arithmetic shift: the sign bit is copied in, not zero.
                return (as_signed(inner, bits) >> (expr.amount % bits)) & m
            return _AMOUNT_OPS[expr.op][1](inner, expr.amount, bits, m)
        if expr.op in _WIDTH_OPS:
            inner = evaluate(expr.args[0], env, ints, width)
            return _WIDTH_OPS[expr.op](inner, bits) & m
        arity, _, apply = OPS[expr.op]
        vals = [evaluate(a, env, ints, width) for a in expr.args]
        if is_signed(width) and expr.op in _SIGNED:
            return _SIGNED[expr.op](*(vals + [bits, m]))
        return apply(*(vals + [m]))
    if expr.kind == "local":
        return env[expr.name]
    if expr.kind == "literal":
        return expr.value & m
    if expr.kind == "recast":
        # Through another width and back. For an unsigned intermediate the
        # inner mask is all that survives, since widening cannot restore what
        # truncation removed.
        #
        # For a *signed* intermediate it is not just a mask: the value is
        # sign-extended on the way back out, so `((x as i8) as u16)` is 65535
        # for `x = 255`, not 255. Masking alone was right only while every
        # width here was unsigned, and adding `i8`/`i16` made it wrong -- which
        # is what 35 of 250 seeds disagreed with rustc about.
        inner = evaluate(expr.args[0], env, ints, width) & mask_of(expr.via)
        if is_signed(expr.via):
            return as_signed(inner, WIDTHS[expr.via]) & m
        return inner
    # `(a as u8)` truncates, which is exactly the mask. A signed narrow cast
    # keeps the same low bits; what differs is how they are *read*, which
    # `as_signed` does at the points that care.
    return ints[expr.arg] & m
