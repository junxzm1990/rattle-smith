"""Sixty-four bit arithmetic, and the widening that reaches it.

The operator table has carried a `widen` row (`u32 as u64`) since the start and
the campaign census has always reported it as "not generated, so not tested" --
because every generated expression is `u32`, so nothing can consume a `u64`.
That left Rattle's 64-bit code generation exercised only through `mix`, the
fixed FNV step in the prelude, and the widening itself never exercised at all.

Mixed width is worth reaching. A `u64` multiply is a different lowering from a
`u32` one, a widening is where range facts have to be carried across a type,
and the rustc bug this project has already found lives in exactly this family:
an operation whose result the compiler thinks it knows in a narrower form.

What is generated here is deliberately narrow. Only three `u64` operations are
*confirmed* to work, by the one piece of `u64` code that compiles and proves
today -- `mix` in the prelude uses `^` and `wrapping_mul`, and `fold_slice`
uses `e as u64`. Everything else is a reasonable guess about a standard integer
method, and a guess that turns out wrong makes every seed in a campaign fail
for a reason that has nothing to do with the compiler. So the confirmed three
are the default and the rest wait behind `Config.wide_guessed`, for a probe to
settle once there is a compiler to ask.

A `Wide` function states no spec, like a `MaybeNan` one: every operation here
wraps or is a widening, so none of them leaves a proof obligation, and there is
nothing for the prover to be asked.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Sequence, Tuple

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
U64 = "u64"


def _mask(value: int) -> int:
    return value & MASK64


# name -> (arity, spelling, semantics, confirmed)
# "confirmed" means a compiler has been asked. `^`, `wrapping_mul` and `as u64`
# were confirmed by `mix` and `fold_slice`; `wrapping_add`, `wrapping_sub`, `&`
# and `|` by one probe each (section T), all four of which held. The flag is
# kept with nothing behind it, for the next operator that is only a guess.
OPS: Dict[str, Tuple[int, object, object, bool]] = {
    "wxor": (2, lambda a, b: "({} ^ {})".format(a, b),
             lambda a, b: _mask(a ^ b), True),
    "wmul": (2, lambda a, b: "{}.wrapping_mul({})".format(a, b),
             lambda a, b: _mask(a * b), True),
    "wadd": (2, lambda a, b: "{}.wrapping_add({})".format(a, b),
             lambda a, b: _mask(a + b), True),
    "wsub": (2, lambda a, b: "{}.wrapping_sub({})".format(a, b),
             lambda a, b: _mask(a - b), True),
    "wand": (2, lambda a, b: "({} & {})".format(a, b),
             lambda a, b: a & b, True),
    "wor": (2, lambda a, b: "({} | {})".format(a, b),
            lambda a, b: a | b, True),
}


def table(guessed: bool) -> Dict[str, Tuple[int, object, object, bool]]:
    if guessed:
        return OPS
    return {name: row for name, row in OPS.items() if row[3]}


@dataclass
class WideExpr:
    """A `u64` expression: an operator, a local, a widened argument, a literal."""

    kind: str                  # op | local | from_arg | literal
    op: str = ""
    args: List["WideExpr"] = field(default_factory=list)
    name: str = ""
    arg: str = ""              # the u32 parameter that gets widened
    value: int = 0

    def children(self) -> Sequence["WideExpr"]:
        return list(self.args)

    def size(self) -> int:
        return 1 + sum(child.size() for child in self.args)


@dataclass
class Wide:
    """`fn f(a: u32, ..) -> u64`, whose result joins the checksum directly.

    No cast at the call site, unlike every `u32` schema: the result is already
    the width the checksum folds, so `main` does `mix(h, f(..))` with nothing
    in between and no `cast-h` goal to answer.
    """

    name: str
    params: List[object]       # ir.Param, all u32
    lets: List[Tuple[str, WideExpr]]
    result: WideExpr
    kind: str = "wide"
    ret: str = U64

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


def render(expr: WideExpr, dialect: str, guessed: bool = False) -> str:
    if expr.kind == "op":
        _, spell, _, _ = OPS[expr.op]
        return spell(*[render(a, dialect, guessed) for a in expr.args])
    if expr.kind == "local":
        return expr.name
    if expr.kind == "literal":
        return "0x{:016x}u64".format(expr.value)
    # The widening itself -- the `widen` row, finally reachable.
    return "({} as u64)".format(expr.arg)


def evaluate(expr: WideExpr, env: Dict[str, int], ints: Dict[str, int],
             guessed: bool = False) -> int:
    if expr.kind == "op":
        _, _, apply, _ = OPS[expr.op]
        return apply(*[evaluate(a, env, ints, guessed) for a in expr.args])
    if expr.kind == "local":
        return env[expr.name]
    if expr.kind == "literal":
        return expr.value
    return ints[expr.arg] & MASK32
