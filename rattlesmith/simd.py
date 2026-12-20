"""Vectors, where the compiler emits a different instruction set entirely.

By the one metric available -- the opcodes of the emitted machine code --
adding five schemas moved coverage 49% while deepening expressions moved it by
nothing and narrow widths by nothing. New *kinds* of instruction count. A
vector unit is the largest remaining kind: a whole second instruction set that
no generated program has ever reached.

Three other things make it the right surface rather than merely the biggest:

  * It is **unclaimed**. "`Simd<T, N>` has `N` lanes, a power of two up to 64.
    Its operators need no proof: integers wrap, and a shift takes its amount
    modulo the width" (REFERENCE.md). Nothing pins the result, so the oracle is
    the only check there is -- which, since the compiler proves the executable
    meets any claim that is proved of it, is where differential testing still
    has teeth at all.
  * The one genuine miscompilation this project has found was a **vectoriser**
    bug: a loop folded to a single load from the wrong lane.
  * The twin cannot use `std::simd`, which is nightly on stable rustc, so it is
    emitted as **scalar array code instead**. That is not a workaround but a
    better oracle: Rattle computes with vectors, the twin computes the same
    thing one lane at a time, and the Python oracle a third way. Rattle's own
    `tests/library/simd/integers.rt` checks itself exactly so -- "Each
    operation on vectors of integers agrees with scalar code, on random lanes."

Lanes are `u32` only here. The arithmetic is then plain wrapping arithmetic per
lane, so the oracle stays exact without reasoning about widths, and the thing
under test is the vectorisation rather than the element semantics.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Sequence, Tuple

MASK32 = (1 << 32) - 1
LANE_COUNTS = (4, 8, 16)


# name -> (arity, how Rattle spells it, how one lane behaves)
OPS: Dict[str, Tuple[int, str, object]] = {
    "vadd": (2, "({} + {})", lambda a, b: (a + b) & MASK32),
    "vsub": (2, "({} - {})", lambda a, b: (a - b) & MASK32),
    "vmul": (2, "({} * {})", lambda a, b: (a * b) & MASK32),
    "vand": (2, "({} & {})", lambda a, b: a & b),
    "vor": (2, "({} | {})", lambda a, b: a | b),
    "vxor": (2, "({} ^ {})", lambda a, b: a ^ b),
    "vnot": (1, "(!{})", lambda a: (~a) & MASK32),
}


@dataclass
class SimdExpr:
    kind: str                  # op | local | splat | lanes
    op: str = ""
    args: List["SimdExpr"] = field(default_factory=list)
    name: str = ""
    arg: str = ""              # the u32 parameter a splat broadcasts
    values: List[int] = field(default_factory=list)   # for `lanes`

    def children(self) -> Sequence["SimdExpr"]:
        return list(self.args)

    def size(self) -> int:
        return 1 + sum(child.size() for child in self.args)


@dataclass
class Simd:
    """`fn f(a: u32, ..) -> u32`: vector arithmetic, folded back to a scalar.

    The result is reduced by combining every lane, so a miscompilation in any
    one of them reaches the checksum. Reducing to a single lane would hide the
    other fifteen, which is the same mistake as a binding the result never
    reads.
    """

    name: str
    params: List[object]       # ir.Param, all u32
    lets: List[Tuple[str, SimdExpr]]
    result: SimdExpr
    lanes: int = 4
    kind: str = "simd"
    ret: str = "u32"

    @property
    def vector(self) -> str:
        return "u32x{}".format(self.lanes)

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


def render(expr: SimdExpr, dialect: str, lanes: int = 4) -> str:
    """Vector source for Rattle; `dialect` never changes an expression here.

    The scalar twin is not built from these strings at all -- it is emitted as
    a loop over arrays by `emit`, because `std::simd` is nightly on stable
    rustc. Keeping the two renderings structurally different is the point: an
    agreement between them is worth more than an agreement between two spellings
    of the same code.
    """
    vector = "u32x{}".format(lanes)
    if expr.kind == "op":
        shape = OPS[expr.op][1]
        return shape.format(*[render(a, dialect, lanes) for a in expr.args])
    if expr.kind == "local":
        return expr.name
    if expr.kind == "splat":
        return "{}::splat({})".format(vector, expr.arg)
    return "{}::from_array([{}])".format(
        vector, ", ".join("{}u32".format(v) for v in expr.values))


def evaluate(expr: SimdExpr, env: Dict[str, List[int]],
             ints: Dict[str, int], lanes: int = 4) -> List[int]:
    """Every lane, as a list. The oracle is element-wise by construction."""
    if expr.kind == "op":
        arity, _, apply = OPS[expr.op]
        parts = [evaluate(a, env, ints, lanes) for a in expr.args]
        return [apply(*[p[i] for p in parts]) for i in range(lanes)]
    if expr.kind == "local":
        return list(env[expr.name])
    if expr.kind == "splat":
        return [ints[expr.arg] & MASK32] * lanes
    return [v & MASK32 for v in expr.values]


def fold(values: Sequence[int]) -> int:
    """Every lane into one scalar, so none of them can go unobserved."""
    out = 0
    for v in values:
        out = (out ^ v) & MASK32
        out = (out * 16777619) & MASK32      # an FNV step, to order the lanes
    return out


def scalar_lines(fn, name_of_result: str = "out") -> List[str]:
    """The twin's body: the same computation, one lane at a time.

    `std::simd` is nightly, so the twin cannot use vectors even if it wanted to
    -- and it should not want to. Rattle computes this with a vector unit and
    the twin computes it with an array, so an agreement between them says the
    vectorisation is right, which is the whole point. Two spellings of the same
    vector code would say nothing.

    Emitted in flattened form, one binding per node, because a nested vector
    expression has no array equivalent that reads well: every operand has to be
    an array already so it can be indexed lane by lane.
    """
    lines: List[str] = []
    seen: Dict[int, str] = {}
    counter = [0]

    def emit(expr: SimdExpr) -> str:
        key = id(expr)
        if key in seen:
            return seen[key]
        if expr.kind == "local":
            seen[key] = expr.name
            return expr.name
        if expr.kind == "splat":
            counter[0] += 1
            here = "s{}_{}".format(fn.name, counter[0])
            lines.append("    let {}: [u32; {}] = [{}; {}];".format(
                here, fn.lanes, expr.arg, fn.lanes))
            seen[key] = here
            return here
        if expr.kind == "lanes":
            counter[0] += 1
            here = "s{}_{}".format(fn.name, counter[0])
            lines.append("    let {}: [u32; {}] = [{}];".format(
                here, fn.lanes,
                ", ".join("{}u32".format(v) for v in expr.values)))
            seen[key] = here
            return here
        parts = [emit(a) for a in expr.args]
        counter[0] += 1
        here = "s{}_{}".format(fn.name, counter[0])
        shape = OPS[expr.op][1]
        per_lane = ", ".join(
            shape.format(*["{}[{}]".format(p, i) for p in parts])
            if expr.op not in ("vadd", "vsub", "vmul") else
            "{}[{}].wrapping_{}({}[{}])".format(
                parts[0], i, {"vadd": "add", "vsub": "sub", "vmul": "mul"}[expr.op],
                parts[1], i)
            for i in range(fn.lanes))
        lines.append("    let {}: [u32; {}] = [{}];".format(here, fn.lanes, per_lane))
        seen[key] = here
        return here

    for let_name, body in fn.lets:
        built = emit(body)
        lines.append("    let {}: [u32; {}] = {};".format(
            let_name, fn.lanes, built))
    final = emit(fn.result)
    # The fold, spelled the same way the oracle folds: every lane reaches the
    # answer, so a wrong lane cannot hide behind a right one.
    lines.append("    let mut {}: u32 = 0;".format(name_of_result))
    lines.append("    for lane in {} {{".format(final))
    lines.append("        {0} = ({0} ^ lane).wrapping_mul(16777619);".format(
        name_of_result))
    lines.append("    }")
    lines.append("    {}".format(name_of_result))
    return lines
