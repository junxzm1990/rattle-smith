"""Generic functions threaded over a u32 computation, to exercise the front end.

Front-end coverage showed generic function definitions at 0%: the generator
emits no `fn f<T>(..)`. Generics drive specialization and inference, and the
documented front-end bugs ("a generic function runs at another type") live
there. A verdict is about the MIR the front end makes; if it specializes a
generic at the wrong type, the proof is of a different program.

Everything here is plain, well-defined Rust: the helpers are identity and
selection, so the value is known by construction and transparent to the
threading. The oracle computes it directly; rustc confirms it; a front end
that mis-specializes produces a different value under its own verdict.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple

# Generic helpers, each transparent at the value level. `k` picks the op.
_HELPERS = [
    # `thread` consumes its single argument into the result, so it needs no
    # bound. `first`/`second` discard one argument, which in Rattle requires
    # the value be droppable; `T: Copy` gives that and is valid in both
    # dialects (u32 is Copy), where an unbounded `T` is linear and rejected.
    ("thread", "fn thread<T>(x: T) -> T { x }"),
    ("first",  "fn first<T: Copy>(a: T, b: T) -> T { let _ = b; a }"),
    ("second", "fn second<T: Copy>(a: T, b: T) -> T { let _ = a; b }"),
]
_OPS = {
    "add": lambda a, b: (a + b) & 0xFFFFFFFF,
    "sub": lambda a, b: (a - b) & 0xFFFFFFFF,
    "mul": lambda a, b: (a * b) & 0xFFFFFFFF,
    "xor": lambda a, b: a ^ b,
}
_SPELL = {"add": "wrapping_add", "sub": "wrapping_sub", "mul": "wrapping_mul"}


@dataclass
class Generic:
    name: str
    seed: int
    steps: List[Tuple[str, int, str]]   # (op, operand, via: direct|thread|first|second)
    kind: str = "generic"
    ret: str = "u32"

    def size(self) -> int:
        return 1 + len(self.steps)


def helpers() -> List[str]:
    return [h for _, h in _HELPERS]


def evaluate(fn: Generic) -> int:
    acc = fn.seed & 0xFFFFFFFF
    for op, operand, _via in fn.steps:
        acc = _OPS[op](acc, operand & 0xFFFFFFFF)
    return acc


def render(fn: Generic) -> List[str]:
    """The body threads `acc` through generic helpers at the inferred type u32.

    `thread(acc)` is `acc`; `first(acc, k)` is `acc`; `second(acc, k)` is `k`.
    Only `thread`/`first` are used on the live value (both identity), so the
    generic's result must be u32 for the arithmetic to typecheck -- the front
    end infers T = u32 at each call. `second` is used to fold a constant in,
    staying transparent.
    """
    lines = ["    let mut acc: u32 = {};".format(fn.seed)]
    for op, operand, via in fn.steps:
        rhs = "{}u32".format(operand)
        if via == "thread":
            value = "thread(acc)"
        elif via == "first":
            value = "first(acc, {}u32)".format(operand)
        else:
            value = "acc"
        if op in _SPELL:
            lines.append("    acc = {}.{}({});".format(value, _SPELL[op], rhs))
        else:
            lines.append("    acc = {} ^ {};".format(value, rhs))
    lines.append("    acc")
    return lines
