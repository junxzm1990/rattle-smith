"""Programs whose local and literal types are left to inference.

The front end (source -> MIR) is not proved; a verdict is about the MIR, so if
elaboration infers the wrong types the proof is of a different program. This
schema aims at that surface while staying valid Rust, so rustc is a sound
reference.

The width is carried by one typed parameter. Everything after -- the
accumulator, every literal operand -- is written with no type, so the front
end must infer it from that parameter. The oracle knows the width by
construction; rustc confirms it; a front end that infers a different width
produces a different value, which shows up as a run mismatch while the twin
agrees.

(An earlier version pinned the width only by a trailing `let x: W = acc`. That
is not valid Rust: a method call on `acc` before its type is fixed is
`E0689: ambiguous numeric type`. The type must be known before the first
method, which is why it rides a parameter.)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple

WIDTHS = {"u8": 8, "u16": 16, "u32": 32}


def mask(width: str) -> int:
    return (1 << WIDTHS[width]) - 1


_OPS = {
    "add": lambda a, b, m: (a + b) & m,
    "sub": lambda a, b, m: (a - b) & m,
    "mul": lambda a, b, m: (a * b) & m,
    "xor": lambda a, b, m: (a ^ b) & m,
    "and": lambda a, b, m: a & b,
    "or":  lambda a, b, m: a | b,
}
_SPELL = {"add": "wrapping_add", "sub": "wrapping_sub", "mul": "wrapping_mul"}
_SYM = {"xor": "^", "and": "&", "or": "|"}


@dataclass
class Infer:
    name: str
    width: str
    seed: int                        # the value passed at the call
    steps: List[Tuple[str, int]]     # (op, unsuffixed operand literal)
    kind: str = "infer"
    ret: str = "u32"

    def size(self) -> int:
        return 1 + len(self.steps)


def evaluate(fn: Infer) -> int:
    m = mask(fn.width)
    acc = fn.seed & m
    for op, operand in fn.steps:
        acc = _OPS[op](acc, operand & m, m)
    return acc & 0xFFFFFFFF


def render(fn: Infer) -> List[str]:
    """`acc` and every operand carry no type; only `seed` does."""
    lines = ["    let mut acc = seed;"]   # acc inferred from the parameter
    for op, operand in fn.steps:
        if op in _SPELL:
            lines.append("    acc = acc.{}({});".format(_SPELL[op], operand))
        else:
            lines.append("    acc = acc {} {};".format(_SYM[op], operand))
    lines.append("    acc as u32")
    return lines
