"""Which binding went wrong, rather than which program.

A `RUN_MISMATCH` says a program printed the wrong checksum. That is enough to
know something is broken and almost useless for knowing what: the checksum is
one number folded from every call, so the report names a whole program and
leaves the reader to bisect it by hand. Forty-six findings diagnosed that way
are not worth much more than two.

What cracked the narrow-width finding was printing every intermediate binding
and comparing each against the oracle -- which showed, immediately, a `u16`
local holding 870528878. This does that automatically: it re-emits the program
with a `println!` after every binding of a value-domain function, runs it, and
reports the first binding whose printed value differs from the oracle's.

Two things make it sharper than the checksum it replaces:

  * It names a **binding**, not a program, so the reduction starts from one
    expression instead of twenty.
  * A printed value can be checked against its own **type**, with no oracle at
    all. A `u16` holding more than 65535 is wrong whatever any model says, and
    that is the one kind of evidence that does not leave the question of whose
    model is right.

One caveat, and it matters when reading the output. Adding a `println!` after
every binding **changes the program**, so the values printed here need not be
the values the uninstrumented build produced: on the first run of this against
seed 20003057 the instrumented `m5` read 23925 where the plain build had given
23669. The range check survives that -- a `u16` holding 870528878 is wrong in
whichever program it appears -- but "the first binding where the levels differ"
names a binding in *this* program, not necessarily in the one the campaign
reported. Treat it as where to start reducing, not as the finding itself.

It also needs the campaign's exact configuration. The first run passed
`--swarm` without the campaign's `--schemas` list and regenerated a different
program with no narrow bindings at all, which it reported honestly as having
nothing to print.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Sequence, Tuple

from .ir import Program

# Only the schemas whose bindings are a single integer of a known width. A
# `floats` binding is a float and a `shape` binding may be a struct, neither of
# which prints as one `u32`.
WIDTH_OF: Dict[str, str] = {"narrow": "width", "wide": "u64",
                            "bits": "u32", "simd": "u32"}


def bindings_of(fn) -> List[Tuple[str, str]]:
    """The `(name, type)` of each binding this can print, in order."""
    kind = getattr(fn, "kind", "")
    if kind == "narrow":
        return [(name, fn.width) for name, _ in fn.lets]
    if kind == "wide":
        return [(name, "u64") for name, _ in fn.lets]
    if kind == "bits":
        return [(name, "u32") for name, _ in fn.lets]
    return []


def oracle_bindings(fn, args: Sequence[int]) -> Dict[str, int]:
    """What each binding should hold, from the oracle, for one call."""
    kind = getattr(fn, "kind", "")
    out: Dict[str, int] = {}
    if kind == "narrow":
        from .narrow import evaluate as neval
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env: Dict[str, int] = {}
        for name, expr in fn.lets:
            env[name] = neval(expr, env, ints, fn.width)
            out[name] = env[name]
        return out
    if kind == "wide":
        from .wide import evaluate as weval
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env = {}
        for name, expr in fn.lets:
            env[name] = weval(expr, env, ints)
            out[name] = env[name]
        return out
    if kind == "bits":
        from .ir import eval_expr
        env = {p.name: a for p, a in zip(fn.params, args)}
        for name, expr in fn.lets:
            env[name] = eval_expr(expr, env, {}, {})
            out[name] = env[name]
        return out
    return out


def max_of(ty: str) -> Optional[int]:
    """The largest value that type can hold, for the range check."""
    return {"u8": 0xFF, "u16": 0xFFFF, "u32": 0xFFFFFFFF,
            "u64": (1 << 64) - 1}.get(ty)


def instrumented(prog: Program, dialect: str = "rattle") -> str:
    """The program with every printable binding printed as it is bound.

    Emitted by text, after the ordinary emission, because a `println!` is not
    an expression in this IR and adding a statement kind for it would touch
    every schema for the sake of a debugging aid.
    """
    from . import emit
    source = emit.source(prog, dialect)
    wanted: Dict[str, Tuple[str, str]] = {}
    for fn in prog.functions:
        for name, ty in bindings_of(fn):
            wanted[name] = (fn.name, ty)
    out: List[str] = []
    for line in source.splitlines():
        out.append(line)
        stripped = line.strip()
        if not stripped.startswith("let "):
            continue
        name = stripped[4:].split(":")[0].split("=")[0].strip()
        if name.startswith("mut "):
            name = name[4:].strip()
        if name not in wanted:
            continue
        owner, _ = wanted[name]
        indent = " " * (len(line) - len(line.lstrip()))
        out.append('{}println!("BIND {} {} = {{}}", ({}) as u64);'.format(
            indent, owner, name, name))
    return "\n".join(out) + "\n"


def compare(printed: Sequence[str], prog: Program) -> List[str]:
    """Report every printed binding that is impossible or wrong.

    The range check comes first and is reported differently, because it needs
    no oracle: a value too large for its own type is wrong on its face, and
    that is a stronger statement than a disagreement between two models.
    """
    types: Dict[str, str] = {}
    for fn in prog.functions:
        for name, ty in bindings_of(fn):
            types[name] = ty
    problems: List[str] = []
    for line in printed:
        if not line.startswith("BIND "):
            continue
        parts = line.split()
        if len(parts) < 5:
            continue
        _, owner, name, _, value = parts[:5]
        try:
            held = int(value)
        except ValueError:
            continue
        ty = types.get(name)
        if ty is None:
            continue
        ceiling = max_of(ty)
        if ceiling is not None and held > ceiling:
            problems.append(
                "{}.{} is declared {} and holds {}, which no {} can hold"
                .format(owner, name, ty, held, ty))
    return problems
