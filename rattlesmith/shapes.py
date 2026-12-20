"""Structs, enums and `match`: data with a layout.

Everything else here computes with numbers. A compiler's harder problems are
elsewhere -- how a struct is laid out, where a discriminant goes, how a `match`
lowers into branches -- and none of that is reached by arithmetic alone. This
module adds the smallest amount of data that gets there.

Rattle types are linear unless they implement `Drop`, so every type declared
here derives it; otherwise a value that goes out of scope is an error rather
than a drop.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .ir import Expr, U32
from .ops import MASK32, FULL32


# ---------------------------------------------------------------------------
# A tree of types.  Nesting is the point: the guide warns that a type which is
# "too large, nests too deeply or contains itself may compile and then abort at
# run time", with a depth limit of 128, and generic code is laid out at run time
# rather than monomorphised -- so depth is a stated risk area rather than a
# guess about one.
# ---------------------------------------------------------------------------


@dataclass
class Ty:
    """A generated type. `rust` and `rattle` spell it; `leaves` counts its u32s."""

    kind: str                       # u32 | struct | enum | tuple | array | box | generic
    name: str = ""                  # for the named kinds
    fields: List[Tuple[str, "Ty"]] = field(default_factory=list)
    variants: List[Tuple[str, List["Ty"], bool]] = field(default_factory=list)
    items: List["Ty"] = field(default_factory=list)
    length: int = 0                 # for array
    inner: Optional["Ty"] = None    # for box and generic

    def spell(self, dialect: str = "rattle") -> str:
        if self.kind == "u32":
            return "u32"
        if self.kind == "tuple":
            return "({})".format(", ".join(t.spell(dialect) for t in self.items))
        if self.kind == "array":
            return "[{}; {}]".format(self.inner.spell(dialect), self.length)
        if self.kind == "box":
            return "Box<{}>".format(self.inner.spell(dialect))
        if self.kind == "generic":
            return "{}<{}>".format(self.name, self.inner.spell(dialect))
        return self.name

    def depth(self) -> int:
        kids = ([t for _, t in self.fields]
                + [t for _, payload, _ in self.variants for t in payload]
                + list(self.items)
                + ([self.inner] if self.inner is not None else []))
        return 1 + max([t.depth() for t in kids] or [0])

    def leaves(self) -> int:
        if self.kind == "u32":
            return 1
        if self.kind == "struct":
            return sum(t.leaves() for _, t in self.fields)
        if self.kind == "enum":
            return max([sum(t.leaves() for t in p) for _, p, _ in self.variants] or [0])
        if self.kind == "tuple":
            return sum(t.leaves() for t in self.items)
        if self.kind == "array":
            return self.length * self.inner.leaves()
        return self.inner.leaves()


U32_TY = Ty("u32")


def declarations(ty: Ty, dialect: str = "rattle", seen=None) -> List[str]:
    """Every named type this one needs, innermost first."""
    seen = seen if seen is not None else set()
    out: List[str] = []
    kids = ([t for _, t in ty.fields]
            + [t for _, payload, _ in ty.variants for t in payload]
            + list(ty.items) + ([ty.inner] if ty.inner is not None else []))
    for kid in kids:
        out.extend(declarations(kid, dialect, seen))
    if ty.kind in ("struct", "enum", "generic") and ty.name not in seen:
        seen.add(ty.name)
        out.append(declare(ty, dialect))
    return out


def declare(ty: Ty, dialect: str = "rattle") -> str:
    # Rattle types are linear unless they implement `Drop`; Rust has no such
    # derive and needs none. A generic parameter must be `Drop` too, for the
    # same reason -- and in Rust `T: Drop` would mean something else entirely,
    # so the bound is Rattle-only.
    head = "#[derive(Drop)]\n" if dialect == "rattle" else ""
    if ty.kind == "generic":
        bound = "<T: Drop>" if dialect == "rattle" else "<T>"
        return "{}struct {}{} {{\n    it: T,\n}}".format(head, ty.name, bound)
    if ty.kind == "struct":
        body = "\n".join("    {}: {},".format(n, t.spell(dialect))
                          for n, t in ty.fields)
        return "{}struct {} {{\n{}\n}}".format(head, ty.name, body)
    rows = []
    for name, payload, record in ty.variants:
        if not payload:
            rows.append("    {},".format(name))
        elif record:
            inner = ", ".join("g{}: {}".format(i, t.spell(dialect))
                              for i, t in enumerate(payload))
            rows.append("    {} {{ {} }},".format(name, inner))
        else:
            rows.append("    {}({}),".format(
                name, ", ".join(t.spell(dialect) for t in payload)))
    return "{}enum {} {{\n{}\n}}".format(head, ty.name, "\n".join(rows))


@dataclass
class StructDef:
    name: str
    fields: List[str]

    def declare(self, dialect: str = "rattle") -> str:
        # Rattle types are linear unless they implement `Drop`, so a generated
        # type always derives it. Rust has no such derive, and needs none.
        head = "#[derive(Drop)]\n" if dialect == "rattle" else ""
        body = "\n".join("    {}: u32,".format(f) for f in self.fields)
        return "{}struct {} {{\n{}\n}}".format(head, self.name, body)


@dataclass
class Variant:
    name: str
    # (), ("0",..) for a tuple variant, or named fields for a record variant.
    fields: List[str]
    record: bool = False

    def declare(self) -> str:
        if not self.fields:
            return "    {},".format(self.name)
        if self.record:
            inner = ", ".join("{}: u32".format(f) for f in self.fields)
            return "    {} {{ {} }},".format(self.name, inner)
        return "    {}({}),".format(self.name, ", ".join("u32" for _ in self.fields))


@dataclass
class EnumDef:
    name: str
    variants: List[Variant]

    def declare(self, dialect: str = "rattle") -> str:
        head = "#[derive(Drop)]\n" if dialect == "rattle" else ""
        body = "\n".join(v.declare() for v in self.variants)
        return "{}enum {} {{\n{}\n}}".format(head, self.name, body)


# ---------------------------------------------------------------------------
# Expressions over that data
# ---------------------------------------------------------------------------


@dataclass
class Build(Expr):
    """A value of any generated type.

    One node rather than one per construct: the `Ty` says how to spell it, so
    structs, enums, tuples, arrays, boxes and generic wrappers all share this
    path and nesting comes for free.
    """

    of: Ty
    parts: List[Expr] = field(default_factory=list)
    variant: int = 0            # which variant, when `of` is an enum
    ty: str = ""

    def __post_init__(self) -> None:
        self.ty = self.of.spell()
        self.lo, self.hi = (FULL32 if self.of.kind != "u32"
                            else (self.parts[0].lo, self.parts[0].hi))

    def children(self) -> Sequence[Expr]:
        return list(self.parts)

    @property
    def payload(self) -> List[Ty]:
        if self.of.kind == "enum":
            return self.of.variants[self.variant][1]
        if self.of.kind == "struct":
            return [t for _, t in self.of.fields]
        if self.of.kind == "tuple":
            return list(self.of.items)
        if self.of.kind == "array":
            return [self.of.inner] * self.of.length
        return [self.of.inner]


@dataclass
class Project(Expr):
    """One step into a value: a field, a tuple position, an index, a deref."""

    value: Expr
    step: str                   # field | tuple | index | unbox | generic
    key: object = 0
    result: Optional[Ty] = None
    ty: str = ""

    def __post_init__(self) -> None:
        self.ty = (self.result.spell() if self.result is not None else U32)
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return [self.value]


def spell_build(expr: "Build", dialect: str, parts: Sequence[str]) -> str:
    of = expr.of
    if of.kind == "u32":
        return parts[0]
    if of.kind == "tuple":
        return "({})".format(", ".join(parts))
    if of.kind == "array":
        return "[{}]".format(", ".join(parts))
    if of.kind == "box":
        return "Box::new({})".format(parts[0])
    if of.kind == "generic":
        return "{} {{ it: {} }}".format(of.name, parts[0])
    if of.kind == "struct":
        inner = ", ".join("{}: {}".format(n, p)
                          for (n, _), p in zip(of.fields, parts))
        return "{} {{ {} }}".format(of.name, inner)
    name, payload, record = of.variants[expr.variant]
    if not payload:
        return "{}::{}".format(of.name, name)
    if record:
        inner = ", ".join("g{}: {}".format(i, p) for i, p in enumerate(parts))
        return "{}::{} {{ {} }}".format(of.name, name, inner)
    return "{}::{}({})".format(of.name, name, ", ".join(parts))


def spell_project(expr: "Project", dialect: str, value: str) -> str:
    if expr.step == "field":
        return "{}.{}".format(value, expr.key)
    if expr.step == "tuple":
        return "{}.{}".format(value, expr.key)
    if expr.step == "index":
        return "{}[{}]".format(value, expr.key)
    if expr.step == "generic":
        return "{}.it".format(value)
    return "(*{})".format(value)


@dataclass
class MakeStruct(Expr):
    """`Name { a: .., b: .. }`, whose type is the struct, not a number."""

    struct: str
    fields: List[Tuple[str, Expr]]
    ty: str = "struct"

    def __post_init__(self) -> None:
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return [e for _, e in self.fields]


@dataclass
class Field(Expr):
    """`value.name`, back to a number."""

    value: Expr
    name: str
    ty: str = U32

    def __post_init__(self) -> None:
        for field_name, expr in getattr(self.value, "fields", ()):
            if field_name == self.name:
                self.lo, self.hi = expr.lo, expr.hi
                return
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return [self.value]


@dataclass
class MakeEnum(Expr):
    enum: str
    variant: Variant
    args: List[Expr]
    ty: str = "enum"

    def __post_init__(self) -> None:
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return list(self.args)


@dataclass
class Arm:
    variant: Variant
    binds: List[str]
    body: Expr
    # Which variant of the generated enum this arm matches, by position.
    index: Optional[int] = None


@dataclass
class Match(Expr):
    """`match e { .. }`, with one arm per variant and a number in each."""

    scrutinee: Expr
    arms: List[Arm]
    enum_name: str = ""
    ty: str = U32

    def __post_init__(self) -> None:
        lows = [a.body.lo for a in self.arms] or [0]
        highs = [a.body.hi for a in self.arms] or [MASK32]
        self.lo, self.hi = min(lows), max(highs)

    def children(self) -> Sequence[Expr]:
        return [self.scrutinee] + [a.body for a in self.arms]


@dataclass
class Nest:
    """A field position that is taken apart further instead of being named.

    `let Outer { f0: Inner { g0: p, g1: q }, f1: r } = v;` -- the `f0` position
    holds one of these. Confirmed against the compiler before being generated:
    the nested struct pattern, a nested tuple pattern and `_` in a field
    position all build and compute the right answer (`nested 216`, `wild 84`,
    `tup 30` for a = 7, b = 11).
    """

    of: Ty
    binds: List[object]


@dataclass
class Unpack:
    """`let Rec { f0: a, f1: b } = value;` -- a pattern over a whole value.

    The guide's way to consume a linear value, and a shape the Move corpus
    keeps regression tests for (`assign_unpack_references`,
    `unused_in_pattern`). Not every binding has to be read, which is the part
    that trips a definite-assignment checker.

    Each position in `binds` is a name, `None` for `_`, or a `Nest` that
    destructures that field in the same statement. The flat all-names form was
    the only one generated until the three forms above were confirmed.
    """

    binds: List[object]
    of: Ty
    value: Expr

    def spell(self, dialect: str, rendered: str) -> str:
        return "let {} = {};".format(pattern_text(self.of, self.binds),
                                     rendered)

    @property
    def names(self) -> List[str]:
        """Every name the pattern binds, in order. A `_` contributes none."""
        return _leaf_names(self.binds)

    @property
    def parts(self) -> List[Ty]:
        return ([t for _, t in self.of.fields] if self.of.kind == "struct"
                else list(self.of.items))


def _leaf_names(binds: Sequence[object]) -> List[str]:
    out: List[str] = []
    for bind in binds:
        if isinstance(bind, Nest):
            out.extend(_leaf_names(bind.binds))
        elif bind is not None:
            out.append(bind)
    return out


def pattern_text(of: Ty, binds: Sequence[object]) -> str:
    """`Rec { f0: a, f1: Inner { g0: b, g1: _ } }`, or `(a, (b, _))`."""
    if of.kind == "tuple":
        return "({})".format(", ".join(
            _bind_text(bind) for bind in binds))
    return "{} {{ {} }}".format(of.name, ", ".join(
        "{}: {}".format(field, _bind_text(bind))
        for (field, _), bind in zip(of.fields, binds)))


def _bind_text(bind: object) -> str:
    if bind is None:
        return "_"
    if isinstance(bind, Nest):
        return pattern_text(bind.of, bind.binds)
    return str(bind)


def bind_pattern(of: Ty, binds: Sequence[object], value, env) -> None:
    """Bind a pattern's names from a value, the way the compiler would.

    Recursive, because a `Nest` destructures a field of the value it was
    reached through. A `_` binds nothing -- the field is still consumed.
    """
    keys = ([f for f, _ in of.fields] if of.kind == "struct"
            else range(len(binds)))
    for bind, key in zip(binds, keys):
        if bind is None:
            continue
        if isinstance(bind, Nest):
            bind_pattern(bind.of, bind.binds, value[key], env)
        else:
            env[bind] = value[key]


@dataclass
class Choose(Expr):
    """`if c { .. } else { .. }` where the branches are data, not numbers.

    Without this the variant would be a constant and the optimiser would fold
    the whole `match` away, which tests nothing about how a discriminant is
    stored or read.
    """

    cond: Expr
    left: Expr
    right: Expr
    ty: str = "enum"

    def __post_init__(self) -> None:
        self.ty = self.left.ty
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return [self.cond, self.left, self.right]


def step_expr(step) -> Expr:
    """The expression inside a shape step, whichever kind of step it is."""
    return step.value if isinstance(step, Unpack) else step[1]


def render_pattern(enum: str, variant: Variant, binds: Sequence[str]) -> str:
    if not variant.fields:
        return "{}::{}".format(enum, variant.name)
    if variant.record:
        inner = ", ".join("{}: {}".format(f, b)
                          for f, b in zip(variant.fields, binds))
        return "{}::{} {{ {} }}".format(enum, variant.name, inner)
    return "{}::{}({})".format(enum, variant.name, ", ".join(binds))
