"""Traits, impls and dynamic dispatch: the one optimiser pass nothing reached.

A construct census against Rattle's own corpus put `trait` at 787 occurrences
there and 0 here, `impl .. for` at 1171 and 0, `dyn` at 363 and 0. That matters
more than the raw numbers suggest, because
`compiler/backend/passes/optimize/src/passes/devirtualize.rt` says of itself:

    Makes a call direct where inlining has shown its `dyn`'s table or its
    function pointer.

With no `dyn` and no function pointer anywhere in the corpus, that pass had
never run on a generated program. Dispatching through the wrong table entry is
also a classic way for a backend to be wrong while still producing a value, so
it is the right kind of surface for this project.

A probe confirmed the shape before any of it was generated: `Box<dyn Shape>`
chosen by a runtime condition, dispatched through, gives 49 and 15 for the two
impls. The one requirement the probe found is that the trait needs a `Drop`
bound -- `trait Shape: Drop` -- because a trait object whose method takes
`&self` is otherwise a linear value that the call does not consume, and the
compiler says so: "a value that can't be dropped is lost here".
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Sequence, Tuple

from .ir import Expr, Param


@dataclass
class Impl:
    """One implementing struct: its fields, and the body of its method.

    The fields stand in for the method's inputs, so the body is an ordinary
    `u32` expression over them and the existing builder, evaluator and emitter
    all apply unchanged.
    """

    struct: str
    fields: List[str]
    lets: List[Tuple[str, Expr]] = field(default_factory=list)
    result: Expr = None          # type: ignore[assignment]
    # The trait's associated constant, at this impl. `resolve.rt` exists for
    # exactly this -- "Gives the reader of a trait's constant the body that it
    # has at a known impl" -- and with no associated constant anywhere in the
    # corpus that pass had never run either. A probe confirmed `const K: u32`
    # in the trait, a value per impl, and `Self::K` in the method body.
    konst: int = 0

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


@dataclass
class Dispatch:
    """`fn f(a: u32, ..) -> u32` that boxes one of several impls and calls it.

    Which impl is chosen depends on a parameter, so the choice cannot be folded
    away: a constant would let the optimiser pick the body at compile time and
    the vtable would never be built, which is the whole point of the schema.
    """

    name: str
    params: List[Param]
    trait: str
    method: str
    constant: str
    impls: List[Impl]
    kind: str = "traits"
    ret: str = "u32"

    def size(self) -> int:
        return sum(i.size() for i in self.impls)


def declarations(fn: Dispatch, dialect: str, render) -> List[str]:
    """The trait, the structs and the impls, as lines of source.

    The two dialects diverge here, which they have not had to before.

    * `Drop` is a bound in Rattle and not a trait in Rust.
    * **Rust will not build a `dyn` for a trait with an associated constant**
      -- "the trait is not dyn compatible", E0038 -- while Rattle accepts it,
      as a probe confirmed by compiling and running exactly that. So the twin
      cannot mirror the structure.

    The twin is a *value* oracle, not a structural copy: it puts the constant
    and the method on inherent impls and dispatches statically, computing the
    same number by a route Rust allows. What the `dyn` itself compiles to is
    what the Rattle build is for, and the levels are compared against each
    other there.
    """
    if dialect != "rattle":
        return _twin_declarations(fn, render)
    out = ["trait {}: Drop {{".format(fn.trait),
           "    const {}: u32;".format(fn.constant),
           "    fn {}(&self) -> u32;".format(fn.method),
           "}", ""]
    for impl in fn.impls:
        out.append("#[derive(Drop)]")
        out.append("struct {} {{ {} }}".format(
            impl.struct, ", ".join("{}: u32".format(f) for f in impl.fields)))
        out.append("")
    for impl in fn.impls:
        out.append("impl {} for {} {{".format(fn.trait, impl.struct))
        out.append("    const {}: u32 = {}u32;".format(fn.constant, impl.konst))
        out.append("    fn {}(&self) -> u32 {{".format(fn.method))
        for name, expr in impl.lets:
            out.append("        let {}: u32 = {};".format(
                name, render(expr, dialect)))
        out.append("        {}".format(render(impl.result, dialect)))
        out.append("    }")
        out.append("}")
        out.append("")
    return out


def _twin_declarations(fn: Dispatch, render) -> List[str]:
    """The same values, as inherent impls that Rust will accept."""
    out: List[str] = []
    for impl in fn.impls:
        out.append("#[allow(dead_code)]")
        out.append("struct {} {{ {} }}".format(
            impl.struct, ", ".join("{}: u32".format(f) for f in impl.fields)))
        out.append("")
    for impl in fn.impls:
        out.append("impl {} {{".format(impl.struct))
        out.append("    const {}: u32 = {}u32;".format(fn.constant, impl.konst))
        out.append("    fn {}(&self) -> u32 {{".format(fn.method))
        for name, expr in impl.lets:
            out.append("        let {}: u32 = {};".format(name, render(expr, "rust")))
        out.append("        {}".format(render(impl.result, "rust")))
        out.append("    }")
        out.append("}")
        out.append("")
    return out


def body(fn: Dispatch, dialect: str, render) -> List[str]:
    """The dispatching function's own body."""
    if dialect != "rattle":
        return _twin_body(fn)
    first = fn.params[0].name
    lines = ["    let it: Box<dyn {}> = ".format(fn.trait)]
    # A chain of conditions on the first parameter, one per impl bar the last.
    for index, impl in enumerate(fn.impls[:-1]):
        lines.append("        {}if {} % {}u32 == {}u32 {{".format(
            "" if index == 0 else "else ", first, len(fn.impls), index))
        lines.append("            Box::new({} {{ {} }})".format(
            impl.struct, _fields_from(impl, fn.params)))
        lines.append("        }")
    last = fn.impls[-1]
    lines.append("        else {")
    lines.append("            Box::new({} {{ {} }})".format(
        last.struct, _fields_from(last, fn.params)))
    lines.append("        };")
    lines.append("    it.{}()".format(fn.method))
    return lines


def _twin_body(fn: Dispatch) -> List[str]:
    """Static dispatch: the same arithmetic, no vtable."""
    lines: List[str] = []
    for index, impl in enumerate(fn.impls[:-1]):
        lines.append("    {}if {} % {}u32 == {}u32 {{".format(
            "" if index == 0 else "} else ", fn.params[0].name,
            len(fn.impls), index))
        lines.append("        {} {{ {} }}.{}()".format(
            impl.struct, _fields_from(impl, fn.params), fn.method))
    last = fn.impls[-1]
    lines.append("    } else {")
    lines.append("        {} {{ {} }}.{}()".format(
        last.struct, _fields_from(last, fn.params), fn.method))
    lines.append("    }")
    return lines


def _fields_from(impl: Impl, params: Sequence[Param]) -> str:
    """Each field takes a parameter, cycling if there are more fields."""
    return ", ".join(
        "{}: {}".format(name, params[index % len(params)].name)
        for index, name in enumerate(impl.fields))


def which(fn: Dispatch, args: Sequence[int]) -> int:
    """The impl the dispatch picks, which the oracle has to agree with."""
    return args[0] % len(fn.impls)


def evaluate(fn: Dispatch, args: Sequence[int], fns, glob,
             eval_expr) -> int:
    impl = fn.impls[which(fn, args)]
    # The bodies read `self.g0`, because that is how a method reaches its
    # struct's field, so the environment is keyed the same way.
    env: Dict[str, int] = {
        "self." + name: args[index % len(args)]
        for index, name in enumerate(impl.fields)}
    # `Self::K` reads the constant of *this* impl, which is the whole point of
    # the pass it exercises.
    env["Self::" + fn.constant] = impl.konst
    for name, expr in impl.lets:
        env[name] = eval_expr(expr, env, fns, glob)
    return eval_expr(impl.result, env, fns, glob)
