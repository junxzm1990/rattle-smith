"""Statements: mutable locals, branches that assign, loops, shadowing.

Every other schema here is a chain of `let`s in SSA style -- each name bound
once, no reassignment, no shadowing, and every branch an *expression*. That
turned out to be the biggest blind spot in the generator, and the evidence is
not a hunch: the Move compiler v2's regression corpus has roughly 130 tests
across `variable-coalescing`, `unused-assignment`, `uninit-use-checker` and
`flush-writes`, and their names describe exactly what rattle-smith could not
write -- `if_assigns_else_doesnt`, `assign_both_branch`,
`branch_assigns_then_moves_then_assigns`, `param_reassigned`,
`unused_call_assign_shadow`, `assignment_in_loops`, `struct_assign_swap`.

Those are the shapes that break a register allocator, a copy propagator and a
definite-assignment checker, so this module can write them.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .ir import Expr, eval_expr


@dataclass
class Let:
    name: str
    expr: Expr
    mutable: bool = False
    # A second `let` of a name already in scope: legal, and a classic source of
    # confusion for anything tracking definitions.
    shadows: bool = False


@dataclass
class Assign:
    name: str
    expr: Expr


@dataclass
class GlobalSet:
    """`G0.store(e, Ordering::Relaxed);` -- an effect, not a value."""

    name: str
    expr: Expr


@dataclass
class If:
    cond: Expr
    then: List[object]
    otherwise: List[object] = field(default_factory=list)


@dataclass
class While:
    index: str
    limit: int
    body: List[object]


@dataclass
class Break:
    pass


@dataclass
class Continue:
    pass


@dataclass
class Return:
    expr: Expr


Stmt = object


class _Break(Exception):
    pass


class _Continue(Exception):
    pass


class _Return(Exception):
    def __init__(self, value: int) -> None:
        self.value = value


def run(stmts: Sequence[Stmt], env: Dict[str, int], fns=None,
        glob: Optional[Dict[str, int]] = None,
        cover: Optional[set] = None, path: Tuple = ()) -> None:
    """The oracle for statements. Mirrors what both dialects do, exactly.

    A block is a scope: a `let` inside one binds only until the block ends,
    while an `assign` changes a binding that outlives it.

    The outer binding is saved at the moment it is shadowed, not at the start
    of the block. That distinction is the whole thing: a loop earlier in the
    block may legitimately assign the outer variable, and saving at block entry
    threw that assignment away on the way out. Rust and Rattle both reveal the
    outer binding holding whatever it held when the shadow took over.
    """
    saves: List[Tuple[str, bool, int]] = []
    try:
        _run(stmts, env, fns, saves, glob, cover, path)
    finally:
        for name, existed, value in reversed(saves):
            if existed:
                env[name] = value
            else:
                env.pop(name, None)


def _run(stmts: Sequence[Stmt], env: Dict[str, int], fns=None,
         saves: Optional[List[Tuple[str, bool, int]]] = None,
         glob: Optional[Dict[str, int]] = None,
         cover: Optional[set] = None, path: Tuple = ()) -> None:
    """`cover`, when given, collects the path of every branch actually taken.

    That is what makes equivalence-modulo-inputs testing possible here without
    instrumenting anything: the oracle already walks the same statements the
    binary will, so the branches it does *not* enter for a program's fixed
    inputs are exactly the places where inserted code must make no difference.
    """
    for index, stmt in enumerate(stmts):
        here = path + (index,)
        if isinstance(stmt, Let) and saves is not None:
            saves.append((stmt.name, stmt.name in env, env.get(stmt.name, 0)))
        if isinstance(stmt, GlobalSet):
            # Write through to the shared state as well as the local view. A
            # call made later in this body receives `glob`, so leaving the two
            # to diverge let the callee read a value that had already been
            # overwritten -- visible only when an expression contains a call
            # *and* the crate has statics, which is why it hid for a while.
            value = eval_expr(stmt.expr, env, fns, glob)
            env[stmt.name] = value
            if glob is not None:
                glob[stmt.name] = value
        elif isinstance(stmt, (Let, Assign)):
            env[stmt.name] = eval_expr(stmt.expr, env, fns, glob)
        elif isinstance(stmt, If):
            took = bool(eval_expr(stmt.cond, env, fns, glob))
            side = "then" if took else "otherwise"
            if cover is not None:
                cover.add(here + (side,))
            branch = stmt.then if took else stmt.otherwise
            run(branch, env, fns, glob, cover, here + (side,))
        elif isinstance(stmt, While):
            env[stmt.index] = 0
            while env[stmt.index] < stmt.limit:
                try:
                    # The path has to reach into the loop too. Without it a
                    # branch inside a `while` is never recorded as covered,
                    # EMI reads it as dead, inserts code into a branch that
                    # does run, and files a difference it caused itself.
                    run(stmt.body, env, fns, glob, cover, here + ("body",))
                except _Continue:
                    # `continue` jumps to the condition and skips the tail, so
                    # the counter is *not* stepped here. The generated body
                    # steps it itself before jumping, which is what keeps the
                    # loop finite.
                    continue
                except _Break:
                    break
                env[stmt.index] = env[stmt.index] + 1
        elif isinstance(stmt, Break):
            raise _Break()
        elif isinstance(stmt, Continue):
            raise _Continue()
        elif isinstance(stmt, Return):
            raise _Return(eval_expr(stmt.expr, env, fns, glob))
        else:
            raise TypeError(stmt)


def emit(stmts: Sequence[Stmt], render, dialect: str, indent: int = 1) -> List[str]:
    """The same statements as source. Identical in both dialects."""
    pad = "    " * indent
    out: List[str] = []
    for stmt in stmts:
        if isinstance(stmt, GlobalSet):
            out.append("{}{}.store({}, Ordering::Relaxed);".format(
                pad, stmt.name, render(stmt.expr, dialect)))
        elif isinstance(stmt, Let):
            out.append("{}let {}{}: u32 = {};".format(
                pad, "mut " if stmt.mutable else "", stmt.name,
                render(stmt.expr, dialect)))
        elif isinstance(stmt, Assign):
            out.append("{}{} = {};".format(pad, stmt.name,
                                           render(stmt.expr, dialect)))
        elif isinstance(stmt, If):
            out.append("{}if {} {{".format(pad, render(stmt.cond, dialect)))
            out.extend(emit(stmt.then, render, dialect, indent + 1))
            if stmt.otherwise:
                out.append("{}}} else {{".format(pad))
                out.extend(emit(stmt.otherwise, render, dialect, indent + 1))
            out.append("{}}}".format(pad))
        elif isinstance(stmt, While):
            out.append("{}let mut {}: u32 = 0;".format(pad, stmt.index))
            out.append("{}while {} < {} {{".format(pad, stmt.index, stmt.limit))
            out.extend(emit(stmt.body, render, dialect, indent + 1))
            out.append("{}    {} = {} + 1;".format(pad, stmt.index, stmt.index))
            out.append("{}}}".format(pad))
        elif isinstance(stmt, Break):
            out.append("{}break;".format(pad))
        elif isinstance(stmt, Continue):
            # `continue` would skip the increment and hang, so the counter is
            # stepped before jumping. Both dialects, same meaning.
            out.append("{}continue;".format(pad))
        elif isinstance(stmt, Return):
            out.append("{}return {};".format(pad, render(stmt.expr, dialect)))
    return out
