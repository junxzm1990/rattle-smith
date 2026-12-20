"""Shrinking a failing program while keeping the failure.

Reducing a C program is risky because the reducer can introduce undefined
behavior and turn a real bug into a false one. Here the oracle is regenerated
from the reduced program, and the interval analysis is re-run after every
change, so a smaller program comes with a correct expectation by construction.
"""

from __future__ import annotations

import copy
from typing import Callable, List, Optional

from .ir import (Call, Const, Count, Expr, Filter, Flow, Fold, FnCall, Mutate,
                 Program, Pure, Recurse, Relate, Shape, Var)
from . import flow as flow_mod
from .mutate import _refresh

Probe = Callable[[Program], bool]


def _blocks(fn) -> List[List[object]]:
    """Every statement list inside a flow body, the body itself included."""
    found: List[List[object]] = []

    def walk(stmts) -> None:
        found.append(stmts)
        for stmt in stmts:
            if isinstance(stmt, flow_mod.If):
                walk(stmt.then)
                walk(stmt.otherwise)
            elif isinstance(stmt, flow_mod.While):
                walk(stmt.body)

    walk(fn.body)
    return found


def _flow_candidates(prog: Program) -> List[Program]:
    """Smaller flow bodies: drop a statement, flatten a branch, unwrap a loop.

    Without these the reducer could only drop whole functions from a `flow`
    program, which left a 200-node body to read by eye.
    """
    out: List[Program] = []
    for index, fn in enumerate(prog.functions):
        if not isinstance(fn, Flow):
            continue
        shape = [len(block) for block in _blocks(fn)]
        for block_at, size in enumerate(shape):
            for position in range(size):
                clone = copy.deepcopy(prog)
                blocks = _blocks(clone.functions[index])
                block = blocks[block_at]
                if block is clone.functions[index].body and len(block) <= 1:
                    continue
                block.pop(position)
                out.append(clone)

        # Replace a branch by one of its sides, and a loop by its body.
        for block_at, size in enumerate(shape):
            for position in range(size):
                for pick in ("then", "otherwise", "body"):
                    clone = copy.deepcopy(prog)
                    block = _blocks(clone.functions[index])[block_at]
                    inner = getattr(block[position], pick, None)
                    if not inner:
                        continue
                    block[position:position + 1] = inner
                    out.append(clone)
    return out


def _candidates(prog: Program) -> List[Program]:
    """Smaller programs to try, roughly in order of how much they remove."""
    out: List[Program] = []

    # Drop a whole function, and any call to it.
    if len(prog.functions) > 1:
        for index in range(len(prog.functions)):
            clone = copy.deepcopy(prog)
            gone = clone.functions.pop(index).name
            clone.calls = [c for c in clone.calls if c.fn != gone]
            if clone.calls and not _refers(clone, gone):
                out.append(clone)

    # Drop a call site.
    if len(prog.calls) > 1:
        for index in range(len(prog.calls)):
            clone = copy.deepcopy(prog)
            clone.calls.pop(index)
            out.append(clone)

    # Shorten the inputs.
    for index, site in enumerate(prog.calls):
        for position, arg in enumerate(site.args):
            if isinstance(arg, list) and arg:
                clone = copy.deepcopy(prog)
                clone.calls[index].args[position] = arg[: len(arg) // 2]
                out.append(clone)

    # Drop a let, if nothing reads it.
    for index, fn in enumerate(prog.functions):
        if isinstance(fn, (Pure, Relate, Shape)):
            from .shapes import Unpack as _Unpack
            for position, step in enumerate(fn.lets):
                if isinstance(step, _Unpack):
                    continue       # its bindings are read further down
                name = step[0]
                clone = copy.deepcopy(prog)
                target = clone.functions[index]
                target.lets.pop(position)
                if not _reads(target, name):
                    out.append(clone)

    # Replace a subexpression by a constant, or by one of its arguments.
    for index in range(len(prog.functions)):
        for path in _paths(prog.functions[index]):
            for maker in (_to_const, _to_child):
                clone = copy.deepcopy(prog)
                if maker(clone.functions[index], path):
                    try:
                        _refresh(clone)
                    except ValueError:
                        continue
                    out.append(clone)

    out.extend(_flow_candidates(prog))

    # Shrink the literals.
    for index in range(len(prog.functions)):
        for path in _paths(prog.functions[index]):
            clone = copy.deepcopy(prog)
            if _shrink_const(clone.functions[index], path):
                try:
                    _refresh(clone)
                except ValueError:
                    continue
                out.append(clone)
    return out


def _roots(fn) -> List[List[object]]:
    if getattr(fn, "kind", "") in ("narrow", "wide", "simd"):
        # Their bodies are `lets` and a `result`, like a `Pure`, even though
        # the expressions inside are a different language. That is enough for
        # `_to_child` -- replacing a node by one of its own arguments, which is
        # type-correct whatever the language -- so the bodies can be reduced
        # after all. Only `_to_const` and `_shrink_const` have to stand aside,
        # since an integer `Const` is not one of these expressions.
        return [[("let", i)] for i in range(len(fn.lets))] + [[("result",)]]
    if getattr(fn, "kind", "") == "floats":
        # Floats stay out: a `FloatExpr` leaf carries a `value` that the
        # oracle reads as a float, and the reduction machinery has no way to
        # keep that consistent.
        return []
    if isinstance(fn, Flow):
        # Expression positions inside statements, addressed by block and slot.
        roots: List[List[object]] = []
        for block_at, block in enumerate(_blocks(fn)):
            for position, stmt in enumerate(block):
                if isinstance(stmt, (flow_mod.Let, flow_mod.Assign,
                                     flow_mod.Return)):
                    roots.append([("stmt", block_at, position, "expr")])
                elif isinstance(stmt, flow_mod.If):
                    roots.append([("stmt", block_at, position, "cond")])
        return roots
    if isinstance(fn, (Pure, Relate, Shape)):
        from .shapes import Unpack as _Unpack
        return ([[("let", i)] for i, step in enumerate(fn.lets)
                 if not isinstance(step, _Unpack)] + [[("result",)]])
    if isinstance(fn, (Fold, Mutate, Count, Recurse)):
        return [[("step",)]]
    if isinstance(fn, Filter):
        return [[("keep",)], [("emit",)]]
    return []


def _root_expr(fn, head) -> Optional[Expr]:
    tag = head[0]
    if tag == "stmt":
        _, block_at, position, which = head
        blocks = _blocks(fn)
        if block_at >= len(blocks) or position >= len(blocks[block_at]):
            return None
        return getattr(blocks[block_at][position], which, None)
    if tag == "let":
        from .shapes import step_expr
        return step_expr(fn.lets[head[1]])
    return getattr(fn, {"result": "result", "step": "step", "keep": "keep",
                        "emit": "emit"}[tag], None)


def _paths(fn) -> List[List[object]]:
    """Every (root, index-chain) position inside a function's expressions."""
    found: List[List[object]] = []

    def walk(expr: Expr, path: List[object]) -> None:
        found.append(path)
        for position, child in enumerate(expr.children()):
            walk(child, path + [position])

    for root in _roots(fn):
        expr = _root_expr(fn, root[0])
        if expr is not None:
            walk(expr, list(root))
    return found


def _child_container(node):
    """Where a node keeps its children, by node type.

    Reading goes through `children()`, which every node has; writing does not,
    and assuming `.args` crashed the reducer on any program containing a
    struct, an enum or a float -- exactly when it was needed most.
    """
    from .floats import FloatExpr
    from .narrow import NarrowExpr
    from .shapes import Build, Choose, Match, Project
    from .simd import SimdExpr
    from .wide import WideExpr
    if isinstance(node, Call):
        return node.args
    if isinstance(node, FnCall):
        return node.args
    if isinstance(node, Build):
        return node.parts
    if isinstance(node, (FloatExpr, NarrowExpr, WideExpr, SimdExpr)):
        return node.args
    return None            # Project, Choose and Match hold named children


def _resolve(fn, path):
    expr = _root_expr(fn, path[0])
    parent = None
    position = None
    for step in path[1:]:
        parent, position = expr, step
        expr = expr.children()[step]
    return expr, parent, position


def _replace(fn, path, value: Expr) -> bool:
    expr, parent, position = _resolve(fn, path)
    if parent is None:
        tag = path[0][0]
        if tag == "stmt":
            _, block_at, slot, which = path[0]
            setattr(_blocks(fn)[block_at][slot], which, value)
            return True
        if tag == "let":
            from .shapes import Unpack as _Unpack
            existing = fn.lets[path[0][1]]
            if isinstance(existing, _Unpack):
                return False       # a pattern, not an ordinary binding
            fn.lets[path[0][1]] = (existing[0], value)
        else:
            setattr(fn, tag, value)
        return True
    container = _child_container(parent)
    if container is None or position >= len(container):
        return False       # a named child; this reduction simply does not apply
    container[position] = value
    return True


def _to_const(fn, path) -> bool:
    expr, _, _ = _resolve(fn, path)
    if isinstance(expr, Const):
        return False
    if not hasattr(expr, "ty"):
        # A `NarrowExpr`, `WideExpr` or `SimdExpr`: its own language, with no
        # `ty` to read and no integer `Const` that could stand in its place.
        return False
    if expr.ty == "bool":
        return _replace(fn, path, Const(1, "bool"))
    if expr.ty not in ("u32", "u64", "i32"):
        return False  # a struct or an enum has no literal to stand in for it
    return _replace(fn, path, Const(expr.lo, expr.ty))


def _to_child(fn, path) -> bool:
    expr, _, _ = _resolve(fn, path)
    from .narrow import NarrowExpr as _NE
    from .simd import SimdExpr as _SE
    from .wide import WideExpr as _WE
    if isinstance(expr, (_NE, _SE, _WE)):
        # Replacing a node by one of its own arguments is type-correct in any
        # of these languages, which is what lets their bodies be reduced at all
        # -- `_to_const` cannot help there.
        return bool(expr.args) and _replace(fn, path, expr.args[0])
    if not isinstance(expr, (Call, FnCall)):
        return False
    same = [c for c in expr.children() if c.ty == expr.ty]
    return _replace(fn, path, same[0]) if same else False


def _shrink_const(fn, path) -> bool:
    expr, _, _ = _resolve(fn, path)
    if not isinstance(expr, Const) or expr.value in (0, 1):
        return False
    smaller = 1 if expr.value > 1 else 0
    return _replace(fn, path, Const(smaller, expr.ty))


def _reads(fn, name: str) -> bool:
    def walk(expr: Expr) -> bool:
        if isinstance(expr, Var):
            return expr.name == name
        return any(walk(child) for child in expr.children())

    for path in _paths(fn):
        if len(path) == 1:
            expr = _root_expr(fn, path[0])
            if expr is not None and walk(expr):
                return True
    return False


def _refers(prog: Program, name: str) -> bool:
    def walk(expr: Expr) -> bool:
        if isinstance(expr, FnCall):
            return expr.fn == name or any(walk(c) for c in expr.children())
        return any(walk(child) for child in expr.children())

    for fn in prog.functions:
        for root in _roots(fn):
            expr = _root_expr(fn, root[0])
            if expr is not None and walk(expr):
                return True
    return False


def _smaller(candidate: Program, best: Program) -> bool:
    """Whether `candidate` is actually less program than `best`.

    `Program.size()` sums its *functions*, so dropping a call site changes
    neither it nor the function count -- and the guard here used to compare
    only those two. On a program with one function and no droppable bindings,
    every candidate `_candidates` offered was a dropped call site, every one
    looked no smaller, and `shrink` returned having made **zero probes**. It
    reported "43 -> 43 nodes" and printed the input back as the reduction.

    Call sites count. They are what the checksum is folded from, so a program
    with fewer of them is a smaller thing to read.
    """
    here = (candidate.size(), len(candidate.functions), len(candidate.calls),
            sum(len(c.args) for c in candidate.calls))
    there = (best.size(), len(best.functions), len(best.calls),
             sum(len(c.args) for c in best.calls))
    return here <= there and here != there


def shrink(prog: Program, probe: Probe, rounds: int = 6, log=None) -> Program:
    """Greedy fixpoint: keep the first smaller program that still fails."""
    best = prog
    for round_index in range(rounds):
        improved = False
        for candidate in _candidates(best):
            if not _smaller(candidate, best):
                continue
            if probe(candidate):
                if log:
                    log("round {}: {} -> {} nodes".format(round_index, best.size(),
                                                          candidate.size()))
                best, improved = candidate, True
                break
        if not improved:
            break
    return best
