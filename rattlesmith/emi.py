"""Equivalence modulo inputs: change code that the inputs never reach.

The technique is Le, Afshari and Su's (PLDI 2014), and it is the most
productive idea in compiler testing after random generation itself. Take a
program and the inputs it is run on, find the code those inputs never execute,
change it arbitrarily, and the output must not move. It needs no oracle for
the *value*: the original program's own output is the reference, so a
difference is a compiler fault by construction.

Normally the expensive part is knowing what ran, which needs a profiler. Here
it is free -- this project already has an interpreter that walks the same
statements the binary will, so `flow.run` collects the path of every branch it
enters, and everything else is dead for those inputs.

What is inserted is deliberately *not* harmless. It assigns to a variable the
function goes on to read, with an expression lifted from elsewhere in the same
program. If the compiler hoists it, speculates it, or merges the branch
wrongly, the checksum moves. Inserting something inert would test far less.

The guard that makes this safe is cheap and absolute: the oracle is re-run on
the mutant, and a mutant whose *oracle* checksum differs from the original's is
discarded rather than reported. That means the analysis is wrong -- the branch
was not dead after all -- and this project has already learned what a tool that
reports its own mistakes as findings costs.
"""

from __future__ import annotations

import copy
import random
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .ir import Program, checksum


def _flow_fns(prog: Program) -> List[object]:
    return [fn for fn in prog.functions if getattr(fn, "kind", "") == "flow"]


def coverage(prog: Program) -> Dict[str, Set[Tuple]]:
    """For each flow function, the branch sides its call sites actually take."""
    from . import flow as flow_mod
    fns = {fn.name: fn for fn in prog.functions}
    taken: Dict[str, Set[Tuple]] = {fn.name: set() for fn in _flow_fns(prog)}
    # The shared state has to be carried exactly as `checksum` carries it: a
    # later call sees what an earlier one left behind, and which branch it then
    # takes depends on that.
    glob = {name: 0 for name in prog.globals}
    for site in prog.calls:
        fn = fns[site.fn]
        if getattr(fn, "kind", "") != "flow":
            from .ir import eval_fn
            eval_fn(fn, site.args, fns, glob)
            continue
        env = {p.name: a for p, a in zip(fn.params, site.args)}
        try:
            flow_mod.run(fn.body, env, fns, glob, taken[fn.name], ())
        except flow_mod._Return:
            pass
    return taken


def _sides(stmts: Sequence[object], path: Tuple = ()) -> List[Tuple]:
    """Every branch side in a body, as a path."""
    from . import flow as flow_mod
    out: List[Tuple] = []
    for index, stmt in enumerate(stmts):
        here = path + (index,)
        if isinstance(stmt, flow_mod.If):
            out.append(here + ("then",))
            out.append(here + ("otherwise",))
            out.extend(_sides(stmt.then, here + ("then",)))
            out.extend(_sides(stmt.otherwise, here + ("otherwise",)))
        elif isinstance(stmt, flow_mod.While):
            out.extend(_sides(stmt.body, here + ("body",)))
    return out


def dead_sides(prog: Program) -> List[Tuple[str, Tuple]]:
    """`(function, path)` for every branch side the inputs never enter."""
    taken = coverage(prog)
    out: List[Tuple[str, Tuple]] = []
    for fn in _flow_fns(prog):
        for side in _sides(fn.body):
            if side not in taken[fn.name]:
                out.append((fn.name, side))
    return out


def _resolve(fn, path: Tuple) -> Optional[List[object]]:
    """The statement list a path names, or None if the path does not fit."""
    from . import flow as flow_mod
    block = fn.body
    for step in path:
        if isinstance(step, int):
            if step >= len(block):
                return None
            stmt = block[step]
        elif step == "then":
            block = stmt.then          # noqa: F821  (set on the previous step)
            continue
        elif step == "otherwise":
            block = stmt.otherwise     # noqa: F821
            continue
        elif step == "body":
            block = stmt.body          # noqa: F821
            continue
    return block


def _in_scope(fn, path: Tuple) -> List[str]:
    """Names visible *at* a path: parameters, plus `let`s that precede it.

    Collecting every assignable name in the function was wrong, and rustc said
    so by rejecting a third of the mutants: a `let` in a sibling branch, or one
    further down the same block, is not in scope at the insertion point. A
    mutant that does not compile is not a weaker test, it is no test, and in a
    campaign it would arrive as a `BUILD_FAIL` that looks like a compiler
    refusing valid code.
    """
    from . import flow as flow_mod
    names = [p.name for p in fn.params]
    block = fn.body
    stmt = None
    for step in path:
        if isinstance(step, int):
            for earlier in block[:step]:
                # `GlobalSet` deliberately excluded: its name is an
                # `Atomic<u32>` static, which is written with `.store(..)` and
                # not with `=`. Treating it as a local gave
                # "expected `Atomic<u32>`, found `u32`" -- the fifth distinct
                # way this insertion has been invalid, and the second found
                # only by Rattle.
                if isinstance(earlier, flow_mod.Let):
                    names.append(earlier.name)
            if step >= len(block):
                return names
            stmt = block[step]
        elif step == "then":
            block = stmt.then
        elif step == "otherwise":
            block = stmt.otherwise
        elif step == "body":
            names.append(stmt.index)       # the loop counter is in scope
            block = stmt.body
    return names


def _expressions(stmts: Sequence[object], into: List[object]) -> None:
    from . import flow as flow_mod
    for stmt in stmts:
        if isinstance(stmt, (flow_mod.Let, flow_mod.Assign, flow_mod.GlobalSet)):
            into.append(stmt.expr)
        elif isinstance(stmt, flow_mod.If):
            into.append(stmt.cond)
            _expressions(stmt.then, into)
            _expressions(stmt.otherwise, into)
        elif isinstance(stmt, flow_mod.While):
            _expressions(stmt.body, into)


def _make_mutable(stmts: Sequence[object], name: str) -> None:
    """Mark a `let` of this name `mut`, since the insertion assigns to it.

    `Let.mutable` is decided when the program is generated, not when it is
    emitted, so assigning to a binding that was never reassigned gives
    "a variable that isn't `mut` is assigned twice". Mutability is a
    compile-time property: adding it cannot change what executed code does, and
    the emitter already notes that a needless `mut` is only a warning while a
    missing one is an error. Parameters need nothing here -- the emitter
    recomputes their `mut` from the statements, which now include the
    assignment.
    """
    from . import flow as flow_mod
    for stmt in stmts:
        if isinstance(stmt, flow_mod.Let) and stmt.name == name:
            stmt.mutable = True
        elif isinstance(stmt, flow_mod.If):
            _make_mutable(stmt.then, name)
            _make_mutable(stmt.otherwise, name)
        elif isinstance(stmt, flow_mod.While):
            _make_mutable(stmt.body, name)


def _reads(expr, into: Set[str]) -> None:
    """Every variable an expression names."""
    if getattr(expr, "name", None) and not getattr(expr, "args", None):
        into.add(expr.name)
    for child in getattr(expr, "args", ()) or ():
        _reads(child, into)


def mirror(prog: Program, rng: random.Random) -> Optional[Program]:
    """Replace a live statement `S` with `if c { S } else { S }`.

    The later EMI work (Athena, Hermes) makes the point that restricting
    mutation to dead regions leaves most of a program untouched. This is the
    cheapest transformation that reaches *live* code and is still
    unconditionally meaning-preserving: both arms are the same statement, so
    the result does not depend on `c` at all, whatever it evaluates to.

    It aims squarely at `control.rt` -- "Simplifies control flow, and threads
    jumps" -- and at whatever merges identical arms. A compiler that threads
    the jump wrongly, or keeps one arm and drops the other's effect, changes
    the answer.

    The condition is a real expression over variables in scope rather than a
    literal, so neither arm can be folded away before the pass under test
    runs.
    """
    from . import flow as flow_mod
    fns = _flow_fns(prog)
    if not fns:
        return None
    original = checksum(prog)
    for _ in range(12):
        clone = copy.deepcopy(prog)
        fn = rng.choice([f for f in clone.functions
                         if getattr(f, "kind", "") == "flow"])
        places = _statement_paths(fn.body)
        if not places:
            continue
        path = rng.choice(places)
        block = _resolve(fn, path[:-1]) if len(path) > 1 else fn.body
        if block is None:
            continue
        index = path[-1]
        if not isinstance(index, int) or index >= len(block):
            continue
        target = block[index]
        # A `let` must not move inside a branch: the binding would stop being
        # visible to the statements after it.
        if isinstance(target, (flow_mod.Let, flow_mod.Break, flow_mod.Continue,
                               flow_mod.Return)):
            continue
        scope = _in_scope(fn, path)
        pool: List[object] = []
        _expressions(fn.body, pool)
        conds = []
        for candidate in pool:
            if getattr(candidate, "ty", "") != "bool":
                continue
            names: Set[str] = set()
            _reads(candidate, names)
            if names <= set(scope):
                conds.append(candidate)
        if not conds:
            continue
        block[index] = flow_mod.If(cond=copy.deepcopy(rng.choice(conds)),
                                   then=[copy.deepcopy(target)],
                                   otherwise=[copy.deepcopy(target)])
        try:
            if checksum(clone) != original:
                continue      # identical arms cannot change the answer
        except Exception:
            continue
        return clone
    return None


def _statement_paths(stmts: Sequence[object], path: Tuple = ()) -> List[Tuple]:
    """A path to every statement, including those nested in branches."""
    from . import flow as flow_mod
    out: List[Tuple] = []
    for index, stmt in enumerate(stmts):
        here = path + (index,)
        out.append(here)
        if isinstance(stmt, flow_mod.If):
            out.extend(_statement_paths(stmt.then, here + ("then",)))
            out.extend(_statement_paths(stmt.otherwise, here + ("otherwise",)))
        elif isinstance(stmt, flow_mod.While):
            out.extend(_statement_paths(stmt.body, here + ("body",)))
    return out


def insert(prog: Program, rng: random.Random) -> Optional[Program]:
    """A copy with a live-looking assignment in a branch the inputs never take.

    Returns None when there is nowhere to put one, or when the insertion turns
    out to change the oracle -- which means the branch was not dead and the
    mutant must not be reported.
    """
    from . import flow as flow_mod
    dead = dead_sides(prog)
    if not dead:
        return None
    rng.shuffle(dead)
    original = checksum(prog)
    for name, path in dead[:12]:
        clone = copy.deepcopy(prog)
        fn = next(f for f in clone.functions if f.name == name)
        block = _resolve(fn, path)
        if block is None:
            continue
        forbidden = {p.name for p in fn.params if p.ty != "u32"}
        forbidden |= set(prog.globals)
        targets = [n for n in _in_scope(fn, path) if n not in forbidden]
        pool: List[object] = []
        _expressions(fn.body, pool)
        # The expression has to be writable *here* too, not just the target:
        # one lifted from a sibling branch may name a `let` that branch owns.
        visible = set(targets)
        usable = []
        for candidate in pool:
            # The pool holds every expression in the body, and `If.cond` is a
            # `bool`. Assigning one to a `u32` local is `E0308: mismatched
            # types`, which is what ten of the first mutants were.
            if getattr(candidate, "ty", "") != "u32":
                continue
            names: Set[str] = set()
            _reads(candidate, names)
            if names <= visible:
                usable.append(candidate)
        pool = usable
        if not targets or not pool:
            continue
        target = rng.choice(targets)
        _make_mutable(fn.body, target)
        block.append(flow_mod.Assign(
            name=target, expr=copy.deepcopy(rng.choice(pool))))
        try:
            if checksum(clone) != original:
                continue      # the branch ran after all; not a finding
        except Exception:
            continue          # an oracle that throws settles nothing
        return clone
    return None
