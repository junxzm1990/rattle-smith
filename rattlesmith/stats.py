"""What a batch of programs actually contains.

A fuzzer that reports "500 seeds, no findings" is only reassuring if you know
what was in those 500 seeds. An operator that never appears has not been tested,
however long the campaign ran, and with swarm testing switched on the mix is
different for every seed. So the campaign counts what it generated and says so.
"""

from __future__ import annotations

from collections import Counter
from typing import Dict, Iterable, List, Sequence

from .ir import (Call, Count, Expr, Filter, Flow, Fold, FnCall, GlobalGet,
                 Mutate, Program, Pure, Recurse, Relate, Shape)
from . import flow as flow_mod
from .ops import OPS


def _walk(expr: Expr) -> Iterable[Expr]:
    yield expr
    for child in expr.children():
        for found in _walk(child):
            yield found


def _flow_expressions(stmts) -> Iterable[Expr]:
    for stmt in stmts:
        if isinstance(stmt, (flow_mod.Let, flow_mod.Assign, flow_mod.Return,
                             flow_mod.GlobalSet)):
            yield stmt.expr
        elif isinstance(stmt, flow_mod.If):
            yield stmt.cond
            for found in _flow_expressions(stmt.then):
                yield found
            for found in _flow_expressions(stmt.otherwise):
                yield found
        elif isinstance(stmt, flow_mod.While):
            for found in _flow_expressions(stmt.body):
                yield found


def _expressions(fn) -> Iterable[Expr]:
    from .shapes import Unpack
    if getattr(fn, "kind", "") == "floats":
        return iter(())        # a different expression language; see floats.py
    if isinstance(fn, Shape):
        for step in fn.lets:
            yield step.value if isinstance(step, Unpack) else step[1]
        yield fn.result
        return
    if isinstance(fn, Flow):
        for found in _flow_expressions(fn.body):
            yield found
        yield fn.result
    elif isinstance(fn, (Pure, Relate, Shape)):
        for _, expr in fn.lets:
            yield expr
        yield fn.result
    elif isinstance(fn, (Fold, Mutate, Count, Recurse)):
        yield fn.step
    elif isinstance(fn, Filter):
        yield fn.keep
        yield fn.emit


class Coverage:
    """Counts over one or many programs."""

    def __init__(self) -> None:
        self.ops: Counter = Counter()
        self.schemas: Counter = Counter()
        self.features: Counter = Counter()
        self.programs = 0
        self.nodes = 0
        self.sizes: List[int] = []

    def add(self, prog: Program) -> "Coverage":
        self.programs += 1
        if prog.globals:
            self.features["shared statics"] += len(prog.globals)
        self.sizes.append(prog.size())
        self.nodes += prog.size()
        for fn in prog.functions:
            self.schemas[fn.kind] += 1
            # The features below are Rattle's, not the arithmetic's: these are
            # the parts of the language a campaign is actually exercising.
            if isinstance(fn, Pure) and any(p.bound is not None for p in fn.params):
                self.features["requires clause"] += 1
            if isinstance(fn, Pure) and (fn.ret == "i32"
                                         or any(p.ty == "i32" for p in fn.params)):
                self.features["signed (ℤ) contracts"] += 1
            if isinstance(fn, (Fold, Filter, Count)):
                self.features["loop invariant"] += 1
            if isinstance(fn, Recurse):
                self.features["self-recursion"] += 1
            if isinstance(fn, Count):
                self.features["requires clause"] += 1
                self.features["termination measure"] += 1
            if isinstance(fn, Filter):
                self.features["induction lemma"] += 1
            if isinstance(fn, Mutate):
                self.features["&mut (old/new)"] += 1
            if isinstance(fn, Relate):
                self.features["relational contract"] += 1
            if isinstance(fn, Shape):
                self.features["struct, enum and match"] += 1
            if fn.kind == "floats":
                self.features["IEEE float arithmetic"] += 1
            if fn.kind == "wide":
                # Every `Wide` function widens a `u32` argument with `as u64`,
                # which is the `widen` row. It is counted here rather than in
                # the expression walk below, because a `u64` expression is not
                # part of the integer IR -- and without this the census
                # reported `widen` as never generated while it was being
                # generated in every one of these functions.
                self.features["64-bit arithmetic"] += 1
                self.ops["widen"] += 1
                for name, body in fn.lets:
                    self.nodes += body.size()
                self.nodes += fn.result.size()
            if isinstance(fn, Flow):
                self.features["mutable locals and branches"] += 1
                marks = _flow_marks(fn.body)
                for mark in marks:
                    self.features[mark] += 1
            for root in _expressions(fn):
                for node in _walk(root):
                    if isinstance(node, Call):
                        self.ops[node.op] += 1
                        if node.op in ("add_exact", "sub_exact", "mul_exact"):
                            self.features["exact arithmetic"] += 1
                        if node.op == "select":
                            self.features["if expression"] += 1
                        if node.op in ("div_k", "mod_k"):
                            self.features["division by a literal"] += 1
                    elif isinstance(node, FnCall):
                        self.features["calls between functions"] += 1
                    elif isinstance(node, GlobalGet):
                        self.features["reads a static"] += 1
        return self

    @property
    def unused(self) -> List[str]:
        return sorted(name for name in OPS if not self.ops[name])

    def report(self, tiers: Sequence[str] = ("pinned", "documented")) -> str:
        lines = []
        average = (self.nodes / self.programs) if self.programs else 0
        lines.append("{} programs, {} nodes, {:.1f} nodes per program "
                     "(smallest {}, largest {})".format(
                         self.programs, self.nodes, average,
                         min(self.sizes) if self.sizes else 0,
                         max(self.sizes) if self.sizes else 0))
        lines.append("")
        lines.append("schemas")
        for name, count in self.schemas.most_common():
            lines.append("  {:<22} {}".format(name, count))
        lines.append("")
        lines.append("features")
        for name, count in self.features.most_common():
            lines.append("  {:<22} {}".format(name, count))
        lines.append("")
        lines.append("operators")
        for name in sorted(OPS, key=lambda n: (-self.ops[n], n)):
            bar = "#" * min(40, self.ops[name] * 40 // max(1, max(self.ops.values() or [1])))
            lines.append("  {:<16} {:<6} {:<10} {}".format(
                name, self.ops[name], OPS[name].tier, bar))
        missing = [name for name in self.unused if OPS[name].tier in tiers]
        if missing:
            lines.append("")
            lines.append("never generated (and so never tested): {}".format(
                ", ".join(missing)))
        return "\n".join(lines)


def _flow_marks(stmts) -> set:
    """Which of the shapes from the Move corpus this body actually contains."""
    found = set()
    for stmt in stmts:
        if isinstance(stmt, flow_mod.Let) and stmt.shadows:
            found.add("shadowed name")
        if isinstance(stmt, flow_mod.Assign):
            found.add("reassignment")
        if isinstance(stmt, flow_mod.GlobalSet):
            found.add("writes a static")
        if isinstance(stmt, flow_mod.While):
            found.add("loop with assignment")
            found |= _flow_marks(stmt.body)
        if isinstance(stmt, flow_mod.If):
            found.add("branch assigns on one side"
                      if not stmt.otherwise else "both branches assign")
            found |= _flow_marks(stmt.then) | _flow_marks(stmt.otherwise)
        if isinstance(stmt, flow_mod.Break):
            found.add("break")
        if isinstance(stmt, flow_mod.Continue):
            found.add("continue")
        if isinstance(stmt, flow_mod.Return):
            found.add("early return")
    return found


def over(programs: Iterable[Program]) -> Coverage:
    found = Coverage()
    for prog in programs:
        found.add(prog)
    return found
