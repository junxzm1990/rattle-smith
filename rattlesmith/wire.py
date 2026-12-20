"""Programs as JSON, so a finding outlives the seed that produced it.

A seed is enough to reproduce a program only while the generator is unchanged.
A *reduced* program has no seed at all, and a report that a future version of
rattle-smith cannot re-read is not much of a report. So every crate carries its
own `program.json`, and `rsmith replay` reads one back.

Reading is also a check: rebuilding the expressions re-runs the interval
analysis, so a file that claims an exact `a + b` on unbounded arguments is
rejected here rather than quietly becoming an unfair test.
"""

from __future__ import annotations

import json
from typing import Any, Dict, List

from .ir import (Call, CallSite, Const, Count, Expr, Filter, Flow, Fold,
                 FnCall, GlobalGet, Mutate, Param, Program, Pure, Recurse,
                 Relate, Shape, Var)
from . import flow as flow_mod


def stmt_to_json(stmt) -> Dict[str, Any]:
    if isinstance(stmt, flow_mod.Let):
        return {"s": "let", "name": stmt.name, "expr": expr_to_json(stmt.expr),
                "mutable": stmt.mutable, "shadows": stmt.shadows}
    if isinstance(stmt, flow_mod.GlobalSet):
        return {"s": "gset", "name": stmt.name, "expr": expr_to_json(stmt.expr)}
    if isinstance(stmt, flow_mod.Assign):
        return {"s": "assign", "name": stmt.name, "expr": expr_to_json(stmt.expr)}
    if isinstance(stmt, flow_mod.If):
        return {"s": "if", "cond": expr_to_json(stmt.cond),
                "then": [stmt_to_json(x) for x in stmt.then],
                "otherwise": [stmt_to_json(x) for x in stmt.otherwise]}
    if isinstance(stmt, flow_mod.While):
        return {"s": "while", "index": stmt.index, "limit": stmt.limit,
                "body": [stmt_to_json(x) for x in stmt.body]}
    if isinstance(stmt, flow_mod.Break):
        return {"s": "break"}
    if isinstance(stmt, flow_mod.Continue):
        return {"s": "continue"}
    if isinstance(stmt, flow_mod.Return):
        return {"s": "return", "expr": expr_to_json(stmt.expr)}
    raise TypeError(stmt)


def stmt_from_json(data) -> object:
    which = data["s"]
    if which == "let":
        return flow_mod.Let(data["name"], expr_from_json(data["expr"]),
                            data["mutable"], data["shadows"])
    if which == "gset":
        return flow_mod.GlobalSet(data["name"], expr_from_json(data["expr"]))
    if which == "assign":
        return flow_mod.Assign(data["name"], expr_from_json(data["expr"]))
    if which == "if":
        return flow_mod.If(expr_from_json(data["cond"]),
                           [stmt_from_json(x) for x in data["then"]],
                           [stmt_from_json(x) for x in data["otherwise"]])
    if which == "while":
        return flow_mod.While(data["index"], data["limit"],
                              [stmt_from_json(x) for x in data["body"]])
    if which == "break":
        return flow_mod.Break()
    if which == "continue":
        return flow_mod.Continue()
    if which == "return":
        return flow_mod.Return(expr_from_json(data["expr"]))
    raise ValueError(which)
from .shapes import (Arm, Build, Choose, EnumDef, Field, MakeEnum, MakeStruct,
                    Match, Nest, Project, StructDef, Ty, Unpack,
                     Variant)


def simd_expr_to_json(expr) -> Dict[str, Any]:
    return {"kind": expr.kind, "op": expr.op, "name": expr.name,
            "arg": expr.arg, "values": list(expr.values),
            "args": [simd_expr_to_json(a) for a in expr.args]}


def simd_expr_from_json(data):
    from .simd import SimdExpr
    return SimdExpr(kind=data["kind"], op=data["op"], name=data["name"],
                    arg=data["arg"], values=list(data.get("values", [])),
                    args=[simd_expr_from_json(a) for a in data["args"]])


def narrow_expr_to_json(expr) -> Dict[str, Any]:
    return {"kind": expr.kind, "op": expr.op, "name": expr.name,
            "arg": expr.arg, "value": expr.value, "amount": expr.amount,
            "via": expr.via,
            "args": [narrow_expr_to_json(a) for a in expr.args]}


def narrow_expr_from_json(data):
    from .narrow import NarrowExpr
    return NarrowExpr(kind=data["kind"], op=data["op"], name=data["name"],
                      arg=data["arg"], value=data["value"],
                      amount=data.get("amount", 0),
                      via=data.get("via", ""),
                      args=[narrow_expr_from_json(a) for a in data["args"]])


def wide_expr_to_json(expr) -> Dict[str, Any]:
    return {"kind": expr.kind, "op": expr.op, "name": expr.name,
            "arg": expr.arg, "value": expr.value,
            "args": [wide_expr_to_json(a) for a in expr.args]}


def wide_expr_from_json(data):
    from .wide import WideExpr
    return WideExpr(kind=data["kind"], op=data["op"], name=data["name"],
                    arg=data["arg"], value=data["value"],
                    args=[wide_expr_from_json(a) for a in data["args"]])


def float_expr_to_json(expr) -> Dict[str, Any]:
    return {"kind": expr.kind, "op": expr.op, "name": expr.name,
            "arg": expr.arg, "offset": expr.offset, "value": expr.value,
            "lo": expr.lo, "hi": expr.hi,
            "args": [float_expr_to_json(a) for a in expr.args]}


def float_expr_from_json(data):
    from .floats import FloatExpr
    return FloatExpr(kind=data["kind"], op=data["op"], name=data["name"],
                     arg=data["arg"], offset=data["offset"],
                     value=data["value"],
                     lo=data.get("lo", 0.0), hi=data.get("hi", 0.0),
                     args=[float_expr_from_json(a) for a in data["args"]])


def step_to_json(step) -> Dict[str, Any]:
    """A shape function's step: an ordinary let, or a destructuring pattern."""
    if isinstance(step, Unpack):
        return {"u": True, "binds": binds_to_json(step.binds),
                "of": ty_to_json(step.of), "value": expr_to_json(step.value)}
    name, expr = step
    return {"u": False, "name": name, "expr": expr_to_json(expr)}


def step_from_json(data):
    if data.get("u"):
        # "names" is the pre-nesting spelling: a flat list of strings.
        binds = (binds_from_json(data["binds"]) if "binds" in data
                 else list(data["names"]))
        return Unpack(binds, ty_from_json(data["of"]),
                      expr_from_json(data["value"]))
    return (data["name"], expr_from_json(data["expr"]))


def binds_to_json(binds) -> List[Any]:
    """A pattern position: a name, null for `_`, or a nested pattern."""
    out: List[Any] = []
    for bind in binds:
        if isinstance(bind, Nest):
            out.append({"of": ty_to_json(bind.of),
                        "binds": binds_to_json(bind.binds)})
        else:
            out.append(bind)
    return out


def binds_from_json(data) -> List[Any]:
    return [Nest(ty_from_json(b["of"]), binds_from_json(b["binds"]))
            if isinstance(b, dict) else b for b in data]


def ty_to_json(ty: Ty) -> Dict[str, Any]:
    return {
        "kind": ty.kind, "name": ty.name, "length": ty.length,
        "fields": [[n, ty_to_json(t)] for n, t in ty.fields],
        "variants": [[n, [ty_to_json(t) for t in p], r]
                     for n, p, r in ty.variants],
        "items": [ty_to_json(t) for t in ty.items],
        "inner": ty_to_json(ty.inner) if ty.inner is not None else None,
    }


def ty_from_json(data: Dict[str, Any]) -> Ty:
    return Ty(
        kind=data["kind"], name=data["name"], length=data["length"],
        fields=[(n, ty_from_json(t)) for n, t in data["fields"]],
        variants=[(n, [ty_from_json(t) for t in p], r)
                  for n, p, r in data["variants"]],
        items=[ty_from_json(t) for t in data["items"]],
        inner=ty_from_json(data["inner"]) if data["inner"] else None,
    )

VERSION = 1


def expr_to_json(expr: Expr) -> Dict[str, Any]:
    if isinstance(expr, Const):
        return {"k": "const", "value": expr.value, "ty": expr.ty}
    if isinstance(expr, Var):
        # `bit_derived` travels too: without it a reloaded program emits a
        # `prove!` the original suppressed, and its exact operators look
        # licensed when they are not.
        return {"k": "var", "name": expr.name, "ty": expr.ty,
                "lo": expr.lo, "hi": expr.hi,
                "bit_derived": expr.bit_derived}
    if isinstance(expr, Build):
        return {"k": "build", "of": ty_to_json(expr.of), "variant": expr.variant,
                "parts": [expr_to_json(p) for p in expr.parts]}
    if isinstance(expr, Project):
        return {"k": "project", "value": expr_to_json(expr.value),
                "step": expr.step, "key": expr.key,
                "result": ty_to_json(expr.result) if expr.result else None}
    if isinstance(expr, GlobalGet):
        return {"k": "gget", "name": expr.name}
    if isinstance(expr, MakeStruct):
        return {"k": "struct", "struct": expr.struct,
                "fields": [[n, expr_to_json(e)] for n, e in expr.fields]}
    if isinstance(expr, Field):
        return {"k": "field", "value": expr_to_json(expr.value),
                "name": expr.name}
    if isinstance(expr, MakeEnum):
        return {"k": "enum", "enum": expr.enum, "variant": vars(expr.variant),
                "args": [expr_to_json(a) for a in expr.args]}
    if isinstance(expr, Choose):
        return {"k": "choose", "cond": expr_to_json(expr.cond),
                "left": expr_to_json(expr.left),
                "right": expr_to_json(expr.right)}
    if isinstance(expr, Match):
        return {"k": "match", "scrutinee": expr_to_json(expr.scrutinee),
                "enum_name": expr.enum_name,
                "arms": [{"variant": vars(a.variant), "binds": a.binds,
                          "body": expr_to_json(a.body), "index": a.index}
                         for a in expr.arms]}
    if isinstance(expr, Call):
        return {"k": "op", "op": expr.op,
                "args": [expr_to_json(a) for a in expr.args]}
    if isinstance(expr, FnCall):
        return {"k": "call", "fn": expr.fn, "ty": expr.ty,
                "args": [expr_to_json(a) for a in expr.args]}
    raise TypeError(expr)


def expr_from_json(data: Dict[str, Any]) -> Expr:
    kind = data["k"]
    if kind == "const":
        return Const(data["value"], data["ty"])
    if kind == "var":
        return Var(data["name"], data["ty"], data["lo"], data["hi"],
                   data.get("bit_derived", False))
    if kind == "op":
        return Call(data["op"], [expr_from_json(a) for a in data["args"]])
    if kind == "call":
        return FnCall(data["fn"], [expr_from_json(a) for a in data["args"]],
                      data.get("ty", "u32"))
    if kind == "gget":
        return GlobalGet(data["name"])
    if kind == "build":
        return Build(ty_from_json(data["of"]),
                     [expr_from_json(p) for p in data["parts"]],
                     variant=data["variant"])
    if kind == "project":
        return Project(expr_from_json(data["value"]), data["step"], data["key"],
                       ty_from_json(data["result"]) if data["result"] else None)
    if kind == "struct":
        return MakeStruct(data["struct"],
                          [(n, expr_from_json(e)) for n, e in data["fields"]])
    if kind == "field":
        return Field(expr_from_json(data["value"]), data["name"])
    if kind == "enum":
        return MakeEnum(data["enum"], Variant(**data["variant"]),
                        [expr_from_json(a) for a in data["args"]])
    if kind == "choose":
        return Choose(expr_from_json(data["cond"]), expr_from_json(data["left"]),
                      expr_from_json(data["right"]))
    if kind == "match":
        return Match(expr_from_json(data["scrutinee"]),
                     [Arm(Variant(**a["variant"]), list(a["binds"]),
                          expr_from_json(a["body"]), a.get("index"))
                      for a in data["arms"]],
                     enum_name=data["enum_name"])
    raise ValueError("unknown expression kind {!r}".format(kind))


def fn_to_json(fn) -> Dict[str, Any]:
    if isinstance(fn, Pure):
        # `kind` separates the signed schema from the plain one, and the
        # coverage report reads it, so it has to survive a round trip.
        return {"kind": fn.kind, "name": fn.name,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, expr_to_json(e)] for name, e in fn.lets],
                "result": expr_to_json(fn.result)}
    if isinstance(fn, Fold):
        return {"kind": "fold", "name": fn.name, "acc": fn.acc, "item": fn.item,
                "step": expr_to_json(fn.step)}
    if isinstance(fn, Filter):
        return {"kind": "filter", "name": fn.name, "item": fn.item,
                "keep": expr_to_json(fn.keep), "emit": expr_to_json(fn.emit)}
    from .simd import Simd as _Simd
    if isinstance(fn, _Simd):
        return {"kind": "simd", "name": fn.name, "lanes": fn.lanes,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, simd_expr_to_json(e)] for name, e in fn.lets],
                "result": simd_expr_to_json(fn.result)}
    from .narrow import Narrow as _Narrow
    if isinstance(fn, _Narrow):
        return {"kind": "narrow", "name": fn.name, "width": fn.width,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, narrow_expr_to_json(e)] for name, e in fn.lets],
                "result": narrow_expr_to_json(fn.result)}
    from .wide import Wide as _Wide
    if isinstance(fn, _Wide):
        return {"kind": "wide", "name": fn.name,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, wide_expr_to_json(e)] for name, e in fn.lets],
                "result": wide_expr_to_json(fn.result)}
    from .floats import Floats as _Floats
    if isinstance(fn, _Floats):
        return {"kind": "floats", "name": fn.name, "nan": fn.nan,
                "width": fn.width,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, float_expr_to_json(e)] for name, e in fn.lets],
                "result": float_expr_to_json(fn.result)}
    if isinstance(fn, Flow):
        return {"kind": "flow", "name": fn.name,
                "params": [vars(p) for p in fn.params],
                "body": [stmt_to_json(x) for x in fn.body],
                "result": expr_to_json(fn.result)}
    if isinstance(fn, Shape):
        return {"kind": "shape", "name": fn.name,
                "params": [vars(p) for p in fn.params],
                "steps": [step_to_json(x) for x in fn.lets],
                "result": expr_to_json(fn.result)}
    if isinstance(fn, Relate):
        return {"kind": "relate", "name": fn.name,
                "params": [vars(p) for p in fn.params],
                "lets": [[name, expr_to_json(e)] for name, e in fn.lets],
                "result": expr_to_json(fn.result),
                "outcome": fn.outcome,
                "claims": [vars(c) for c in fn.claims]}
    if isinstance(fn, Recurse):
        return {"kind": "recurse", "name": fn.name, "counter": fn.counter,
                "carried": fn.carried, "bound": fn.bound,
                "step": expr_to_json(fn.step)}
    if isinstance(fn, Count):
        return {"kind": "count", "name": fn.name, "index": fn.index,
                "acc": fn.acc, "limit": fn.limit, "seed": fn.seed,
                "bound": fn.bound, "step": expr_to_json(fn.step)}
    if isinstance(fn, Mutate):
        return {"kind": "mutate", "name": fn.name, "pointer": fn.pointer,
                "value": fn.value, "extra": fn.extra,
                "step": expr_to_json(fn.step)}
    if getattr(fn, "kind", "") == "infer":
        return {"kind": "infer", "name": fn.name, "width": fn.width,
                "seed": fn.seed, "steps": [list(s) for s in fn.steps]}
    if getattr(fn, "kind", "") == "generic":
        return {"kind": "generic", "name": fn.name, "seed": fn.seed,
                "steps": [list(s) for s in fn.steps]}
    if getattr(fn, "kind", "") == "traits":
        return {"kind": "traits", "name": fn.name, "trait": fn.trait,
                "method": fn.method, "constant": fn.constant,
                "params": [vars(p) for p in fn.params],
                "impls": [{"struct": i.struct, "fields": list(i.fields),
                           "lets": [[n, expr_to_json(e)] for n, e in i.lets],
                           "result": expr_to_json(i.result),
                           "konst": i.konst}
                          for i in fn.impls]}
    raise TypeError(fn)


def fn_from_json(data: Dict[str, Any]):
    kind = data["kind"]
    if kind == "infer":
        from .infer import Infer
        return Infer(name=data["name"], width=data["width"],
                     seed=data["seed"],
                     steps=[tuple(x) for x in data["steps"]])
    if kind == "generic":
        from .generic import Generic
        return Generic(name=data["name"], seed=data["seed"],
                       steps=[tuple(x) for x in data["steps"]])
    if kind == "traits":
        from .traits import Dispatch, Impl
        return Dispatch(
            name=data["name"], trait=data["trait"], method=data["method"],
            constant=data["constant"],
            params=[Param(**p) for p in data["params"]],
            impls=[Impl(struct=i["struct"], fields=list(i["fields"]),
                        lets=[(n, expr_from_json(e)) for n, e in i["lets"]],
                        result=expr_from_json(i["result"]),
                        konst=i.get("konst", 0))
                   for i in data["impls"]])
    if kind in ("pure", "signed", "bits"):
        return Pure(name=data["name"],
                    params=[Param(**p) for p in data["params"]],
                    lets=[(name, expr_from_json(e)) for name, e in data["lets"]],
                    result=expr_from_json(data["result"]),
                    kind=kind)
    if kind == "fold":
        return Fold(name=data["name"], acc=data["acc"], item=data["item"],
                    step=expr_from_json(data["step"]))
    if kind == "filter":
        return Filter(name=data["name"], item=data["item"],
                      keep=expr_from_json(data["keep"]),
                      emit=expr_from_json(data["emit"]))
    if kind == "simd":
        from .simd import Simd
        return Simd(name=data["name"], lanes=data["lanes"],
                    params=[Param(**p) for p in data["params"]],
                    lets=[(name, simd_expr_from_json(e))
                          for name, e in data["lets"]],
                    result=simd_expr_from_json(data["result"]))
    if kind == "narrow":
        from .narrow import Narrow
        return Narrow(name=data["name"], width=data["width"],
                      params=[Param(**p) for p in data["params"]],
                      lets=[(name, narrow_expr_from_json(e))
                            for name, e in data["lets"]],
                      result=narrow_expr_from_json(data["result"]))
    if kind == "wide":
        from .wide import Wide
        return Wide(name=data["name"],
                    params=[Param(**p) for p in data["params"]],
                    lets=[(name, wide_expr_from_json(e))
                          for name, e in data["lets"]],
                    result=wide_expr_from_json(data["result"]))
    if kind == "floats":
        from .floats import Floats
        return Floats(name=data["name"], nan=data.get("nan", False),
                      width=data.get("width", "f64"),
                      params=[Param(**p) for p in data["params"]],
                      lets=[(name, float_expr_from_json(e))
                            for name, e in data["lets"]],
                      result=float_expr_from_json(data["result"]))
    if kind == "flow":
        return Flow(name=data["name"],
                    params=[Param(**p) for p in data["params"]],
                    body=[stmt_from_json(x) for x in data["body"]],
                    result=expr_from_json(data["result"]))
    if kind == "shape":
        return Shape(name=data["name"],
                     params=[Param(**p) for p in data["params"]],
                     lets=[step_from_json(x) for x in data["steps"]],
                     result=expr_from_json(data["result"]))
    if kind == "relate":
        from .ops import Claim
        return Relate(name=data["name"],
                      params=[Param(**p) for p in data["params"]],
                      lets=[(name, expr_from_json(e)) for name, e in data["lets"]],
                      result=expr_from_json(data["result"]),
                      outcome=data.get("outcome", "outcome"),
                      claims=[Claim(**c) for c in data["claims"]])
    if kind == "recurse":
        return Recurse(name=data["name"], counter=data["counter"],
                       carried=data["carried"], bound=data["bound"],
                       step=expr_from_json(data["step"]))
    if kind == "count":
        return Count(name=data["name"], index=data["index"], acc=data["acc"],
                     limit=data["limit"], seed=data["seed"], bound=data["bound"],
                     step=expr_from_json(data["step"]))
    if kind == "mutate":
        return Mutate(name=data["name"], pointer=data["pointer"],
                      value=data["value"], extra=data["extra"],
                      step=expr_from_json(data["step"]))
    raise ValueError("unknown schema {!r}".format(kind))


def to_json(prog: Program) -> Dict[str, Any]:
    return {
        "wire": VERSION,
        "seed": prog.seed,
        "crate": prog.crate,
        "tiers": list(prog.tiers),
        "notes": list(prog.notes),
        "contracts": prog.contracts,
        "globals": list(prog.globals),
        "types": [ty_to_json(t) for t in prog.types],
        "structs": [{"name": s.name, "fields": s.fields} for s in prog.structs],
        "enums": [{"name": e.name,
                   "variants": [vars(v) for v in e.variants]} for e in prog.enums],
        "functions": [fn_to_json(fn) for fn in prog.functions],
        "calls": [{"fn": c.fn, "args": c.args} for c in prog.calls],
    }


def from_json(data: Dict[str, Any]) -> Program:
    if data.get("wire") != VERSION:
        raise ValueError("this file is wire version {}, we speak {}".format(
            data.get("wire"), VERSION))
    prog = Program(seed=data["seed"], crate=data["crate"],
                   tiers=tuple(data["tiers"]), notes=list(data.get("notes", ())),
                   contracts=data.get("contracts", True))
    prog.globals = list(data.get("globals", ()))
    prog.types = [ty_from_json(d) for d in data.get("types", ())]
    prog.structs = [StructDef(**d) for d in data.get("structs", ())]
    prog.enums = [EnumDef(d["name"], [Variant(**v) for v in d["variants"]])
                  for d in data.get("enums", ())]
    prog.functions = [fn_from_json(f) for f in data["functions"]]
    prog.calls = [CallSite(c["fn"], c["args"]) for c in data["calls"]]
    return prog


def dump(prog: Program, path: str) -> None:
    with open(path, "w") as handle:
        json.dump(to_json(prog), handle, indent=2)
        handle.write("\n")


def load(path: str) -> Program:
    with open(path) as handle:
        return from_json(json.load(handle))
