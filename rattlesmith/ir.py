"""The intermediate representation, and the Python oracle that evaluates it.

One IR, four renderings: Rattle source, Rust source, an AnTT specification, and
this evaluator. The evaluator is the oracle -- because the generator builds the
program and its specification together, rattle-smith knows the right answer
without needing a second compiler to vote.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .ops import (BOOL, FULL32, I32, I32_MAX, I32_MIN, MASK32, OPS, U32, U64,
                   Interval)

RANGES = {U32: (0, MASK32), U64: (0, (1 << 64) - 1), I32: (I32_MIN, I32_MAX)}


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------


class Expr:
    ty: str
    lo: int
    hi: int
    # Whether this interval was reached through a bit operation; see BIT_DERIVED.
    bit_derived: bool = False

    def children(self) -> Sequence["Expr"]:
        return ()

    def size(self) -> int:
        return 1 + sum(child.size() for child in self.children())


@dataclass
class Const(Expr):
    value: int
    ty: str = U32

    def __post_init__(self) -> None:
        if self.ty == BOOL:
            self.lo = self.hi = 1 if self.value else 0
            return
        # A literal that the type cannot hold is not a program, whoever asked
        # for it: the generator's operand fitting, a mutation, or a file.
        low, high = RANGES[self.ty]
        if not low <= self.value <= high:
            raise ValueError("{} cannot hold the literal {}".format(
                self.ty, self.value))
        self.lo = self.hi = self.value


@dataclass
class Var(Expr):
    """A name. Carries the interval of whatever it stands for -- *and* whether
    that interval was reached through a bit operation.

    Losing the second of those at the let boundary was the whole bug: a let is
    read through a `Var`, the flag defaulted to False, and an exact operator on
    a let-bound bit-derived value therefore looked perfectly licensed. Direct
    expressions were fine; generated programs are nothing but lets.
    """

    name: str
    ty: str = U32
    lo: int = 0
    hi: int = MASK32
    bit_derived: bool = False


# Operators whose interval rests on a bit-counting argument: `a | b` fits in
# as many bits as the wider operand, so it is bounded by that mask. True, and
# free for the generator -- but the prover has no route to it, and `grind`
# answers such a goal with an impossible counterexample, which the skill says
# to read as a missing fact rather than a false goal. A bound derived this way
# is therefore not fit to put in a contract.
BIT_DERIVED = {"bit_and", "bit_or", "bit_xor", "bit_not", "shl_k", "shr_k",
               "wrapping_shl", "rotate_left", "rotate_right", "count_ones",
               "count_zeros", "leading_zeros", "trailing_zeros", "swap_bytes",
               "reverse_bits"}

# Operators whose *safety* is licensed by their operands' ranges, rather than by
# something local like a nonzero divisor. If that licence comes from a
# bit-derived interval, the obligation cannot be discharged: the generator
# would be permitting an exact `*` on the strength of a bound the prover has no
# route to. Suppressing the claim and the hint was not enough -- the operator
# itself has to go.
RANGE_LICENSED = {"add_exact", "sub_exact", "mul_exact",
                  "add_exact_i", "sub_exact_i", "mul_exact_i"}


@dataclass
class Call(Expr):
    op: str
    args: List[Expr]

    def __post_init__(self) -> None:
        op = OPS[self.op]
        self.bit_derived = (self.op in BIT_DERIVED
                            or any(getattr(a, "bit_derived", False)
                                   for a in self.args))
        if self.op in RANGE_LICENSED and any(getattr(a, "bit_derived", False)
                                             for a in self.args):
            raise ValueError(
                "{} would be licensed by a bit-derived interval".format(self.op))
        if self.op in ("add_exact_i", "sub_exact_i", "mul_exact_i"):
            # Only the `pos` spelling of an i32 bound is confirmed, so `_hint`
            # can state a bound only while it stays non-negative. An operand
            # that reaches below zero therefore gets no hint, and the exact
            # operator would rest on a fact nothing supplies -- the same shape
            # of mistake as licensing exact arithmetic with a bit-derived
            # bound, and it has to be refused in the same place: here, where
            # the operator is built, not at each use site.
            for a in self.args:
                if getattr(a, "lo", 0) < 0:
                    raise ValueError(
                        "{} would rest on an i32 bound that cannot be "
                        "stated".format(self.op))
        self.ty = op.ret
        if op.interval is None:
            self.lo, self.hi = (0, 1) if op.ret == BOOL else FULL32
        else:
            got = op.interval(*[(a.lo, a.hi) for a in self.args])
            if got is None:
                raise ValueError("operator {} is not safe on these ranges".format(self.op))
            self.lo, self.hi = got

    def children(self) -> Sequence[Expr]:
        return self.args


@dataclass
class GlobalGet(Expr):
    """`G0.load(Ordering::Relaxed)`, spelled the same in both dialects."""

    name: str
    ty: str = U32

    def __post_init__(self) -> None:
        self.lo, self.hi = FULL32


@dataclass
class FnCall(Expr):
    """A call to an earlier function in the same crate.

    Verified calls are where contracts compose: the caller has to discharge the
    callee's `requires`, and may then assume its `ensures`.
    """

    fn: str
    args: List[Expr]
    ty: str = U32

    def __post_init__(self) -> None:
        self.lo, self.hi = FULL32

    def children(self) -> Sequence[Expr]:
        return self.args


def rebuilt_call(op: str, args: List[Expr], like: "Call") -> "Call":
    """A `Call` assembled without re-checking the interval analysis.

    The spec inliner substitutes let-bound variables into one closed term. That
    term is *rendered*, never run, and rebuilding it bottom-up made
    `Call.__post_init__` re-decide whether each exact operator was safe -- on a
    tree whose recomputed interval need not match the one the original node was
    validated against. The answer is not to re-decide: the node already passed,
    so carry its verdict across.
    """
    fresh = Call.__new__(Call)
    fresh.op = op
    fresh.args = args
    fresh.ty = like.ty
    fresh.lo, fresh.hi = like.lo, like.hi
    fresh.bit_derived = getattr(like, "bit_derived", False)
    return fresh


def interval_of(expr: Expr) -> Interval:
    return (expr.lo, expr.hi)


# ---------------------------------------------------------------------------
# Functions.  Each shape is a "schema": code, contract, specification and proof
# obligations that the generator knows how to produce together.
# ---------------------------------------------------------------------------


@dataclass
class Param:
    name: str
    ty: str
    lo: int = 0
    hi: int = MASK32
    # A bound the generator asks callers to prove, so that exact arithmetic fits.
    bound: Optional[int] = None


@dataclass
class Pure:
    """`#[total] fn f(a: u32, ..) -> u32 ensures { result ≡ specs.f_spec a .. }`"""

    name: str
    params: List[Param]
    lets: List[Tuple[str, Expr]]
    result: Expr
    kind: str = "pure"

    @property
    def ret(self) -> str:
        return self.result.ty

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


@dataclass
class Fold:
    """A left fold over a slice, whose invariant propagates by definition."""

    name: str
    acc: str
    item: str
    step: Expr  # over Var(acc), Var(item)
    kind: str = "fold"
    ret: str = U32

    def size(self) -> int:
        return self.step.size()


@dataclass
class Recurse:
    """A function that calls itself with a decreasing counter.

    New ground for the backend -- call lowering, the stack, whatever it does
    with self-calls -- and the Rust twin checks it, unlike SIMD, which would
    need a nightly toolchain and leave the generator unsupervised.

    The counter is stepped with `wrapping_sub`, not `-`: the branch guarantees
    it is nonzero there, but the interval analysis cannot see that, and an
    obligation the generator cannot discharge is one it should not create.
    """

    name: str
    counter: str
    carried: str
    step: Expr                  # over Var(carried), Var(counter)
    bound: int                  # the largest counter a call site may pass
    kind: str = "recurse"
    ret: str = U32

    def size(self) -> int:
        return self.step.size()


@dataclass
class Flow:
    """A function whose body is statements, not a chain of lets."""

    name: str
    params: List["Param"]
    body: List[object]          # flow.Stmt
    result: Expr
    kind: str = "flow"
    ret: str = U32

    def size(self) -> int:
        from .flow import Assign, If, Let, Return, While

        def weigh(stmts) -> int:
            total = 0
            for stmt in stmts:
                if isinstance(stmt, (Let, Assign, Return)):
                    total += stmt.expr.size()
                elif isinstance(stmt, If):
                    total += stmt.cond.size() + weigh(stmt.then) + weigh(stmt.otherwise)
                elif isinstance(stmt, While):
                    total += weigh(stmt.body)
                else:
                    total += 1
            return total

        return weigh(self.body) + self.result.size()


@dataclass
class Shape:
    """A function that builds data, takes it apart, and matches on it."""

    name: str
    params: List["Param"]
    # Either an ordinary `(name, expr)` let or a `shapes.Unpack` pattern.
    lets: List[object]
    result: Expr
    kind: str = "shape"
    ret: str = U32

    def size(self) -> int:
        from .shapes import step_expr
        return (sum(step_expr(s).size() for s in self.lets)
                + self.result.size())


@dataclass
class Relate:
    """A function whose contract states a *property* of the result, not a value.

    Every other schema says `result ≡ <term>`. Some of the library's nicest
    contracts do not: `isqrt` promises `result * result ≤ self × self <
    (result + 1) * (result + 1)`, and `saturating_add` promises `self ≤ result ×
    other ≤ result`. Proving an inequality is not the same work as proving an
    equation, so this schema asks for inequalities.

    Every claim is true by construction: the bounds come from the interval
    analysis, and the argument relations come from the operator table. The
    prover has to arrive at them by itself.
    """

    name: str
    params: List["Param"]
    lets: List[Tuple[str, Expr]]
    result: Expr
    claims: List[object]        # ops.Claim
    outcome: str = "outcome"    # the local the claims are written over
    kind: str = "relate"
    ret: str = U32

    def size(self) -> int:
        return sum(e.size() for _, e in self.lets) + self.result.size()


@dataclass
class Count:
    """`while i < limit { .. i = i + 1 }`: the first schema that must terminate.

    A `for` over a slice terminates by construction, but a `while` in total code
    also needs a measure, and `i = i + 1` needs its own proof that it does not
    overflow -- which only follows from the invariant. So this one shape
    exercises termination, a conjunctive invariant, and a specification that
    recurs on ℕ rather than on a list.
    """

    name: str
    index: str      # the loop counter
    acc: str        # the accumulator
    limit: str      # the by-value bound, which `requires` keeps small
    seed: str       # the accumulator's initial value
    bound: int      # what `requires` says about `limit`
    step: Expr      # over Var(acc), Var(index)
    kind: str = "count"
    ret: str = U32

    def size(self) -> int:
        return self.step.size()


@dataclass
class Mutate:
    """`fn f(x: &mut u32, by: u32)`, whose contract relates `x.old` to `x.new`.

    A `&mut` is the one place where a contract has to talk about change, and no
    other schema here goes near it.
    """

    name: str
    pointer: str   # the `&mut` parameter
    value: str     # a local holding its old value, which the spec is written over
    extra: str     # a by-value parameter
    step: Expr     # over Var(value), Var(extra)
    kind: str = "mutate"
    ret: str = "()"

    def size(self) -> int:
        return self.step.size()


@dataclass
class Filter:
    """Keeps the elements that pass a predicate, mapped through an expression."""

    name: str
    item: str
    keep: Expr  # bool, over Var(item)
    emit: Expr  # u32, over Var(item)
    kind: str = "filter"
    ret: str = "Vec<u32>"

    def size(self) -> int:
        return self.keep.size() + self.emit.size()


Function = object  # Pure | Fold | Filter


@dataclass
class CallSite:
    fn: str
    args: List[object]  # ints, or lists of ints for a slice argument


@dataclass
class Program:
    seed: int
    crate: str
    functions: List[object] = field(default_factory=list)
    calls: List[CallSite] = field(default_factory=list)
    # Declared types, which the `shape` schema needs and nothing else uses.
    structs: List[object] = field(default_factory=list)
    enums: List[object] = field(default_factory=list)
    # Nested generated types, declared innermost first.
    types: List[object] = field(default_factory=list)
    # `AtomicU32` statics that every function may read and write. Until now
    # each generated function was an island -- numbers in, a number out, no
    # effect on anything else -- so the checksum could only catch a wrong
    # return value. Shared state is how Csmith's functions reach each other,
    # and it is what makes a dropped or reordered store visible.
    globals: List[str] = field(default_factory=list)
    tiers: Sequence[str] = ("pinned", "documented")
    notes: List[str] = field(default_factory=list)
    # Whether the crate carries contracts at all. Without them nothing has to be
    # provable, which is what hunting crashes and miscompiles wants, and which
    # lets operators with no AnTT spelling in.
    contracts: bool = True

    def by_name(self, name: str):
        for fn in self.functions:
            if fn.name == name:
                return fn
        raise KeyError(name)

    def size(self) -> int:
        return sum(fn.size() for fn in self.functions)


# ---------------------------------------------------------------------------
# The oracle
# ---------------------------------------------------------------------------


def eval_expr(expr: Expr, env: Dict[str, int], fns: Optional[Dict[str, object]] = None,
              glob: Optional[Dict[str, int]] = None):
    """Evaluates an expression. `glob` travels with it so that a call made from
    inside an expression sees -- and can change -- the same shared state."""
    if isinstance(expr, Const):
        return expr.value
    if isinstance(expr, Var):
        return env[expr.name]
    if isinstance(expr, GlobalGet):
        # From the shared state, never from the function's own copy of it. The
        # copy is a snapshot taken at entry, so after a nested call wrote a
        # static, a later read in the same body still saw the old value.
        if glob is not None and expr.name in glob:
            return glob[expr.name]
        return env[expr.name]
    if isinstance(expr, Call):
        op = OPS[expr.op]
        # The lazy operators have to stay lazy here, or an effect on the side
        # that is never taken would still happen in the oracle. Harmless while
        # expressions were pure; wrong as soon as one can contain a call.
        if expr.op == "select":
            cond = eval_expr(expr.args[0], env, fns, glob)
            return eval_expr(expr.args[1] if cond else expr.args[2], env, fns,
                             glob)
        if expr.op == "and":
            return (eval_expr(expr.args[1], env, fns, glob)
                    if eval_expr(expr.args[0], env, fns, glob) else False)
        if expr.op == "or":
            left = eval_expr(expr.args[0], env, fns, glob)
            return left or eval_expr(expr.args[1], env, fns, glob)
        return op.py(*[eval_expr(a, env, fns, glob) for a in expr.args])
    if isinstance(expr, FnCall):
        assert fns is not None, "a call needs the rest of the crate to evaluate"
        return eval_fn(fns[expr.fn],
                       [eval_expr(a, env, fns, glob) for a in expr.args],
                       fns, glob)
    from .shapes import (Build, Choose, Field, MakeEnum, MakeStruct, Match,
                         Project)
    if isinstance(expr, MakeStruct):
        return {name: eval_expr(e, env, fns, glob) for name, e in expr.fields}
    if isinstance(expr, Field):
        return eval_expr(expr.value, env, fns, glob)[expr.name]
    if isinstance(expr, MakeEnum):
        return (expr.variant.name, [eval_expr(a, env, fns, glob)
                                    for a in expr.args])
    if isinstance(expr, Build):
        parts = [eval_expr(p, env, fns, glob) for p in expr.parts]
        kind = expr.of.kind
        if kind == "u32":
            return parts[0]
        if kind in ("box", "generic"):
            return parts[0]
        if kind == "enum":
            return (expr.variant, parts)
        if kind == "struct":
            return {name: value for (name, _), value in zip(expr.of.fields, parts)}
        return list(parts)            # tuple and array alike
    if isinstance(expr, Project):
        value = eval_expr(expr.value, env, fns, glob)
        if expr.step == "field":
            return value[expr.key]
        if expr.step in ("tuple", "index"):
            return value[expr.key]
        return value                   # unbox and generic are transparent
    if isinstance(expr, Choose):
        return eval_expr(expr.left if eval_expr(expr.cond, env, fns, glob)
                         else expr.right, env, fns, glob)
    if isinstance(expr, Match):
        chosen, payload = eval_expr(expr.scrutinee, env, fns, glob)
        for index, arm in enumerate(expr.arms):
            if (arm.index if arm.index is not None else index) == chosen:
                inner = dict(env)
                inner.update(zip(arm.binds, payload))
                return eval_expr(arm.body, inner, fns, glob)
        raise KeyError(chosen)
    raise TypeError(expr)


def eval_fn(fn, args: Sequence[object], fns: Optional[Dict[str, object]] = None,
            glob: Optional[Dict[str, int]] = None):
    """Evaluates one call. `glob` is the shared state, carried between calls."""
    value = _eval_fn(fn, args, fns, glob)
    return value


def _eval_fn(fn, args: Sequence[object], fns: Optional[Dict[str, object]] = None,
             glob: Optional[Dict[str, int]] = None):
    # Any function may *read* shared state, so it is in scope everywhere. Only
    # a `flow` body writes it, through GlobalSet.
    base = dict(glob or {})
    if isinstance(fn, Pure):
        env = dict(base, **{p.name: a for p, a in zip(fn.params, args)})
        for name, expr in fn.lets:
            env[name] = eval_expr(expr, env, fns, glob)
        return eval_expr(fn.result, env, fns, glob)
    if isinstance(fn, Fold):
        items, init = args[0], args[1]
        acc = init
        for x in items:
            acc = eval_expr(fn.step, dict(base, **{fn.acc: acc,
                                                   fn.item: x}), fns, glob)
        return acc
    if isinstance(fn, Recurse):
        counter, carried = args[0], args[1]
        while counter > 0:
            carried = eval_expr(fn.step, dict(base, **{fn.carried: carried,
                                                       fn.counter: counter}),
                                fns, glob)
            counter -= 1
        return carried
    from .simd import Simd as _Simd
    if isinstance(fn, _Simd):
        from .simd import evaluate as _seval, fold as _sfold
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env: Dict[str, object] = {}
        for name, expr in fn.lets:
            env[name] = _seval(expr, env, ints, fn.lanes)
        return _sfold(_seval(fn.result, env, ints, fn.lanes))
    from .narrow import Narrow as _Narrow
    if isinstance(fn, _Narrow):
        from .narrow import evaluate as _neval
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env: Dict[str, int] = {}
        for name, expr in fn.lets:
            env[name] = _neval(expr, env, ints, fn.width)
        value = _neval(fn.result, env, ints, fn.width)
        from .narrow import WIDTHS as _NW, as_signed as _as_signed, is_signed
        if is_signed(fn.width):
            # `(x as u32)` from an `i8`/`i16` sign-extends: `-1i8 as u32` is
            # 4294967295, not 255.
            return _as_signed(value, _NW[fn.width]) & MASK32
        # And it *truncates* from anything wider. Returning the value unmasked
        # was correct only while every width here fit in 32 bits; `u128` does
        # not, and 50 of 200 seeds disagreed with rustc until this masked.
        return value & MASK32
    from .wide import Wide as _Wide
    if isinstance(fn, _Wide):
        from .wide import evaluate as _weval
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env: Dict[str, int] = {}
        for name, expr in fn.lets:
            env[name] = _weval(expr, env, ints)
        return _weval(fn.result, env, ints)
    from .floats import Floats as _Floats
    if isinstance(fn, _Floats):
        from .floats import evaluate as _feval
        ints = {p.name: a for p, a in zip(fn.params, args)}
        env: Dict[str, float] = {}
        for name, expr in fn.lets:
            env[name] = _feval(expr, env, ints, fn.nan, fn.width)
        return _feval(fn.result, env, ints, fn.nan, fn.width)
    if isinstance(fn, Flow):
        # `_run` rather than `run`: the function body is a scope, but the tail
        # expression is *inside* it, so its bindings must still be in reach.
        from .flow import _Return, _run
        env = dict(glob or {})
        env.update({p.name: a for p, a in zip(fn.params, args)})
        try:
            _run(fn.body, env, fns, glob=glob)
            outcome = eval_expr(fn.result, env, fns, glob)
        except _Return as early:
            outcome = early.value
        # No copy-back: `GlobalSet` already wrote through to the shared state,
        # and copying the local snapshot over it would undo whatever a nested
        # call did.
        return outcome
    if getattr(fn, "kind", "") == "traits":
        from . import traits as traits_mod
        return traits_mod.evaluate(fn, args, fns, glob, eval_expr)
    if getattr(fn, "kind", "") == "infer":
        from . import infer as infer_mod
        return infer_mod.evaluate(fn)
    if getattr(fn, "kind", "") == "generic":
        from . import generic as generic_mod
        return generic_mod.evaluate(fn)
    if isinstance(fn, Shape):
        from .shapes import Unpack, bind_pattern
        env = dict(base, **{p.name: a for p, a in zip(fn.params, args)})
        for step in fn.lets:
            if isinstance(step, Unpack):
                # `bind_pattern` recurses, because a position may be a nested
                # pattern or a `_`. Pairing names with field keys positionally
                # here was correct only while every pattern was flat.
                bind_pattern(step.of, step.binds,
                             eval_expr(step.value, env, fns, glob), env)
            else:
                name, expr = step
                env[name] = eval_expr(expr, env, fns, glob)
        return eval_expr(fn.result, env, fns, glob)
    if isinstance(fn, Relate):
        env = dict(base, **{p.name: a for p, a in zip(fn.params, args)})
        for name, expr in fn.lets:
            env[name] = eval_expr(expr, env, fns, glob)
        return eval_expr(fn.result, env, fns, glob)
    if isinstance(fn, Count):
        limit, seed = args[0], args[1]
        acc = seed
        for index in range(limit):
            acc = eval_expr(fn.step, dict(base, **{fn.acc: acc,
                                                   fn.index: index}), fns, glob)
        return acc
    if isinstance(fn, Mutate):
        old, extra = args[0], args[1]
        return eval_expr(fn.step, dict(base, **{fn.value: old,
                                                 fn.extra: extra}), fns, glob)
    if isinstance(fn, Filter):
        out = []
        for x in args[0]:
            scope = dict(base, **{fn.item: x})
            if eval_expr(fn.keep, scope, fns, glob):
                out.append(eval_expr(fn.emit, scope, fns, glob))
        return out
    raise TypeError(fn)


FNV_OFFSET = 0xCBF2_9CE4_8422_2325
FNV_PRIME = 0x0000_0100_0000_01B3
MASK64 = 0xFFFF_FFFF_FFFF_FFFF


def mix(h: int, v: int) -> int:
    return ((h ^ (v & MASK64)) * FNV_PRIME) & MASK64


def checksum(program: Program) -> int:
    """The number that a correctly compiled program has to print.

    `main` folds a signed result in through `cast_unsigned`, which reinterprets
    the 32 bits rather than sign-extending them, so the oracle has to do the
    same. Getting this wrong is how the Rust twin earned its keep the first
    time: the low 32 bits of the checksum matched and the rest did not.
    """
    h = FNV_OFFSET
    fns = {fn.name: fn for fn in program.functions}
    # Shared state starts at zero and carries from one call to the next, so the
    # order of the calls matters to the answer.
    glob = {name: 0 for name in program.globals}
    for site in program.calls:
        fn = program.by_name(site.fn)
        value = eval_fn(fn, site.args, fns, glob)
        if isinstance(value, list):
            h = mix(h, len(value))
            for item in value:
                h = mix(h, item)
        elif getattr(fn, "ret", U32) == "u64":
            h = mix(h, value)          # already 64 bits wide
        elif getattr(fn, "ret", U32) == "f64":
            from .floats import nan_bits
            # The emitted program folds every float result the same way. Both
            # kinds go through it: a plain `f64` can be a zero whose sign
            # `min`/`max` leaves open just as a `MaybeNan` can, and `to_bits`
            # on `-0.0` is `0x8000_0000_0000_0000`.
            #
            # One seed in 2,738 found this: `float17` ends in `.min(..).max(..)`
            # and returns a zero, so the oracle folded `0x8000_0000_0000_0000`
            # while rustc produced `+0.0`, and the two checksums differed by a
            # single bit. The harness files that as a finding.
            h = mix(h, nan_bits(value, fn.width))
        elif getattr(fn, "ret", U32) == I32:
            h = mix(h, value & MASK32)
        else:
            h = mix(h, value)
    # ...and the final state is part of the answer, so a store that the
    # compiler drops or reorders shows up in the checksum.
    for name in program.globals:
        h = mix(h, glob[name])
    return h


def expected_stdout(program: Program) -> str:
    return "checksum {:016x}\n".format(checksum(program))
