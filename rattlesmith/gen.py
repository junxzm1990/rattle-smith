"""The random program generator.

Type-directed, interval-aware, and seeded: `Generator(seed).program()` is a pure
function of the seed and the configuration, so a finding is a seed plus a
config, and nothing else has to be kept.

The interval analysis is the part that earns its keep. Csmith avoids undefined
behavior by routing every arithmetic operation through a `safe_add`-style
wrapper. Rattle has no undefined behavior to avoid -- it has proof obligations
instead -- so instead of hiding the arithmetic we track what each subexpression
can be, and emit a bare `a + b` only where the ranges already show it cannot
overflow. The compiler then has to come to the same conclusion. Every exact
operator in a generated program is therefore a small dare.
"""

from __future__ import annotations

import contextlib
import copy
import random
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

from . import ops as ops_mod
from .ir import (BOOL, Call, CallSite, Const, Count, Filter, Flow, Fold,
                 FnCall, GlobalGet, Mutate, Param, Program, Pure, Recurse,
                 Relate, Shape, U32, U64, Var)
from . import flow as flow_mod
from .shapes import (Arm, Build, Match, Nest, Project, Ty, U32_TY, Unpack,
                     Variant)
from .bytes import ByteRng
from .ops import Claim, I32, I32_MAX, I32_MIN, MASK32, OPS


@dataclass
class Config:
    tiers: Tuple[str, ...] = ("pinned", "documented")
    functions: Tuple[int, int] = (1, 4)
    params: Tuple[int, int] = (1, 3)
    lets: Tuple[int, int] = (1, 5)
    depth: int = 3
    calls: Tuple[int, int] = (2, 6)
    slice_len: Tuple[int, int] = (0, 12)
    branches: bool = True
    cross_calls: bool = True
    requires_prob: float = 0.35
    # How often to try an operator that leaves a proof obligation first.
    obligation_bias: float = 0.5
    # How often a float function is `MaybeNan<f64>` rather than `f64`. In a
    # crate that writes contracts it is always `MaybeNan`, since `f64` would
    # leave a NaN-freedom goal open.
    maybe_nan: float = 0.5
    # Include the `u64` operations that are only a guess about a standard
    # integer method, rather than confirmed by code that compiles today.
    wide_guessed: bool = False
    # Generate `u8`/`u16` arithmetic. The scalar method names were a guess --
    # the types plainly exist, since the SIMD tests use `u8x16` -- and the
    # `narrow_u8` and `narrow_u16` probes have since confirmed wrapping
    # arithmetic, the bit operations and `rotate_left` at both widths.
    narrow_widths: bool = True
    # Generate `Simd<u32, N>`. The API mirroring Rust's portable SIMD was an
    # assumption taken from the tests; the `simd_u32` probe has confirmed
    # `u32x4` arithmetic, `splat`, `from_array` and `to_array` in plain Rattle.
    simd_lanes: bool = True
    # How often a `MaybeNan` function is single precision. Rounding after every
    # step is a different machine from the double one, so both are generated.
    single_precision: float = 0.4
    schemas: Tuple[str, ...] = ("pure", "fold", "filter", "signed", "mutate",
                                "count", "relate", "shape", "flow", "floats",
                                "recurse", "wide", "bits", "narrow",
                                "simd")
    # How deeply generated types may nest. The guide warns that a type which
    # nests too deeply can compile and then abort at run time, with a limit of
    # 128, so this is worth pushing.
    type_depth: int = 3
    # How deeply statements may nest, and how many a block may hold. The old
    # generator drew from a fixed list of patterns at depth at most one, which
    # averaged 1.5 levels of nesting -- closer to filling in a template than to
    # generating. These let a block hold a loop holding a branch holding a loop.
    stmt_depth: int = 4
    block_size: Tuple[int, int] = (1, 4)
    stmt_budget: int = 60
    # How often an expression contains a call, rather than only a leaf.
    call_in_expr: float = 0.15
    # How many shared `AtomicU32` statics the crate declares. Functions read
    # and write them, so calls affect each other and the order matters.
    globals_count: Tuple[int, int] = (0, 0)
    # How long a chain of one generic wrapper may get: `Hold<Hold<..<u32>>>`.
    # The Move corpus has `recursive_type_instantiation` for the cyclic case,
    # and Rattle's own guide warns that a type nesting too deeply "may compile
    # and then abort at run time". This builds the finite version, which is a
    # valid program with a known answer, and pushes its depth.
    generic_chain: Tuple[int, int] = (0, 0)
    # Two-sided `requires` on an i32, which is what lets exact ℤ arithmetic
    # fit. It was off by default and described as unconfirmed syntax -- but
    # the `signed_bound` probe had already confirmed it, and the `signed_bounds`
    # probe confirmed it again. The comment was stale, and while it stood,
    # `add_exact_i`, `sub_exact_i` and `mul_exact_i` were the only operators
    # that no campaign could ever generate.
    signed_bounds: bool = True
    # Whether to write contracts. Off unlocks the `runtime` tier, whose
    # operators have no AnTT spelling.
    contracts: bool = True

    @property
    def active_tiers(self) -> Tuple[str, ...]:
        return (tuple(self.tiers) + ("runtime",) if not self.contracts
                else tuple(self.tiers))
    # None means "every operator in `tiers`"; swarm testing narrows it.
    op_names: Optional[Tuple[str, ...]] = None
    # Interesting constants, in the Csmith tradition of favouring edge values.
    #
    # The second row is not about edges but about *truncation*. A confirmed
    # defect has narrowing casts emitting no truncation, so a narrow value is
    # read at full register width by any operation that compares it or shifts
    # it down. What exposes that is a value whose low half is zero or tiny
    # while its high half is not: `65536 as u16` is 0, and a `max` against the
    # untruncated 65536 picks the wrong operand every time. The reduced case
    # for that finding needed exactly such an argument.
    #
    # `0x...00` entries do the same at `u8`, where the low byte is what
    # survives the cast.
    corner: Tuple[int, ...] = (0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 255, 256, 65535,
                               65536, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFE, MASK32,
                               0xFFFF_0000, 0x1234_0000, 0xABCD_0000, 0x0001_0001,
                               0xFFFF_0001, 0x8000_0001, 0xFFFF_FF00, 0x1234_5600,
                               0x0100_0100, 0x7FFF_FF00)

    def with_wild(self) -> "Config":
        return Config(**dict(self.__dict__, tiers=tuple(self.tiers) + ("guessed",),
                             signed_bounds=True))

    def swarm(self, rng: random.Random) -> Tuple["Config", str]:
        """A random subset of the features, Csmith-style swarm testing.

        A generator that always uses every feature spends most of its time on
        programs that look alike. Turning a random handful off per seed makes
        the rare combinations -- all-bitwise, no branches, one deep expression
        -- actually happen, which is where swarm testing earned its reputation.
        """
        pool = [op.name for op in ops_mod.rows(self.active_tiers)]
        keep = [name for name in pool if rng.random() < 0.65]
        # Something has to be able to produce a u32 and a bool.
        for ty in (U32, BOOL):
            if not any(OPS[name].ret == ty for name in keep):
                choices = [op.name for op in ops_mod.by_result(self.tiers, ty)]
                keep.append(rng.choice(choices))
        schemas = [s for s in self.schemas if rng.random() < 0.7] or [rng.choice(list(self.schemas))]
        chosen = Config(**dict(
            self.__dict__,
            op_names=tuple(sorted(keep)),
            schemas=tuple(schemas),
            depth=rng.choice([1, 2, 3, 3, 4, 5]),
            branches=self.branches and rng.random() < 0.7,
            cross_calls=self.cross_calls and rng.random() < 0.6,
            requires_prob=rng.choice([0.0, 0.2, 0.35, 0.8]),
            maybe_nan=rng.choice([0.0, 0.5, 1.0]),
            single_precision=rng.choice([0.0, 0.4, 1.0]),
        ))
        note = ("swarm: {} operators, schemas {}, depth {}, branches {}, "
                "calls {}, requires {}, maybe_nan {}").format(
                    len(keep), "+".join(schemas), chosen.depth,
                    "on" if chosen.branches else "off",
                    "on" if chosen.cross_calls else "off", chosen.requires_prob,
                    chosen.maybe_nan)
        return chosen, note


class Budget(Exception):
    pass


class Generator:
    def __init__(self, seed: int, config: Optional[Config] = None,
                 data: Optional[bytes] = None) -> None:
        self.seed = seed
        # A copy, never the caller's object: a campaign shares one Config
        # across its workers, and `fold` used to set `cfg.tiers` and put it
        # back, which one thread could observe while another was mid-generation.
        self.cfg = copy.copy(config) if config is not None else Config()
        # `data` drives every choice from a byte string instead, which is what
        # lets a mutator steer generation; see `bytes.ByteRng`. A seed alone
        # keeps the old behaviour exactly, so every existing seed still
        # reproduces its program.
        self.rng = random.Random(seed) if data is None else ByteRng(data, seed)
        self.counter = 0
        self.notes: List[str] = []
        self.globals: List[str] = []
        self.pending: List[object] = []

    # -- helpers ----------------------------------------------------------

    def allowed(self, name: str) -> bool:
        return self.cfg.op_names is None or name in self.cfg.op_names

    @contextlib.contextmanager
    def _silently(self):
        """While this is held, the function being built states no spec.

        What it changes is who may be called from inside an expression: a
        silent function may call another silent one, a claiming function may
        not. See `try_call`.
        """
        was = getattr(self, "silent", False)
        self.silent = True
        try:
            yield
        finally:
            self.silent = was

    def fresh(self, stem: str) -> str:
        self.counter += 1
        return "{}{}".format(stem, self.counter)

    def constant(self, lo: int = 0, hi: int = MASK32) -> int:
        corner = [c for c in self.cfg.corner if lo <= c <= hi]
        if corner and self.rng.random() < 0.6:
            return self.rng.choice(corner)
        return self.rng.randint(lo, hi)

    def constant_of(self, ty: str, lo: Optional[int] = None,
                    hi: Optional[int] = None) -> int:
        """A literal of the right type. Signed literals stay non-negative.

        A negative `i32` literal would need `pos`'s counterpart in a contract,
        and we have not confirmed how that is spelled, so the generator stays
        on the half it can write down. Values still go negative at run time,
        through the wrapping operators.
        """
        if ty == I32:
            return self.constant(lo if lo is not None else 0,
                                 hi if hi is not None else I32_MAX)
        return self.constant(lo if lo is not None else 0,
                             hi if hi is not None else MASK32)

    # -- expressions ------------------------------------------------------

    def expr(self, ty: str, depth: int, env: Sequence[Var],
             fns: Sequence[object] = ()) -> object:
        """A random expression of type `ty`, over the variables in `env`.

        A boolean lands under a `cond` in the specification -- as a `select`'s
        condition, a filter's predicate, or a branch in a flow body -- and a
        library call there leaves a callee `ensures` to relate underneath it,
        which the tactic will not do. So no boolean this generator builds
        contains one, wherever it is going. Restricting the filter's predicate
        and then its value were the same fix applied twice in two places; this
        is it applied once.
        """
        if ty == BOOL:
            for _ in range(8):
                built = self._expr(ty, depth, env, fns)
                if not _mentions_op(built, self._CALLS_A_CALLEE):
                    return built
            numbers = [v for v in env if v.ty == U32]
            if numbers:
                return Call("lt", [self.rng.choice(numbers),
                                   Const(self.constant())])
            return Const(self.rng.randrange(2), BOOL)
        return self._expr(ty, depth, env, fns)

    def _expr(self, ty: str, depth: int, env: Sequence[Var],
              fns: Sequence[object] = ()) -> object:
        usable = [v for v in env if v.ty == ty]
        if depth <= 0 or (usable and self.rng.random() < 0.3):
            if self.globals and ty == U32 and self.rng.random() < 0.2:
                return GlobalGet(self.rng.choice(self.globals))
            if usable:
                # Bias towards the freshest binding, so that lets form a chain
                # instead of a pile of independent dead ends.
                index = min(len(usable) - 1, int(abs(self.rng.gauss(0, 1.2))))
                return usable[len(usable) - 1 - index]
            return self.leaf(ty, env)

        candidates = [op for op in ops_mod.by_result(self.cfg.active_tiers, ty)
                      if self.allowed(op.name)
                      and (op.name != "select" or self.cfg.branches)
                      and (self.cfg.contracts or not op.obligation)]
        self.rng.shuffle(candidates)
        if self.rng.random() < self.cfg.obligation_bias:
            # Operators that leave the compiler something to prove are the
            # point of the exercise, and the interval analysis refuses most
            # attempts at them, so give them the first try.
            candidates.sort(key=lambda op: not op.obligation)

        if (self.cfg.cross_calls and fns and ty == U32
                and self.rng.random() < self.cfg.call_in_expr):
            call = self.try_call(fns, depth, env)
            if call is not None:
                return call

        for op in candidates:
            built = self.try_op(op, depth, env, fns)
            if built is not None:
                return built
        return self.leaf(ty, env)

    def leaf(self, ty: str, env: Sequence[Var] = ()):
        if ty == BOOL:
            numbers = [v for v in env if v.ty == U32]
            compares = [n for n in ("lt", "le", "eq") if self.allowed(n)]
            if numbers and compares:
                left = self.rng.choice(numbers)
                # Not `left` again. `x < x` is false for every input, `x <= x`
                # and `x == x` are true for every input, and a condition that
                # cannot vary is a branch that never branches -- the compiler's
                # branch paths then go untested, and a mutation under such a
                # condition is unobservable. One of those tautologies is what
                # produced the first false `UNSOUND` of the session.
                others = [v for v in numbers if v.name != left.name]
                right = self.rng.choice(others + [Const(self.constant())])
                return Call(self.rng.choice(compares), [left, right])
            return Const(self.rng.randrange(2), BOOL)
        return Const(self.constant_of(ty), ty)

    def try_op(self, op, depth: int, env: Sequence[Var], fns: Sequence[object]):
        args: List[object] = []
        for position, param_ty in enumerate(op.params):
            if position in op.const_args:
                lo, hi = op.const_range.get(position, (0, MASK32))
                args.append(Const(self.constant(lo, hi), param_ty))
            else:
                built = self.expr(param_ty, depth - 1, env, fns)
                # Two operands that are the same expression collapse the
                # operator to a constant: `x.wrapping_sub(x)` is always zero,
                # `x.min(x)` is always `x`. A few redraws is enough to make
                # that rare without constraining the shape; if the environment
                # really offers nothing else, the duplicate is kept.
                for _ in range(3):
                    if not args or repr(built) != repr(args[-1]):
                        break
                    built = self.expr(param_ty, depth - 1, env, fns)
                if (args and repr(built) == repr(args[-1])
                        and op.name in ("lt", "le", "eq", "select")):
                    # Retrying cannot help when the environment holds a single
                    # number: `expr` keeps returning it. Two places make that
                    # fatal rather than merely dull. A comparison becomes a
                    # constant condition, and `select` with two identical arms
                    # -- `if c { a } else { a }` -- is a branch that cannot go
                    # two ways whatever the condition does. Either way the
                    # branch stops being a branch, so the last operand becomes
                    # a literal, which always says something.
                    built = Const(self.constant(), param_ty)
                args.append(built)
        fitted = self.fit(op, args)
        if fitted is not None:
            args = fitted
        try:
            return Call(op.name, args)
        except ValueError:
            return None  # the ranges do not let us prove this one safe

    def fit(self, op, args: List[object]) -> Optional[List[object]]:
        """Replaces the second operand so that an exact operator fits.

        Left to chance, `a - b` is provably safe only when the ranges happen to
        line up, which is rare, and the most interesting operators would barely
        appear. Choosing the second operand to suit the first makes them common
        without making them unfair: the obligation is still real, and still
        true.
        """
        if len(args) != 2 or not op.obligation or self.rng.random() < 0.3:
            return None
        left = args[0]

        def pick(ty: str, span: int):
            """A fitted operand, unless the only ones that fit are degenerate.

            Multiplying by 0 or 1 to satisfy an obligation technically works
            and teaches nobody anything, so leave those to chance.
            """
            if span < 64:
                return None
            try:
                # The span can run past what the type holds, when the left
                # operand's range sits below zero.
                return [left, Const(self.constant(0, span), ty)]
            except ValueError:
                return None

        if op.name == "add_exact" and left.hi < MASK32:
            return pick(U32, MASK32 - left.hi)
        if op.name == "sub_exact" and left.lo > 0:
            return pick(U32, left.lo)
        if op.name == "mul_exact" and left.hi > 0:
            return pick(U32, MASK32 // max(left.hi, 1))
        if op.name == "add_exact_i" and left.hi < I32_MAX:
            return pick(I32, min(I32_MAX - left.hi, I32_MAX))
        if op.name == "sub_exact_i" and left.lo > I32_MIN:
            return pick(I32, min(left.lo - I32_MIN, I32_MAX))
        if op.name == "mul_exact_i" and left.hi > 0:
            return pick(I32, I32_MAX // max(left.hi, 1))
        return None

    def try_call(self, fns: Sequence[object], depth: int, env: Sequence[Var]):
        """A call from inside an expression.

        `Flow` callees are included on purpose: those write shared statics, so
        the call's effect interleaves with the evaluation of the expression
        around it, and the order in which operands are evaluated starts to
        matter to the answer. That is a place compilers get wrong, and nothing
        here reached it while a call could only stand at the top of a statement.
        """
        # Only a function that defines a spec may be called from one. A caller
        # that states `result ≡ specs.caller_spec ..` has to name the callee's
        # spec inside its own, so a silent callee leaves "module .. has no
        # bits8_spec that can be named from here". This was written for `bits`
        # as a kind check, and `flow` then walked straight into it the moment
        # it was allowed into a proved crate -- hence the predicate, which is
        # the thing that actually knows. A silent function may call a claiming
        # one; the reverse cannot hold.
        from .antt import states_a_spec
        # A caller that states a spec has to name its callee's spec inside its
        # own, so it may only call a function that defines one. A caller that
        # states nothing has no such constraint, and a silent callee is worth
        # having there: a `Flow` writes shared statics, so the call's effect
        # interleaves with the evaluation of the expression around it. Losing
        # that was a real loss, which is why this asks who is calling.
        # The constraint exists only because a caller's spec has to name its
        # callee's. With no contracts at all there are no specs, so nothing
        # constrains the choice and an effectful callee is free again.
        # `Simd` takes `u32` parameters and returns a `u32`, so it is callable
        # like any other -- and worth calling, because it is otherwise a value
        # world of its own. Vector arithmetic that only appears in a function of
        # its own never meets a branch, a loop or a shared static; reached from
        # a `flow` body it does. These are the schemas nothing pins, so an
        # interaction between two of them is where a miscompilation could still
        # hide.
        #
        # `Narrow` is callable now too. It used to take `u8` or `u16`
        # parameters, which the integer expression builder cannot produce, so
        # the obstacle looked like teaching the IR two more widths. It was not:
        # the schema takes `u32` and narrows inside, which costs nothing and
        # puts the narrowing cast itself under test -- a probe shows `a as u8`
        # is accepted where nothing is proved, which is the configuration it
        # belongs to.
        from .narrow import Narrow as _CallableNarrow
        from .simd import Simd as _CallableSimd
        unconstrained = (not self.cfg.contracts) or getattr(self, "silent", False)
        choices = [f for f in fns
                   if isinstance(f, (Pure, Flow, _CallableSimd,
                                     _CallableNarrow))
                   and f.ret == U32
                   and (unconstrained or states_a_spec(f))
                   and all(getattr(p, "bound", None) is None for p in f.params)]
        if not choices:
            return None
        callee = self.rng.choice(choices)
        args = [self.expr(p.ty, depth - 1, env, ()) for p in callee.params]
        return FnCall(callee.name, args)

    # -- function schemas -------------------------------------------------

    def nontrivial(self, ty: str, env: Sequence[Var], fns: Sequence[object],
                   tries: int = 8):
        """An expression that actually computes something.

        Without this the generator happily emits `let v6 = v5;` chains, which
        make a long program with a one-word specification and test nothing.
        """
        built = None
        for _ in range(tries):
            built = self.expr(ty, self.cfg.depth, env, fns)
            if isinstance(built, (Call, FnCall)):
                return built
        return built

    def pure(self, fns: Sequence[object]) -> Pure:
        name = self.fresh("pure")
        params: List[Param] = []
        for _ in range(self.rng.randint(*self.cfg.params)):
            bound = None
            if self.rng.random() < self.cfg.requires_prob:
                bound = self.rng.choice([16, 100, 256, 1000, 65536])
            params.append(Param(self.fresh("a"), U32, 0,
                                (bound - 1) if bound else MASK32, bound))

        env: List[Var] = [Var(p.name, p.ty, p.lo, p.hi) for p in params]
        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(*self.cfg.lets)):
            body = self.nontrivial(U32, env, fns)
            name_v = self.fresh("v")
            lets.append((name_v, body))
            env.append(Var(name_v, body.ty, body.lo, body.hi,
                           getattr(body, "bit_derived", False)))

        result = self.nontrivial(U32, env, fns)
        # A `pure` function states `ensures { result ≡ specs.f_spec args }`, and
        # the compiler proves the executable meets that claim against a formal
        # model of x86 (bootstrap/recheck/Result.antt). Its result is therefore
        # *already pinned*: comparing it against this project's oracle re-derives
        # a theorem, and a binding the result does not read costs nothing by
        # going unobserved, because there is nothing left to observe.
        #
        # Folding every unread binding in was tried, and it bought no coverage
        # that mattered while making the `ensures` a shape the tactic could not
        # close -- `goal returns .. result = wrapping_add-v24` in campaign 9.
        # So only the degenerate case is fixed, where the function would read
        # none of its own bindings at all.
        #
        # The schemas where folding *is* worth it are the ones that state no
        # spec -- `bits`, `wide` and `MaybeNan` floats -- since nothing pins
        # their results and the oracle is the only check there is. Each folds
        # its own bindings; see `Generator.bits`, `.wide` and `.floats`.
        if lets and not any(_mentions(result, n) for n, _ in lets):
            last = [v for v in env if v.name == lets[-1][0]][0]
            try:
                result = Call("wrapping_add", [result, last])
            except ValueError:
                result = last
        # Bind the result too. `prove!` hints are emitted after lets, so an
        # exact operator left in the final expression had no hint behind it --
        # which is where `goal overflow_mul-result` came from.
        final = self.fresh("v")
        lets.append((final, result))
        return Pure(name=name, params=params, lets=lets,
                    result=Var(final, U32, result.lo, result.hi))

    def signed(self, fns: Sequence[object]) -> Pure:
        """The same straight-line shape as `pure`, over `i32` and so over ℤ.

        Signed arithmetic is a different corner of the prover: the values live
        in ℤ, wrapping goes through `wrapped 32`, and an exact `+` has two
        bounds to clear rather than one.
        """
        name = self.fresh("signed")
        params: List[Param] = []
        for _ in range(self.rng.randint(*self.cfg.params)):
            bound = None
            if self.cfg.signed_bounds and self.rng.random() < self.cfg.requires_prob:
                bound = self.rng.choice([100, 1000, 65536, 1 << 20])
            lo, hi = (0, bound) if bound else (I32_MIN, I32_MAX)
            params.append(Param(self.fresh("s"), I32, lo, hi, bound))

        env: List[Var] = [Var(p.name, I32, p.lo, p.hi) for p in params]
        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(*self.cfg.lets)):
            body = self.nontrivial(I32, env, fns)
            name_v = self.fresh("w")
            lets.append((name_v, body))
            env.append(Var(name_v, body.ty, body.lo, body.hi,
                           getattr(body, "bit_derived", False)))
        result = self.nontrivial(I32, env, fns)
        if lets and not any(_mentions(result, n) for n, _ in lets):
            last = [v for v in env if v.name == lets[-1][0]][0]
            try:
                result = Call("wrapping_add_i", [result, last])
            except ValueError:
                result = last
        # Still a `Pure` -- the same straight-line shape -- but reported apart,
        # because what it exercises in the prover is not the same thing.
        return Pure(name=name, params=params, lets=lets, result=result,
                    kind="signed")

    def fold(self, fns: Sequence[object]) -> Fold:
        acc, item = self.fresh("acc"), self.fresh("x")
        env = [Var(acc, U32, 0, MASK32), Var(item, U32, 0, MASK32)]
        # The step has to be total for every accumulator, so no exact
        # arithmetic here: the loop would need a bound in its invariant.
        step = self.wrapping_expr(env, must_use=item)
        return Fold(name=self.fresh("fold"), acc=acc, item=item, step=step)

    def wrapping_expr(self, env: Sequence[Var], must_use: Optional[str] = None):
        """An expression built only from operators that are total everywhere.

        `must_use` names a variable the result has to mention, so that a fold
        step actually reads its element and a filter actually looks at `x`.
        """
        for _ in range(12):
            built = self._wrapping_expr(env)
            if must_use is None or _mentions(built, must_use):
                return built
        spare = Var(must_use, U32, 0, MASK32)
        return Call("wrapping_add", [built, spare])

    def _wrapping_expr(self, env: Sequence[Var]):
        total = ("wrapping_add", "wrapping_sub", "wrapping_mul", "saturating_add",
                 "saturating_sub", "bit_and", "bit_or", "bit_xor", "bit_not",
                 "shr_k", "shl_k", "mod_k", "div_k", "min", "max")
        depth = self.cfg.depth
        node = None
        for _ in range(self.rng.randint(1, 3)):
            usable = [n for n in total if n in OPS
                      and OPS[n].tier in self.cfg.active_tiers
                      and self.allowed(n)]
            if not usable:
                usable = ["wrapping_add"]  # the floor: always available
            op = OPS[self.rng.choice(usable)]
            args = []
            for position, ty in enumerate(op.params):
                if position in op.const_args:
                    lo, hi = op.const_range.get(position, (0, MASK32))
                    args.append(Const(self.constant(lo, hi), ty))
                elif node is not None and self.rng.random() < 0.6:
                    args.append(node)
                    node = None
                else:
                    args.append(self.expr(ty, 1, env, ()))
            node = Call(op.name, args)
        return node if node is not None else Var(env[0].name, U32, 0, MASK32)

    def relate(self, fns: Sequence[object]) -> Optional[Relate]:
        """A function whose contract is an inequality rather than an equation.

        The claims have to be both true and *expressible*: a clause sees the
        parameters and `result`, never a let-bound local, so an
        argument-relative fact is only available when the outermost operator's
        operands are parameters or literals.
        """
        name = self.fresh("rel")
        params: List[Param] = []
        for _ in range(self.rng.randint(1, 2)):
            bound = None
            if self.rng.random() < self.cfg.requires_prob:
                bound = self.rng.choice([100, 1000, 65536])
            params.append(Param(self.fresh("a"), U32, 0,
                                (bound - 1) if bound else MASK32, bound))
        env: List[Var] = [Var(p.name, p.ty, p.lo, p.hi) for p in params]

        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randrange(3)):
            body = self.nontrivial(U32, env, fns)
            fresh = self.fresh("v")
            lets.append((fresh, body))
            env.append(Var(fresh, body.ty, body.lo, body.hi,
                           getattr(body, "bit_derived", False)))

        result = self.relational_result(env, fns, params)
        if result is None:
            return None
        claims = self.claims_for(result, params)
        if not claims:
            # Every bound it could have stated was bit-derived, so there is
            # nothing provable left to claim. Another schema instead.
            return None
        # Drop any let the result never reads, so the body says what it means.
        live = [pair for pair in lets if _mentions(result, pair[0])
                or any(_mentions(other, pair[0]) for name_, other in lets
                       if name_ != pair[0])]
        return Relate(name=name, params=params, lets=live, result=result,
                      claims=claims)

    def relational_result(self, env, fns, params):
        """Prefers an outermost operator that has something to say about itself.

        Its operands come from the whole environment, lets included. A fact
        about an operand a clause cannot see is simply dropped, rather than the
        whole operator being passed over -- `min(a, v4)` still supports
        `result ≤ a`.
        """
        speaking = [op for op in ops_mod.rows(self.cfg.active_tiers)
                    if op.facts and op.ret == U32 and self.allowed(op.name)]
        self.rng.shuffle(speaking)
        for op in speaking:
            built = self.try_op(op, 2, env, ())
            if built is not None:
                return built
        return self.nontrivial(U32, env, fns)

    def claims_for(self, result, params) -> List[Claim]:
        return claims_for(result, params)

    # -- statements ------------------------------------------------------

    def flow(self, fns: Sequence[object]) -> Flow:
        with self._silently():
            return self._flow(fns)

    def _flow(self, fns: Sequence[object]) -> Flow:
        """Mutable locals, branches that assign, loops, shadowing.

        The shapes are taken from what broke another compiler of this kind --
        a branch that assigns on one side only, a parameter reassigned, a name
        shadowed, an assignment inside a loop, a swap, an early return -- but
        they are no longer drawn from a fixed list at a fixed depth. `block`
        recurses, so a loop can hold a branch that holds a loop, and the shape
        of a body is as random as its leaves.

        Only operators that are total everywhere appear, so the oracle stays
        exact without reasoning about intervals across branches.
        """
        name = self.fresh("flow")
        params = [Param(self.fresh("a"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        live: List[Var] = [Var(p.name, p.ty, p.lo, p.hi) for p in params]
        mutable: List[str] = [p.name for p in params]
        budget = [self.cfg.stmt_budget]

        first = self.fresh("x")
        body: List[object] = [flow_mod.Let(first, self.wrapping_expr(live),
                                           mutable=True)]
        live.append(Var(first, U32, 0, MASK32))
        mutable.append(first)
        body.extend(self.block(live, mutable, self.cfg.stmt_depth, budget,
                               fns=fns))

        result = self.wrapping_expr(live, must_use=first)
        return Flow(name=name, params=params, body=body, result=result)

    def block(self, live: List[Var], mutable: List[str], depth: int,
              budget: List[int], in_loop: Optional[str] = None,
              fns: Sequence[object] = ()) -> List[object]:
        """A list of statements, each of which may contain more statements.

        The scope is its own: a `let` inside a block is visible only inside it,
        in both dialects, so the lists are copied on the way in. Leaking them
        outward produced code that named a variable past the end of its block.
        """
        live, mutable = list(live), list(mutable)
        out: List[object] = []
        for _ in range(self.rng.randint(*self.cfg.block_size)):
            if budget[0] <= 0:
                break
            out.extend(self.statement(live, mutable, depth, budget, in_loop, fns))
        if not out:
            target = self.rng.choice(mutable)
            out.append(flow_mod.Assign(target,
                                       self.wrapping_expr(live, must_use=target)))
        return out

    def statement(self, live: List[Var], mutable: List[str], depth: int,
                  budget: List[int], in_loop: Optional[str],
                  fns: Sequence[object] = ()) -> List[object]:
        """One statement, weighted by how much room is left to nest."""
        budget[0] -= 1
        target = self.rng.choice(mutable)
        kinds = ["assign", "assign", "let", "shadow", "swap"]
        if self.globals:
            kinds += ["global_set", "global_set"]
        # A body could not call anything: `block` and `statement` never received
        # `fns`, and `wrapping_expr` has no call path. So the one schema with
        # nested control flow had no way to compose with the eleven that produce
        # values, and every value in a `flow` body was u32 wrapping arithmetic.
        if fns:
            kinds += ["call", "call"]
        if depth > 0:
            kinds += ["if", "if", "if_else", "while", "while"]
        if in_loop is not None:
            kinds += ["jump"]
        if depth > 0 and self.rng.random() < 0.15:
            kinds = ["return"]
        kind = self.rng.choice(kinds)

        if kind == "assign":
            return [flow_mod.Assign(target,
                                    self.wrapping_expr(live, must_use=target))]
        if kind == "let":
            fresh = self.fresh("y")
            out = [flow_mod.Let(fresh, self.wrapping_expr(live), mutable=True)]
            live.append(Var(fresh, U32, 0, MASK32))
            mutable.append(fresh)
            return out
        if kind == "call":
            built = self.try_call(fns, 1, live)
            if built is None:
                return [flow_mod.Assign(target,
                                        self.wrapping_expr(live, must_use=target))]
            fresh = self.fresh("c")
            live.append(Var(fresh, U32, 0, MASK32))
            mutable.append(fresh)
            return [flow_mod.Let(fresh, built, mutable=True)]
        if kind == "shadow":
            return [flow_mod.Let(self.rng.choice(mutable),
                                 self.wrapping_expr(live), mutable=True,
                                 shadows=True)]
        if kind == "swap":
            if len(mutable) < 2:
                return [flow_mod.Assign(target, self.wrapping_expr(live))]
            left, right = self.rng.sample(mutable, 2)
            spare = self.fresh("t")
            return [flow_mod.Let(spare, Var(left, U32, 0, MASK32)),
                    flow_mod.Assign(left, Var(right, U32, 0, MASK32)),
                    flow_mod.Assign(right, Var(spare, U32, 0, MASK32))]
        if kind == "global_set":
            return [flow_mod.GlobalSet(self.rng.choice(self.globals),
                                       self.wrapping_expr(live))]
        if kind == "return":
            return [flow_mod.Return(self.wrapping_expr(live))]
        if kind == "jump":
            # `continue` must step the counter itself or the loop never ends.
            if self.rng.random() < 0.5:
                return [flow_mod.Assign(in_loop,
                                        Call("wrapping_add",
                                             [Var(in_loop, U32, 0, MASK32),
                                              Const(1)])),
                        flow_mod.Continue()]
            return [flow_mod.Break()]
        if kind == "while":
            limit = self.rng.choice([2, 3, 4, 8, 16])
            index = self.fresh("i")
            inner = list(live) + [Var(index, U32, 0, limit)]
            return [flow_mod.While(index, limit,
                                   self.block(inner, mutable, depth - 1, budget,
                                              in_loop=index, fns=fns))]
        then = self.block(live, mutable, depth - 1, budget, in_loop, fns=fns)
        if kind == "if_else":
            return [flow_mod.If(self.leaf(BOOL, live), then,
                                self.block(live, mutable, depth - 1, budget,
                                           in_loop, fns=fns))]
        return [flow_mod.If(self.leaf(BOOL, live), then)]

    # -- types -----------------------------------------------------------

    def random_type(self, depth: int, budget: List[int],
                    plain: bool = False) -> Ty:
        """A type tree. `budget` caps how many u32 leaves the whole thing has.

        `plain` restricts it to types that can be copied out of an array. A
        generated struct or enum derives `Drop`, not `Copy`, so reading one out
        of an array would be a move -- and unlike a struct field or a `Box`,
        an array has no partial move. Rust says so in as many words ("cannot
        move out of type `[T; N]`, a non-copy array") and Rattle's borrow
        checker follows the same rule, so arrays hold only plain data.
        """
        if depth <= 0 or budget[0] <= 1:
            budget[0] -= 1
            return U32_TY
        low, high = self.cfg.generic_chain
        if not plain and high > 0 and self.rng.random() < 0.35:
            return self.generic_chain(self.rng.randint(low, high), budget)
        kinds = (["tuple", "array"] if plain
                 else ["struct", "enum", "tuple", "array", "box", "generic"])
        kind = self.rng.choice(kinds)
        if kind == "struct":
            count = self.rng.randint(2, 3)
            return Ty("struct", self.fresh("Rec"),
                      fields=[("f{}".format(i), self.random_type(depth - 1, budget))
                              for i in range(count)])
        if kind == "enum":
            variants = []
            for index in range(self.rng.randint(2, 3)):
                width = self.rng.randrange(3)
                payload = [self.random_type(depth - 1, budget) for _ in range(width)]
                variants.append(("V{}".format(index), payload,
                                 bool(payload) and self.rng.random() < 0.4))
            if all(not p for _, p, _ in variants):
                variants[0] = (variants[0][0],
                               [self.random_type(depth - 1, budget)], False)
            return Ty("enum", self.fresh("Pick"), variants=variants)
        if kind == "tuple":
            return Ty("tuple", items=[self.random_type(depth - 1, budget, plain)
                                      for _ in range(self.rng.randint(2, 3))])
        if kind == "array":
            length = self.rng.randint(2, 4)
            return Ty("array", length=length,
                      inner=self.random_type(depth - 1, budget, plain=True))
        if kind == "box":
            return Ty("box", inner=self.random_type(depth - 1, budget))
        return Ty("generic", self.fresh("Hold"),
                  inner=self.random_type(depth - 1, budget))

    def generic_chain(self, length: int, budget: List[int]) -> Ty:
        """`Hold<Hold<..<u32>>>`, nested `length` deep.

        One wrapper type, instantiated at itself over and over. The value is
        finite and its answer is known, so a compiler that gets the layout or
        the depth limit wrong says so in the checksum rather than silently.
        """
        wrapper = self.fresh("Chain")
        budget[0] -= 1
        ty = U32_TY
        for _ in range(max(length, 1)):
            ty = Ty("generic", wrapper, inner=ty)
        return ty

    def build_value(self, ty: Ty, env: Sequence[Var]) -> Build:
        """A value of that type, with numbers computed from the arguments."""
        if ty.kind == "u32":
            return Build(ty, [self.expr(U32, 1, env, ())])
        if ty.kind == "enum":
            index = self.rng.randrange(len(ty.variants))
            payload = ty.variants[index][1]
            return Build(ty, [self.build_value(t, env) for t in payload],
                         variant=index)
        if ty.kind == "struct":
            kids = [t for _, t in ty.fields]
        elif ty.kind == "tuple":
            kids = list(ty.items)
        elif ty.kind == "array":
            kids = [ty.inner] * ty.length
        else:
            kids = [ty.inner]
        return Build(ty, [self.build_value(t, env) for t in kids])

    def pattern(self, ty: Ty, depth: int = 0):
        """Binds for `ty`, and the `(name, type)` leaves they bound.

        A field is named, replaced by `_`, or taken apart by a nested pattern.
        All three were confirmed against the compiler first -- the generator
        had only ever emitted the flat all-names form.

        At least one leaf is always named: `harvest` continues from one of
        them, and a pattern of nothing but wildcards would leave it nothing to
        read.
        """
        parts = ([t for _, t in ty.fields] if ty.kind == "struct"
                 else list(ty.items))
        binds, leaves = [], []
        for part in parts:
            if (part.kind in ("struct", "tuple") and depth < 2
                    and self.rng.random() < 0.35):
                sub, sub_leaves = self.pattern(part, depth + 1)
                binds.append(Nest(part, sub))
                leaves.extend(sub_leaves)
            elif self.rng.random() < 0.2:
                # `_` at any field position, not only a `u32` one: of 156
                # pattern positions measured across 119 shape seeds, just 3
                # were a plain `u32`, so gating on that made the wildcard
                # unreachable in practice -- 0 in 119 seeds. A probe confirmed
                # `_` consumes a struct field and a `Box` field too
                # (`ws 12`, `wb 4`).
                binds.append(None)
            else:
                name = self.fresh("u")
                binds.append(name)
                leaves.append((name, part))
        if not leaves:
            # Every position came out a wildcard. Name the first one.
            name = self.fresh("u")
            binds[0] = name
            leaves.append((name, parts[0]))
        return binds, leaves

    def harvest(self, value, ty: Ty, env: Sequence[Var], depth: int = 0):
        """Projects a value down to one u32, matching through any enum.

        This is what makes a deep type observable: without a path from the
        leaves back to the checksum, a miscompiled layout would never show up
        in the output.
        """
        # The guard is only there to stop runaway recursion; a generated type
        # is always finite. It used to be 8, which quietly turned a 16-deep
        # generic chain into a constant -- the value was built and never read,
        # so nothing about its layout could reach the checksum.
        if ty.kind == "u32" or depth > 96:
            return value if ty.kind == "u32" else Const(self.constant())
        # Only at the root: an `Unpack` is a statement, and it is hoisted to
        # the function body, so it cannot refer to anything bound inside a match
        # arm further down. Generating one there produced code that named an
        # arm's binding from outside the arm.
        if (ty.kind in ("struct", "tuple") and depth == 0
                and self.rng.random() < 0.5):
            # Take it apart with a pattern instead of projecting. Every field
            # is reached, which is what consumes a linear value, and most of
            # what it binds goes unread -- the case the corpus keeps tests for.
            binds, leaves = self.pattern(ty)
            self.pending.append(Unpack(binds, ty, value))
            name, part = self.rng.choice(leaves)
            return self.harvest(Var(name, part.spell(), 0, MASK32),
                                part, env, depth + 1)
        if ty.kind == "struct":
            name, inner = self.rng.choice(ty.fields)
            return self.harvest(Project(value, "field", name, inner), inner,
                                env, depth + 1)
        if ty.kind == "tuple":
            index = self.rng.randrange(len(ty.items))
            inner = ty.items[index]
            return self.harvest(Project(value, "tuple", index, inner), inner,
                                env, depth + 1)
        if ty.kind == "array":
            index = self.rng.randrange(ty.length)
            return self.harvest(Project(value, "index", index, ty.inner),
                                ty.inner, env, depth + 1)
        if ty.kind == "box":
            return self.harvest(Project(value, "unbox", 0, ty.inner), ty.inner,
                                env, depth + 1)
        if ty.kind == "generic":
            return self.harvest(Project(value, "generic", 0, ty.inner), ty.inner,
                                env, depth + 1)
        # An enum: one arm per variant, each reading its own payload.
        arms: List[Arm] = []
        for index, (vname, payload, record) in enumerate(ty.variants):
            binds = [self.fresh("p") for _ in payload]
            if payload:
                pick = self.rng.randrange(len(payload))
                inner_ty = payload[pick]
                bound = Var(binds[pick], inner_ty.spell(), 0, MASK32)
                body = self.harvest(bound, inner_ty, env, depth + 1)
            else:
                body = Const(self.constant())
            arms.append(Arm(Variant(vname, ["g{}".format(i) if record
                                            else str(i)
                                            for i in range(len(payload))],
                                    record),
                            binds, body, index=index))
        return Match(value, arms, enum_name=ty.name)

    # -- data ------------------------------------------------------------

    def shape(self, fns: Sequence[object], prog: Optional[Program] = None):
        """Builds a value of a nested type, then reads a number back out of it.

        A value is built once and harvested once: Rattle types are linear
        unless they derive `Drop`, and although everything here does, a `match`
        still consumes what it reads, so one value feeds one harvest.
        """
        if prog is None:
            return None
        budget = [max(4, self.cfg.type_depth * 4)]
        ty = self.random_type(self.cfg.type_depth, budget)
        prog.types.append(ty)

        name = self.fresh("shape")
        params = [Param(self.fresh("a"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        env: List[Var] = [Var(p.name, p.ty, p.lo, p.hi) for p in params]
        lets: List[Tuple[str, object]] = []

        holder = self.fresh("d")
        lets.append((holder, self.build_value(ty, env)))
        # `harvest` may decide to take a value apart with a pattern, which is a
        # statement rather than an expression, so it leaves them here.
        self.pending: List[object] = []
        harvested = self.harvest(Var(holder, ty.spell(), 0, MASK32), ty, env)
        lets.extend(self.pending)
        self.pending = []
        fresh = self.fresh("v")
        lets.append((fresh, harvested))
        env.append(Var(fresh, U32, 0, MASK32))
        result = self.wrapping_expr(env, must_use=fresh)
        return Shape(name=name, params=params, lets=lets, result=result)

    def count(self, fns: Sequence[object]) -> Count:
        bound = self.rng.choice([8, 16, 64, 256, 1000])
        index, acc = self.fresh("i"), self.fresh("acc")
        limit, seed = self.fresh("limit"), self.fresh("seed")
        env = [Var(acc, U32, 0, MASK32), Var(index, U32, 0, bound - 1)]
        step = self.wrapping_expr(env, must_use=acc)
        return Count(name=self.fresh("count"), index=index, acc=acc, limit=limit,
                     seed=seed, bound=bound, step=step)

    def plain_predicate(self, env: Sequence[Var]):
        """Kept for the filter schema; `expr` now guarantees this for every
        boolean, so this is just a name for the same thing."""
        return self.expr(BOOL, 2, env, ())

    def recurse(self, fns: Sequence[object]) -> Recurse:
        bound = self.rng.choice([2, 4, 6, 8])
        counter, carried = self.fresh("n"), self.fresh("acc")
        env = [Var(carried, U32, 0, MASK32), Var(counter, U32, 0, bound)]
        step = self.wrapping_expr(env, must_use=carried)
        return Recurse(name=self.fresh("rec"), counter=counter, carried=carried,
                       step=step, bound=bound)

    def floats(self, fns: Sequence[object], nan: Optional[bool] = None):
        """Float arithmetic, compared bit for bit against the twin.

        Two modes. In `f64` the generator keeps every value finite and every
        divisor nonzero, because an `f64` operator carries a NaN-freedom
        obligation that nothing here can discharge -- so that mode appears only
        where nothing has to be proved.

        In `MaybeNan<f64>` there is no such obligation ("`Simd` and `MaybeNan`
        have no goals about NaN"), so the restrictions go away and a NaN is
        generated on purpose: `sqrt` of a negative, `0.0 / 0.0`, `inf - inf`.
        That mode is free to appear in a crate that writes contracts.

        The oracle is exact either way -- Python's floats are IEEE doubles --
        but see `nan_bits` for the two things that stay unspecified.
        """
        from . import floats as f
        if nan is None:
            nan = self.rng.random() < self.cfg.maybe_nan
        # Only `MaybeNan` has a narrow width here: a plain `f32` would leave
        # the same NaN goals as `f64` and more rounding to argue about.
        width = (f.F32 if nan and self.rng.random() < self.cfg.single_precision
                 else f.F64)
        table = f.table(nan)
        name = self.fresh("float")
        params = [Param(self.fresh("a"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        live: List[f.FloatExpr] = []

        # A bare float literal only takes its type from the position it is in:
        # "a float literal with no suffix is a `MaybeNan` where one is
        # expected, as in `m * 2.0`, but not `2.0 * m`" (REFERENCE.md). So a
        # literal is allowed as the right-hand operand of a binary operator and
        # nowhere else -- never as a method receiver (`35.0.clamp(..)`), never
        # on the left (`25.0 * g`). In Rust the same positions are the ones
        # that produce "can't call method on ambiguous numeric type".
        def leaf(literals_ok: bool) -> "f.FloatExpr":
            if live and self.rng.random() < 0.5:
                return f.FloatExpr("local", name=self.rng.choice(live).name)
            if literals_ok and self.rng.random() < 0.2:
                # Zero is a literal worth having under `MaybeNan`: it is what
                # turns a division into `0.0 / 0.0`, which is a NaN.
                lowest = 0 if nan else 1
                return f.FloatExpr("literal",
                                   value=float(self.rng.randrange(lowest, 64)))
            return f.FloatExpr("from_arg", arg=self.rng.choice(params).name,
                               offset=self.rng.randrange(0 if nan else 1, 4))

        def build(depth: int, literals_ok: bool = False) -> "f.FloatExpr":
            if depth <= 0:
                return leaf(literals_ok)
            if nan and self.rng.random() < 0.08:
                # `clamp` needs its bounds in order, so they are literals. Its
                # receiver may not be one, so `literals_ok` is not passed down.
                lo = float(self.rng.randrange(-8, 4))
                return f.FloatExpr("clamp", args=[build(depth - 1)],
                                   lo=lo, hi=lo + self.rng.randrange(1, 12))
            op = self.rng.choice(list(table))
            arity = table[op][0]
            # Only the last operand of a 2-ary operator is an expected-type
            # position; a 1-ary operator's operand is its receiver.
            args = [build(depth - 1, literals_ok=(arity == 2 and i == 1))
                    for i in range(arity)]
            if op == "div_f":
                # Keep the divisor away from zero by construction. Under
                # `MaybeNan` the opposite is wanted, so `nan_div` is left be.
                args[1] = f.FloatExpr("from_arg",
                                      arg=self.rng.choice(params).name,
                                      offset=self.rng.randrange(1, 8))
            return f.FloatExpr("op", op=op, args=args)

        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(1, 4)):
            body = build(self.rng.randint(1, 3))
            fresh = self.fresh("g")
            lets.append((fresh, body))
            live.append(f.FloatExpr("local", name=fresh))
        result = build(self.rng.randint(1, 3))

        # A binding the result never reads cannot show a miscompilation: the
        # checksum sees only what the result depends on. Left alone, 55% of
        # these were dead, which is more than half the generated float code
        # testing nothing -- and it is also what made 170 of 220 deliberately
        # mutated float operators correctly unobservable.
        #
        # So every binding that nothing reads yet is folded into the result.
        # A local is legal in either operand position, unlike a literal, so
        # the shape built above is kept and only extended.
        def reads(expr, into):
            if expr.kind == "local":
                into.add(expr.name)
            for child in expr.args:
                reads(child, into)

        seen: set = set()
        reads(result, seen)
        for let_name, let_body in reversed(lets):
            if let_name in seen:
                reads(let_body, seen)
        # Not `div_f`: in `f64` mode a divisor has to be a drawn value with a
        # nonzero offset, and joining on a *local* would put a possibly-zero
        # one there -- which is exactly the NaN that mode exists to avoid.
        # `nan_div` is fine, since a NaN is the point there.
        joins = [op for op, (arity, _, _) in table.items()
                 if arity == 2 and op != "div_f"]
        for let_name, _ in lets:
            if let_name in seen:
                continue
            result = f.FloatExpr("op", op=self.rng.choice(joins),
                                 args=[result,
                                       f.FloatExpr("local", name=let_name)])
            seen.add(let_name)
        return f.Floats(name=name, params=params, lets=lets,
                        result=result, nan=nan, width=width)

    def bits(self, fns: Sequence[object]) -> Pure:
        with self._silently():
            return self._bits(fns)

    def _bits(self, fns: Sequence[object]) -> Pure:
        """Bit twiddling, with the operators that have no AnTT spelling.

        `isqrt`, `rotate_right`, `swap_bytes`, `count_zeros`, `leading_zeros`,
        `trailing_zeros`, `reverse_bits` and `wrapping_pow` are all `runtime`
        tier: the library documents what they compute but this project has no
        AnTT expression for it, so a function stating a spec cannot use them.
        `Config.active_tiers` therefore only offers them when the whole crate
        writes no contracts -- which meant every proved campaign had zero
        coverage of eight operators, `isqrt` among them. That is the operator
        in the one genuine miscompilation this project has found, so the gap
        was not a harmless one.

        A `bits` function is a `Pure` that claims nothing, so it can use them
        in a crate whose other functions do claim. Nothing is given up: the
        checksum still compares every result against the oracle, which is what
        catches a miscompilation. Only the proof is given up, and there was
        never a proof to give.
        """
        from . import ops as ops_mod
        name = self.fresh("bits")
        params = [Param(self.fresh("a"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        env: List[Var] = [Var(p.name, p.ty, p.lo, p.hi) for p in params]
        # The runtime tier plus whatever else is allowed, so a body is a mix
        # rather than eight exotic operators in a row.
        pool = [op for op in ops_mod.rows(tuple(self.cfg.tiers) + ("runtime",))
                if op.ret == U32 and all(t == U32 for t in op.params)
                and not op.obligation and self.allowed(op.name)]
        if not pool:
            return self.pure(fns)
        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(1, 4)):
            op = self.rng.choice(pool)
            built = self.try_op(op, 2, env, fns)
            if built is None:
                built = self.leaf(U32, env)
            fresh = self.fresh("b")
            lets.append((fresh, built))
            env.append(Var(fresh, built.ty, built.lo, built.hi,
                           getattr(built, "bit_derived", False)))
        op = self.rng.choice(pool)
        result = self.try_op(op, 2, env, fns) or self.leaf(U32, env)
        # Same rule as every other schema: anything the result never reads
        # cannot show a miscompilation, so it is folded in.
        for let_name, _ in lets:
            if _mentions(result, let_name):
                continue
            var = [v for v in env if v.name == let_name][0]
            try:
                result = Call("wrapping_add", [result, var])
            except ValueError:
                result = var
        return Pure(name=name, params=params, lets=lets, result=result,
                    kind="bits")

    def simd(self, fns: Sequence[object]):
        """Vector arithmetic, folded back to a scalar.

        A whole second instruction set, and an unclaimed one: "its operators
        need no proof: integers wrap, and a shift takes its amount modulo the
        width". The twin computes the same thing with arrays, lane by lane, so
        an agreement between them is a statement about the vectorisation.
        """
        from . import simd as sd
        lanes = self.rng.choice(sd.LANE_COUNTS)
        name = self.fresh("vec")
        params = [Param(self.fresh("p"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        live: List[str] = []

        def leaf() -> "sd.SimdExpr":
            if live and self.rng.random() < 0.45:
                return sd.SimdExpr("local", name=self.rng.choice(live))
            if self.rng.random() < 0.3:
                return sd.SimdExpr("lanes",
                                   values=[self.constant() for _ in range(lanes)])
            return sd.SimdExpr("splat", arg=self.rng.choice(params).name)

        def build(depth: int) -> "sd.SimdExpr":
            if depth <= 0:
                return leaf()
            op = self.rng.choice(list(sd.OPS))
            arity = sd.OPS[op][0]
            args = [build(depth - 1) for _ in range(arity)]
            if arity == 2 and repr(args[0]) == repr(args[1]):
                for _ in range(3):
                    args[1] = build(depth - 1)
                    if repr(args[0]) != repr(args[1]):
                        break
            return sd.SimdExpr("op", op=op, args=args)

        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(1, 3)):
            body = build(self.rng.randint(1, 3))
            fresh = self.fresh("v")
            lets.append((fresh, body))
            live.append(fresh)
        result = build(self.rng.randint(1, 3))
        seen: set = set()

        def reads(expr, into):
            if expr.kind == "local":
                into.add(expr.name)
            for child in expr.args:
                reads(child, into)

        reads(result, seen)
        for let_name, body in reversed(lets):
            if let_name in seen:
                reads(body, seen)
        for let_name, _ in lets:
            if let_name in seen:
                continue
            result = sd.SimdExpr("op", op="vxor",
                                 args=[result, sd.SimdExpr("local", name=let_name)])
            seen.add(let_name)
        return sd.Simd(name=name, params=params, lets=lets, result=result,
                       lanes=lanes)

    def narrow(self, fns: Sequence[object]):
        """`u8`/`u16` arithmetic, widened to `u32` for the checksum.

        The parameters are already narrow on purpose: a `u32` argument would
        need `as u8` to get here and a narrowing cast has to prove the value
        fits, while a narrow parameter has nothing to prove. Every operation
        wraps, so this states no spec and may sit beside ones that do.
        """
        from . import narrow as nw
        width = nw.WIDTHS and self.rng.choice(sorted(nw.WIDTHS))
        name = self.fresh("narrow")
        # `u32` parameters, narrowed inside. Narrow parameters meant the
        # function could not be called from an ordinary expression, and the
        # widening `as u32` on the way out still raised `goal cast-result`
        # under contracts -- most of campaign 14's proof noise. Taking `u32`
        # and casting makes it callable and puts the narrowing cast itself
        # under test, which a probe shows is accepted where nothing is proved.
        params = [Param(self.fresh("n"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        live: List[str] = []
        ops = ([o for o in nw.OPS
                if nw.OPS[o][1] is not None and o not in nw._WIDTH_OPS]
               + list(nw._AMOUNT_OPS) + list(nw._WIDTH_OPS))
        if nw.is_signed(width):
            # `abs_diff` changes type and `midpoint` changes rounding at a
            # signed width; neither is modelled exactly here, so neither is
            # generated there.
            ops = [o for o in ops if o not in nw._UNSIGNED_ONLY]

        # One parameter is favoured, so that it is cast again and again within
        # the function rather than the casts being spread evenly. Both reduced
        # cases of the confirmed defect have that shape -- `(n3 as u16)` occurs
        # five times in one of them -- and it is the shape that matters: the
        # fault is a register holding a narrow value that was never truncated,
        # which needs the same source read repeatedly, not a single cast.
        favoured = self.rng.choice(params).name

        def leaf(literals_ok: bool) -> "nw.NarrowExpr":
            if live and self.rng.random() < 0.45:
                return nw.NarrowExpr("local", name=self.rng.choice(live))
            if literals_ok and self.rng.random() < 0.25:
                # A signed literal stays in the non-negative half: `200i8` is
                # out of range, and writing the negative half would need a
                # spelling this project has not confirmed.
                top = ((1 << (nw.WIDTHS[width] - 1)) if nw.is_signed(width)
                       else nw.mask_of(width) + 1)
                return nw.NarrowExpr("literal", value=self.rng.randrange(top))
            if self.rng.random() < 0.6:
                return nw.NarrowExpr("from_arg", arg=favoured)
            return nw.NarrowExpr("from_arg", arg=self.rng.choice(params).name)

        other = [w for w in sorted(nw.WIDTHS) if w != width]

        def build(depth: int, literals_ok: bool = False) -> "nw.NarrowExpr":
            if depth <= 0:
                return leaf(literals_ok)
            if other and self.rng.random() < 0.15:
                # Pass through the other narrow width and back, which puts a
                # second truncation boundary inside the expression. One
                # boundary per function was the thinnest version of the shape
                # the confirmed defect needs.
                return nw.NarrowExpr("recast", via=self.rng.choice(other),
                                     args=[build(depth - 1, literals_ok)])
            op = self.rng.choice(ops)
            if op in nw._WIDTH_OPS:
                return nw.NarrowExpr("op", op=op, args=[build(depth - 1)])
            if op in nw._AMOUNT_OPS:
                # The amount is taken modulo the width, so values past it are
                # worth generating: that reduction is part of the semantics.
                return nw.NarrowExpr("op", op=op, args=[build(depth - 1)],
                                     amount=self.rng.randrange(0, 40))
            arity = nw.OPS[op][0]
            args = [build(depth - 1, literals_ok=(arity == 2 and i == 1))
                    for i in range(arity)]
            if arity == 2 and repr(args[0]) == repr(args[1]):
                for _ in range(3):
                    args[1] = build(depth - 1, literals_ok=True)
                    if repr(args[0]) != repr(args[1]):
                        break
            return nw.NarrowExpr("op", op=op, args=args)

        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(1, 4)):
            body = build(self.rng.randint(1, 3))
            fresh = self.fresh("m")
            lets.append((fresh, body))
            live.append(fresh)
        result = build(self.rng.randint(1, 3))
        seen: set = set()

        def reads(expr, into):
            if expr.kind == "local":
                into.add(expr.name)
            for child in expr.args:
                reads(child, into)

        reads(result, seen)
        for let_name, body in reversed(lets):
            if let_name in seen:
                reads(body, seen)
        for let_name, _ in lets:
            if let_name in seen:
                continue
            result = nw.NarrowExpr("op", op="nxor",
                                   args=[result, nw.NarrowExpr("local", name=let_name)])
            seen.add(let_name)
        return nw.Narrow(name=name, params=params, lets=lets, result=result,
                         width=width)

    def wide(self, fns: Sequence[object]):
        """`u32` arguments widened to `u64`, mixed, returned as `u64`.

        Every operation wraps or is a widening, so nothing here leaves a proof
        obligation and the function states no spec -- which is what lets it sit
        in a crate that writes contracts.
        """
        from . import wide as w
        ops = w.table(self.cfg.wide_guessed)
        name = self.fresh("wide")
        params = [Param(self.fresh("a"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        live: List[str] = []

        def leaf(literals_ok: bool) -> "w.WideExpr":
            if live and self.rng.random() < 0.45:
                return w.WideExpr("local", name=self.rng.choice(live))
            if literals_ok and self.rng.random() < 0.25:
                return w.WideExpr("literal", value=self.rng.getrandbits(64))
            return w.WideExpr("from_arg", arg=self.rng.choice(params).name)

        def build(depth: int, literals_ok: bool = False) -> "w.WideExpr":
            if depth <= 0:
                return leaf(literals_ok)
            op = self.rng.choice(list(ops))
            arity = ops[op][0]
            # `wrapping_mul` is a method, so its first operand is the receiver
            # and a bare literal cannot sit there. The right-hand side is the
            # one position that takes one.
            args = [build(depth - 1, literals_ok=(i == arity - 1 and arity == 2))
                    for i in range(arity)]
            if (arity == 2 and repr(args[0]) == repr(args[1])):
                # `(a as u64) ^ (a as u64)` is zero for every input, and
                # `x & x` is `x`: the operator stops saying anything.
                for _ in range(3):
                    args[1] = build(depth - 1, literals_ok=True)
                    if repr(args[0]) != repr(args[1]):
                        break
                else:
                    args[1] = w.WideExpr("literal",
                                         value=self.rng.getrandbits(64))
            return w.WideExpr("op", op=op, args=args)

        lets: List[Tuple[str, object]] = []
        for _ in range(self.rng.randint(1, 4)):
            body = build(self.rng.randint(1, 3))
            fresh = self.fresh("w")
            lets.append((fresh, body))
            live.append(fresh)
        result = build(self.rng.randint(1, 3))

        # Same rule as everywhere else: a binding the result never reads cannot
        # show a miscompilation, so anything unread is folded in. `wxor` is the
        # join -- confirmed, and it cannot collapse the way an `and` or an `or`
        # with a repeated operand would.
        seen: set = set()

        def reads(expr, into):
            if expr.kind == "local":
                into.add(expr.name)
            for child in expr.args:
                reads(child, into)

        reads(result, seen)
        for let_name, body in reversed(lets):
            if let_name in seen:
                reads(body, seen)
        for let_name, _ in lets:
            if let_name in seen:
                continue
            result = w.WideExpr("op", op="wxor",
                                args=[result, w.WideExpr("local", name=let_name)])
            seen.add(let_name)
        return w.Wide(name=name, params=params, lets=lets, result=result)

    def mutate(self, fns: Sequence[object]) -> Mutate:
        pointer, value, extra = self.fresh("p"), self.fresh("old"), self.fresh("by")
        env = [Var(value, U32, 0, MASK32), Var(extra, U32, 0, MASK32)]
        step = self.wrapping_expr(env, must_use=value)
        return Mutate(name=self.fresh("bump"), pointer=pointer, value=value,
                      extra=extra, step=step)

    # Operators that are library calls rather than arithmetic. Inside a
    # filter's predicate each one puts a callee `ensures` under the spec's
    # `cond`, and relating the two is a step the tactic does not take -- the
    # goal `loop-x1-preserved` stays open on `count_ones(x) < x % 8799` while
    # the same schema closes fine on `x < 1000`. They stay in the emitted
    # values, where nothing has to reason under a `cond`.
    _CALLS_A_CALLEE = ("count_ones", "isqrt", "leading_zeros", "trailing_zeros",
                       "count_zeros", "swap_bytes", "reverse_bits",
                       "rotate_left", "rotate_right", "wrapping_pow")

    def generic(self, fns: Sequence[object]):
        """Thread a u32 computation through generic helpers; see generic.py.

        Front-end coverage put generic function definitions at 0%. Generics are
        where specialization and inference happen and where the documented
        "runs at another type" bugs live.
        """
        from . import generic as gn
        ops = list(gn._OPS)
        steps = [(self.rng.choice(ops), self.rng.randint(0, MASK32),
                  self.rng.choice(["direct", "thread", "first"]))
                 for _ in range(self.rng.randint(2, 6))]
        return gn.Generic(name=self.fresh("gen"),
                          seed=self.rng.randint(0, MASK32), steps=steps)

    def infer(self, fns: Sequence[object]):
        """A width-inferred let-chain; the oracle knows the width, the source
        does not state it until the final pin. See `infer.py`."""
        from . import infer as inf
        width = self.rng.choice(sorted(inf.WIDTHS))
        m = inf.mask(width)
        seed = self.rng.randint(0, m)
        ops = list(inf._OPS)
        steps = [(self.rng.choice(ops), self.rng.randint(0, m))
                 for _ in range(self.rng.randint(2, 6))]
        return inf.Infer(name=self.fresh("infer"), width=width,
                         seed=seed, steps=steps)

    def traits(self, fns: Sequence[object]):
        """A trait, two or three impls, and a call dispatched through `dyn`.

        The construct census found `trait`, `impl .. for` and `dyn` at zero
        here against 787, 1171 and 363 in Rattle's own corpus, and
        `devirtualize.rt` only runs where a `dyn`'s table or a function pointer
        is in play -- so that pass had never seen a generated program.

        Which impl is boxed depends on a parameter, never a constant: a
        constant would let the optimiser choose the body at compile time, the
        vtable would never be built, and the schema would test nothing.
        """
        from . import traits as tr
        count = self.rng.randint(2, 3)
        params = [Param(self.fresh("p"), U32, 0, MASK32)
                  for _ in range(self.rng.randint(1, 3))]
        konst_name = self.fresh("K").upper()
        impls = []
        for _ in range(count):
            fields = [self.fresh("g") for _ in range(self.rng.randint(1, 2))]
            # `Self::K` is an ordinary readable value in the body, so the
            # existing expression builder reaches it with no special case.
            env = [Var("self." + f, U32, 0, MASK32) for f in fields]
            env.append(Var("Self::" + konst_name, U32, 0, MASK32))
            lets = []
            for _ in range(self.rng.randint(0, 2)):
                name = self.fresh("t")
                lets.append((name, self.wrapping_expr(env)))
                env = env + [Var(name, U32, 0, MASK32)]
            impls.append(tr.Impl(struct=self.fresh("Shp").capitalize(),
                                 fields=fields, lets=lets,
                                 result=self.wrapping_expr(env),
                                 konst=self.constant()))
        return tr.Dispatch(name=self.fresh("dyncall"), params=params,
                           trait=self.fresh("Tr").capitalize(),
                           method=self.fresh("m"), constant=konst_name,
                           impls=impls)

    def filter(self, fns: Sequence[object]) -> Filter:
        item = self.fresh("x")
        env = [Var(item, U32, 0, MASK32)]
        keep = self.plain_predicate(env)
        # The emitted value sits under the same `cond` in the spec as the
        # predicate does, so a library call is no more welcome here.
        for _ in range(10):
            emit = self.wrapping_expr(env, must_use=item)
            if not _mentions_op(emit, self._CALLS_A_CALLEE):
                break
        else:
            emit = Call("wrapping_add", [Var(item, U32, 0, MASK32),
                                         Const(self.constant())])
        return Filter(name=self.fresh("keep"), item=item, keep=keep, emit=emit)

    # -- whole programs ---------------------------------------------------

    def program(self) -> Program:
        crate = "rsmith_{:08x}".format(self.seed & MASK32)
        prog = Program(seed=self.seed, crate=crate,
                       tiers=tuple(self.cfg.active_tiers),
                       contracts=self.cfg.contracts)
        # Shared state only where there are no contracts: a static's value is
        # not something a generated clause can talk about.
        if not self.cfg.contracts and self.cfg.globals_count[1] > 0:
            self.globals = ["G{}".format(i) for i in
                            range(self.rng.randint(*self.cfg.globals_count))]
            prog.globals = list(self.globals)
        schemas = {"pure": self.pure, "fold": self.fold, "filter": self.filter,
                   "signed": self.signed, "mutate": self.mutate,
                   "count": self.count, "relate": self.relate,
                   "shape": self.shape, "flow": self.flow,
                   "floats": self.floats, "recurse": self.recurse,
                   "wide": self.wide, "bits": self.bits,
                   "narrow": self.narrow, "simd": self.simd,
                   "traits": self.traits, "infer": self.infer,
                   "generic": self.generic}
        # A struct or an enum has no AnTT spelling here, so data-shaped
        # functions only appear in a crate that writes no contracts.
        # A struct, an enum or a mutable local has no AnTT spelling here, so
        # those schemas only appear in a crate that writes no contracts.
        # A recursive function needs a measure in total code; without
        # contracts nothing has to be proved.
        # Only `recurse` really needs a contract-free crate: it states a spec
        # (see `antt.states_a_spec`) and a recursive function in total code
        # needs a measure for it.
        #
        # `flow` and `shape` were in here on the grounds that a mutable local,
        # a struct or an enum "has no AnTT spelling" -- but neither states a
        # spec, so nothing ever asks for one, exactly as with `MaybeNan`. The
        # gate was costing the thing this generator was weakest at: `flow` is
        # the only schema with nested control flow, and while it was excluded
        # from every proved campaign the emitted programs were flat. Measured
        # over 600 seeds, 159 lines out of 26,000 reached an indent depth of 3
        # and none went deeper.
        # `narrow` joins `recurse` here: both the narrowing cast in and the
        # widening cast out raise a goal under contracts, and neither is
        # something this generator can discharge.
        no_contract_only = {"recurse", "narrow", "traits", "infer", "generic"}
        # `floats` is in that set only in its `f64` mode. A `MaybeNan` one
        # raises no goal, so it is allowed alongside contracts.
        usable = [s for s in self.cfg.schemas if s in schemas
                  and (s != "narrow" or self.cfg.narrow_widths)
                  and (s != "simd" or self.cfg.simd_lanes)
                  and (s not in no_contract_only
                       or not self.cfg.contracts)] or ["pure"]
        for _ in range(self.rng.randint(*self.cfg.functions)):
            which = self.rng.choice(usable)
            if which == "shape":
                built = self.shape(prog.functions, prog)
            elif which == "floats" and self.cfg.contracts:
                built = self.floats(prog.functions, nan=True)
            else:
                built = schemas[which](prog.functions)
            if built is None:  # `relate` gives up when it has nothing true to say
                built = self.pure(prog.functions)
            prog.functions.append(built)
        for _ in range(self.rng.randint(*self.cfg.calls)):
            prog.calls.append(self.call_site(prog))
        prog.notes = list(self.notes)
        return prog

    def call_site(self, prog: Program) -> CallSite:
        fn = self.rng.choice(prog.functions)
        # Inverted, as the note this replaces had been asking for. Four schemas
        # in a row -- `wide`, `narrow`, `simd`, and now `traits` -- were each
        # handed a *slice* by the fallthrough until their name was added to an
        # `isinstance` list of everything that "takes its declared parameters".
        # That is the common case, so it is now the fallthrough, and only the
        # genuinely unusual signatures are named. A new schema whose function
        # takes `u32` parameters needs no change here at all.
        if isinstance(fn, Recurse):
            return CallSite(fn.name, [self.rng.randrange(fn.bound + 1),
                                      self.constant()])
        if isinstance(fn, Count):
            return CallSite(fn.name, [self.rng.randrange(fn.bound), self.constant()])
        if isinstance(fn, Mutate):
            return CallSite(fn.name, [self.constant(), self.constant()])
        if isinstance(fn, (Fold, Filter)):
            items = [self.constant()
                     for _ in range(self.rng.randint(*self.cfg.slice_len))]
            return CallSite(fn.name, [items, self.constant()]
                            if isinstance(fn, Fold) else [items])
        if getattr(fn, "kind", "") in ("infer", "generic"):
            return CallSite(fn.name, [])   # takes no arguments
        args: List[object] = []
        for p in fn.params:
            args.append(self.constant_of(p.ty, p.lo, p.hi)
                        if p.ty == I32 else self.constant(p.lo, p.hi))
        return CallSite(fn.name, args)


def _mentions_op(expr, names: Sequence[str]) -> bool:
    if isinstance(expr, Call) and expr.op in names:
        return True
    return any(_mentions_op(child, names) for child in expr.children())


def claims_for(result, params) -> List[Claim]:
    """Everything true about this result that a clause is allowed to say.

    A clause sees the parameters and `result`, never a let-bound local, so a
    fact about an invisible operand is dropped rather than written down. Lives
    here rather than on the generator because reduction and mutation have to
    recompute it after they change an expression.
    """
    claims: List[Claim] = []
    # A bound reached through a bit operation is true but unprovable from the
    # facts the tactic has, so it is left out of the contract. The operator
    # relations below are still fair game: those come with their own `ensures`.
    if getattr(result, "bit_derived", False):
        bounded = False
    else:
        bounded = True
    if bounded and result.lo > 0:
        claims.append(Claim("{} ≤ result".format(result.lo),
                            "result >= {}".format(result.lo),
                            "from the interval analysis"))
    if bounded and result.hi < MASK32:
        claims.append(Claim("result ≤ {}".format(result.hi),
                            "result <= {}".format(result.hi),
                            "from the interval analysis"))
    if isinstance(result, Call):
        op = OPS[result.op]
        names = {p.name for p in params}
        hidden = "\u22a5"  # stands for an operand no clause can name
        spellings = []
        for arg in result.args:
            if isinstance(arg, Var) and arg.name in names:
                spellings.append(arg.name)
            elif isinstance(arg, Const):
                spellings.append(str(arg.value))
            else:
                spellings.append(hidden)
        if op.facts:
            for claim in op.facts(*spellings):
                if hidden not in claim.antt and hidden not in claim.rust:
                    claims.append(claim)
    seen, unique = set(), []
    for claim in claims:
        if claim.antt not in seen:
            seen.add(claim.antt)
            unique.append(claim)
    return unique


def _mentions(expr, name: str) -> bool:
    if isinstance(expr, Var):
        return expr.name == name
    return any(_mentions(child, name) for child in expr.children())


def generate(seed: int, config: Optional[Config] = None,
             swarm: bool = False, data: Optional[bytes] = None) -> Program:
    """The program for a seed. With `swarm`, the seed also picks the features.

    With `data`, every choice is read from those bytes instead -- the shape a
    coverage-guided mutator needs. See `bytes.ByteRng` for why that reaches
    programs a seed never will.
    """
    config = config or Config()
    notes: List[str] = []
    if swarm:
        config, note = config.swarm(random.Random(seed ^ 0x53414D))
        notes.append(note)
    generator = Generator(seed, config, data=data)
    generator.notes.extend(notes)
    return generator.program()


def generate_from_bytes(data: bytes, config: Optional[Config] = None,
                        swarm: bool = False, tail_seed: int = 0) -> Program:
    """The program those bytes describe. Short or empty input is fine."""
    return generate(tail_seed, config, swarm=swarm, data=data)
