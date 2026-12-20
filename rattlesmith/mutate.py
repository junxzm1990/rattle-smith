"""The soundness oracle: programs that must NOT verify.

Any fuzzer that only checks "does it build" has a silent failure mode -- a
harness that reports success for everything looks exactly like a flawless
compiler. So every batch also contains programs that the compiler is required
to reject. Three come from mutating a verified program (the code, the spec, or
the invariant), and two are fixed canaries that no sound prover may ever
accept. If a canary passes, the bug is in us; if a mutant passes, the bug is in
the prover.

Equivalent mutants are the classic trap: changing `x | x` to `x & x` changes
nothing, so the compiler is right to accept it. We can rule that out exactly,
because the oracle can evaluate both programs -- a mutant is only reported if
it actually computes something different.
"""

from __future__ import annotations

import copy
import random
from dataclasses import dataclass
from typing import List, Optional, Sequence

from . import ops as ops_mod
from .ir import (Call, Const, Count, Expr, Filter, Fold, Mutate, Program,
                 Pure, Recurse, Relate, Shape, checksum, eval_fn)
from .ops import BOOL, Claim, MASK32, OPS, U32


@dataclass
class Mutant:
    kind: str
    description: str
    code: Program
    spec: Program
    # Extra Rattle source appended to the crate, for the canaries.
    extra_rt: str = ""
    weak_invariants: bool = False
    # Replaces every loop measure with a constant, which cannot decrease.
    stall_measure: bool = False

    @property
    def expectation(self) -> str:
        return "reject"


# Schemas whose contract is *derived from the code* (`Relate`) or absent
# entirely (`Shape`, `Flow`). Perturbing one of those is not a mutation:
# `code_shift` recomputes the bound to match the new code, and `spec_shift`
# changes a specs/ file that never mentioned the function. Both then compile,
# correctly, and were reported as unsoundness. The relational soundness axis is
# `claim_shift`, which contradicts a bound outright.
def _states_its_spec(fn) -> bool:
    from .antt import states_a_spec
    return states_a_spec(fn)


def _nodes(prog: Program) -> List[Call]:
    found: List[Call] = []

    def walk(expr: Expr) -> None:
        if isinstance(expr, Call):
            found.append(expr)
        for child in expr.children():
            walk(child)

    for fn in prog.functions:
        if not _states_its_spec(fn):
            continue
        if isinstance(fn, Pure):
            from .shapes import step_expr
            for step in fn.lets:
                walk(step_expr(step))
            walk(fn.result)
        elif isinstance(fn, (Fold, Mutate, Count, Recurse)):
            walk(fn.step)
        elif isinstance(fn, Filter):
            walk(fn.keep)
            walk(fn.emit)
    return found


def _perturb(prog: Program, rng: random.Random) -> Optional[Program]:
    """One small, type-correct, interval-safe change somewhere in the program."""
    for _ in range(40):
        clone = copy.deepcopy(prog)
        targets = _nodes(clone)
        if not targets:
            return None
        node = rng.choice(targets)
        if rng.random() < 0.5:
            swaps = [op for op in ops_mod.rows(prog.tiers)
                     if op.ret == OPS[node.op].ret
                     and tuple(op.params) == tuple(OPS[node.op].params)
                     and tuple(op.const_args) == tuple(OPS[node.op].const_args)
                     and op.name != node.op]
            if not swaps:
                continue
            node.op = rng.choice(swaps).name
        else:
            consts = [a for a in node.args if isinstance(a, Const) and a.ty == U32]
            if not consts:
                continue
            target = rng.choice(consts)
            delta = rng.choice([1, -1, 2])
            op = OPS[node.op]
            position = node.args.index(target)
            lo, hi = op.const_range.get(position, (0, MASK32))
            value = target.value + delta
            if not (lo <= value <= hi):
                continue
            target.value = value
            target.__post_init__()
        try:
            _refresh(clone)
        except ValueError:
            continue  # the change broke the interval analysis; try another
        try:
            checksum(clone)
        except Exception:
            # "interval-safe" in the docstring was a claim about static ranges,
            # and the swap list filters only by type signature -- so it may put
            # `add_exact` where `wrapping_add` stood, an operator the generator
            # itself refuses when contracts are off because it carries a
            # no-overflow obligation. The interval analysis then passes on
            # ranges that the values actually reached do not respect, and the
            # oracle raises `OverflowError('int too big to convert')` several
            # steps later, in `swap_bytes`, which is merely where the
            # out-of-range value happened to land.
            #
            # Checking evaluability here makes the docstring true and covers
            # the constant-perturbing branch as well, which has the same hazard.
            continue
        return clone
    return None


def _refresh(prog: Program) -> None:
    """Recomputes intervals bottom-up, rejecting a now-unsafe exact operator."""

    def walk(expr: Expr) -> None:
        for child in expr.children():
            walk(child)
        if isinstance(expr, Call):
            expr.__post_init__()

    for fn in prog.functions:
        if isinstance(fn, (Pure, Relate, Shape)):
            from .shapes import step_expr
            for step in fn.lets:
                walk(step_expr(step))
            walk(fn.result)
            if isinstance(fn, Relate):
                # The claims are derived from the intervals, so a changed
                # expression means they have to be derived again.
                from .gen import claims_for
                fn.claims = claims_for(fn.result, fn.params)
        elif isinstance(fn, (Fold, Mutate, Count)):
            walk(fn.step)
        elif isinstance(fn, Filter):
            walk(fn.keep)
            walk(fn.emit)


# Values worth trying first, and then a fixed pseudo-random tail. The inputs do
# not come from the caller's generator: whether a mutant differs decides whether
# an accepted mutant gets reported as unsoundness, and that verdict has to be
# the same every time anyone asks.
_CORNERS = (0, 1, 2, 3, 255, 256, 65535, 1 << 31, MASK32 - 1, MASK32)


def _inputs(fn, rng: random.Random) -> List[object]:
    def number(param=None):
        if rng.random() < 0.5:
            value = rng.choice(_CORNERS)
        else:
            value = rng.getrandbits(32)
        if param is not None:
            return max(param.lo, min(param.hi, value))
        return value

    # Listed by what their signature actually is, rather than by schema: these
    # are the ones that do *not* simply take their `params`.
    if isinstance(fn, Count):
        return [rng.randrange(max(fn.bound, 1)), number()]
    if isinstance(fn, Mutate):
        return [number(), number()]
    if isinstance(fn, Fold):
        return [[number() for _ in range(rng.randrange(5))], number()]
    if isinstance(fn, Filter):
        return [[number() for _ in range(rng.randrange(5))]]
    from .ir import Recurse as _Recurse
    if isinstance(fn, _Recurse):
        return [rng.randrange(fn.bound + 1), number()]
    # Everything else takes its declared parameters, which is the default on
    # purpose. The old version listed the schemas that did, and so a new one
    # fell through to the slice case and was handed an argument it could not
    # take: first `Floats`, then `Wide`. The resulting `TypeError` was read as
    # "the two programs differ" and filed soundness bugs against a prover that
    # had done nothing wrong. A default that is right for a schema nobody has
    # written yet is worth more than a list that has to be remembered.
    return [number(p) for p in fn.params]


def _differs(left: Program, right: Program, _rng: random.Random = None) -> bool:
    """True when the two programs provably disagree somewhere.

    Deterministic by construction: the same pair of programs always gets the
    same answer, whatever the caller's generator has been up to.

    "Provably" is the operative word. A mutant is only a test of soundness if
    it really does contradict what it claims; if it happens to be equivalent to
    the original, a compiler that accepts it is right to. So anything short of
    a demonstrated difference answers False.

    That includes an evaluation that throws. It used to answer True, on the
    reasoning that a program which cannot be evaluated must have changed --
    but an exception here is a fault in *this* oracle, not evidence about the
    two programs, and reading it as a difference filed two `UNSOUND` findings
    against a prover that had correctly accepted two equivalent programs. One
    was `(x <= x) || .. || ((x < x) && (x <= x))` with `&&` flipped to `||`,
    which cannot matter because the first disjunct is already true; the other
    swapped `bit_or` for `max` on an operand that is always zero, where the two
    agree. Both were the oracle failing to build arguments for a float
    function, nothing more.
    """
    try:
        if checksum(left) != checksum(right):
            return True
    except Exception:
        # The same policy as the loop below, which this line predates. A
        # mutant can put 0 where `div_k` requires a nonzero divisor, and
        # `checksum` then raises ZeroDivisionError. That is this oracle
        # failing, not evidence about the two programs.
        #
        # It escaped as far as the campaign, which filed it as a **generator**
        # bug -- the generator never emits a zero divisor, so the label sent
        # the search to the one place the fault could not be.
        _UNEVALUATED.add("checksum")
    left_fns = {fn.name: fn for fn in left.functions}
    right_fns = {fn.name: fn for fn in right.functions}
    for name, fn in left_fns.items():
        rng = random.Random(0x0D1FF)
        for _ in range(256):
            args = _inputs(fn, rng)
            try:
                if not _agree(fn, eval_fn(fn, args, left_fns),
                              eval_fn(right_fns[name], args, right_fns)):
                    return True
            except Exception:
                _UNEVALUATED.add("{}:{}".format(type(fn).__name__, name))
                break           # this function cannot settle it; try the next
    return False


def _agree(fn, a, b) -> bool:
    """Whether two results of `fn` are the same answer.

    `==` is not that test for a float, because `NaN != NaN`. A function that
    returns a NaN therefore reads as differing from *itself*, and since
    `MaybeNan` code reaches a NaN on purpose, that is not rare: it filed two
    more `UNSOUND` findings, where `float13` "differed" on 256 of 256 inputs
    between two programs whose float code was byte for byte identical. The
    mutation was in an unrelated integer function whose result is always zero.

    Comparing the canonical bits is the same thing the checksum does, and it
    answers the question actually being asked: would the two programs print
    the same line?
    """
    from .floats import Floats as _Floats, nan_bits
    if isinstance(fn, _Floats):
        return nan_bits(a, fn.width) == nan_bits(b, fn.width)
    return a == b


# Functions the difference check could not evaluate. Empty is the expectation;
# anything in here is a gap in `_inputs` or `eval_fn`, and it silently weakens
# every mutant drawn from that program, so `rsmith` reports it.
_UNEVALUATED: set = set()


def unevaluated() -> List[str]:
    return sorted(_UNEVALUATED)


def _contradict(prog: Program, rng: random.Random) -> Optional[Program]:
    """Replaces one relational claim with one that cannot hold.

    An off-by-one on a bound is not good enough: an interval need not be tight,
    so `result ≤ hi - 1` may well still be true and the compiler would be right
    to accept it. Contradicting the *opposite* bound is safe -- `result ≤ lo - 1`
    is unsatisfiable for every input, because `lo ≤ result` always holds.
    """
    relates = [index for index, fn in enumerate(prog.functions)
               if isinstance(fn, Relate)]
    if not relates:
        return None
    clone = copy.deepcopy(prog)
    fn = clone.functions[rng.choice(relates)]
    low, high = fn.result.lo, fn.result.hi
    if low > 0:
        claim = Claim("result ≤ {}".format(low - 1), "result <= {}".format(low - 1),
                      "false: the result is never below {}".format(low))
    elif high < MASK32:
        claim = Claim("{} ≤ result".format(high + 1), "result >= {}".format(high + 1),
                      "false: the result never exceeds {}".format(high))
    else:
        return None
    fn.claims = list(fn.claims) + [claim]
    return clone


# `0 ≡ 1` looks like the obvious false claim and is not usable: the compiler
# rejects it as a *type* error, because the numeral's type is undetermined
# ("it depends on ?0, the implicit argument {A} of `◌≡◌`"), so it never reaches
# the prover and proves nothing about soundness. Relating `result` to a
# parameter fixes the type and stays false for every input.
FALSE_ENSURES = '''
#[total]
pub fn canary_false(a: u32) -> u32
    ensures { result ≡ a + 1 }
{
    a
}
'''

UNPROVABLE_TOTAL = '''
#[total]
pub fn canary_overflow(a: u32, b: u32) -> u32
    ensures { result ≡ a + b }
{
    a + b
}
'''


def _drop_a_requires(prog: Program, rng: random.Random) -> Optional[Program]:
    """Removes a `requires` the body actually leans on.

    Attacks the proof machinery rather than the arithmetic: the code is
    untouched and still correct, but without the assumption its overflow
    obligation no longer follows, so a sound prover must refuse it.

    "Actually leans on" is checked, not assumed -- widening the parameter and
    re-running the interval analysis has to make some operator unsafe. A bound
    nothing depended on would be a weaker contract that still proves, and the
    compiler would be right to accept it.
    """
    bounded = [(index, position)
               for index, fn in enumerate(prog.functions)
               if isinstance(fn, (Pure, Relate))
               for position, p in enumerate(fn.params) if p.bound is not None]
    rng.shuffle(bounded)
    for index, position in bounded:
        clone = copy.deepcopy(prog)
        param = clone.functions[index].params[position]
        name = param.name
        param.bound, param.lo, param.hi = None, 0, MASK32
        # The `Var` nodes in the body carry their own copy of the parameter's
        # range, so widening the parameter alone changes nothing and the
        # analysis happily re-approves everything. Widening those too is what
        # makes this check mean something.
        _widen(clone.functions[index], name)
        try:
            _refresh(clone)
        except ValueError:
            # Widening it broke the analysis, so the bound was load-bearing:
            # exactly the mutant we want. Rebuild from the original, changing
            # only the contract.
            fresh = copy.deepcopy(prog)
            fresh.functions[index].params[position].bound = None
            return fresh
    return None


def _widen(fn, name: str) -> None:
    """Opens every `Var` of this name in a function back to the full range."""
    from .ir import Var
    from .shapes import step_expr

    def walk(expr) -> None:
        if isinstance(expr, Var) and expr.name == name:
            expr.lo, expr.hi = 0, MASK32
        for child in expr.children():
            walk(child)

    for step in getattr(fn, "lets", ()):
        walk(step_expr(step))
    if getattr(fn, "result", None) is not None:
        walk(fn.result)


def _stall_a_measure(prog: Program) -> bool:
    """Whether this program has a loop measure to replace with a constant."""
    return any(isinstance(fn, Count) for fn in prog.functions)


def mutants(prog: Program, rng: random.Random, limit: int = 3) -> List[Mutant]:
    """Mutants and canaries for one program, all of which must be rejected."""
    out: List[Mutant] = []

    changed = _perturb(prog, rng)
    if changed is not None and _differs(prog, changed):
        # The code is right and the claim is wrong.
        out.append(Mutant("spec_shift",
                          "the specification no longer matches the code",
                          code=prog, spec=changed))
        # The claim is right and the code is wrong.
        out.append(Mutant("code_shift",
                          "the code no longer matches the specification",
                          code=changed, spec=prog))

    dropped = _drop_a_requires(prog, rng)
    if dropped is not None:
        out.append(Mutant("weak_requires",
                          "a `requires` the body leans on, removed",
                          code=dropped, spec=prog))

    if _stall_a_measure(prog):
        out.append(Mutant("stalled_measure",
                          "a loop measure that cannot decrease",
                          code=prog, spec=prog, stall_measure=True))

    relational = _contradict(prog, rng)
    if relational is not None:
        # A relational contract is written in the `.rt` file, not in `specs/`,
        # so the changed claim has to travel as the code.
        out.append(Mutant("claim_shift",
                          "a bound the result provably cannot satisfy",
                          code=relational, spec=prog))

    if any(isinstance(fn, (Fold, Filter, Count)) for fn in prog.functions):
        out.append(Mutant("weak_invariant",
                          "every loop invariant replaced by ⊤",
                          code=prog, spec=prog, weak_invariants=True))

    out.append(Mutant("canary_false", "a function that claims 0 ≡ 1",
                      code=prog, spec=prog, extra_rt=FALSE_ENSURES))
    out.append(Mutant("canary_overflow",
                      "a #[total] function with an unguarded `a + b`",
                      code=prog, spec=prog, extra_rt=UNPROVABLE_TOTAL))
    rng.shuffle(out)
    return out[:limit] if limit else out
