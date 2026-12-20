"""A corpus that grows toward programs the generator would not have written.

`bytes.ByteRng` makes generation steerable; this is the half that steers it.
MoveSmith hands the steering to libFuzzer and uses real coverage of the
compiler. That needs the compiler built with instrumentation, which is its own
project, so what is used here is weaker and is named for what it is:
**diversity-guided**, not coverage-guided. The signal is a program's own
structure, not the compiler's behaviour.

The signal is a set of features, and an input is kept when it produces a
feature nothing in the corpus has produced before:

  * each operator that appears, which is plain operator coverage;
  * each **parent/child operator pair**, which is where the interesting part
    is -- `wrapping_mul` under `saturating_sub` is a different expression for
    a compiler to fold than either alone, and a schema-templated generator
    produces a narrow set of these no matter how many seeds it is given;
  * each (schema, nesting depth) pair, which is what the flat-control-flow
    measurement was missing;
  * each pair of schemas that call one another.

Whether this beats seeding is an empirical question, not an opinion, so
`compare` answers it: the same budget spent on random seeds against an evolved
corpus, counting features found.
"""

from __future__ import annotations

import random
from typing import Dict, List, Optional, Set, Tuple

from .gen import Config, generate_from_bytes
from .ir import Call, FnCall, Program, Var

INPUT_SIZE = 1024


def _features(prog: Program) -> Set[str]:
    """What this program exhibits, as a set of strings."""
    found: Set[str] = set()
    callers: Dict[str, str] = {fn.name: getattr(fn, "kind", "?")
                               for fn in prog.functions}

    def walk(expr, parent: Optional[str], depth: int, kind: str) -> None:
        if isinstance(expr, Call):
            found.add("op:" + expr.op)
            if parent is not None:
                # The pair, not just the operator: nesting is what a compiler
                # actually folds, and it is where a templated generator is
                # narrowest.
                found.add("pair:{}>{}".format(parent, expr.op))
            found.add("depth:{}:{}".format(kind, min(depth, 9)))
            for arg in expr.args:
                walk(arg, expr.op, depth + 1, kind)
            return
        if isinstance(expr, FnCall):
            found.add("calls:{}>{}".format(kind, callers.get(expr.fn, "?")))
            for arg in expr.children():
                walk(arg, parent, depth + 1, kind)
            return
        for child in getattr(expr, "children", lambda: [])():
            walk(child, parent, depth + 1, kind)

    from .stats import _expressions
    for fn in prog.functions:
        kind = getattr(fn, "kind", "?")
        found.add("schema:" + kind)
        for root in _expressions(fn):
            walk(root, None, 0, kind)
    return found


def _mutate(data: bytes, rng: random.Random) -> bytes:
    """One small edit, so the program stays near the one it came from."""
    out = bytearray(data)
    how = rng.randrange(5)
    if how == 0 and out:                       # flip a bit
        i = rng.randrange(len(out))
        out[i] ^= 1 << rng.randrange(8)
    elif how == 1 and out:                     # replace a byte
        out[rng.randrange(len(out))] = rng.getrandbits(8)
    elif how == 2:                             # insert a run
        i = rng.randrange(len(out) + 1)
        out[i:i] = bytes(rng.getrandbits(8) for _ in range(rng.randint(1, 8)))
    elif how == 3 and len(out) > 16:           # delete a run
        i = rng.randrange(len(out) - 8)
        del out[i:i + rng.randint(1, 8)]
    elif out:                                  # copy one span over another
        i = rng.randrange(len(out))
        j = rng.randrange(len(out))
        span = out[i:i + rng.randint(1, 16)]
        out[j:j + len(span)] = span
    return bytes(out[:4096])


def evolve(rounds: int, config: Optional[Config] = None, seed: int = 0,
           swarm: bool = False) -> Tuple[List[bytes], Set[str]]:
    """Grow a corpus for `rounds` generations. Returns it and what it found."""
    rng = random.Random(seed)
    corpus: List[bytes] = [bytes(rng.getrandbits(8) for _ in range(INPUT_SIZE))]
    seen: Set[str] = set()
    for step in range(rounds):
        parent = corpus[rng.randrange(len(corpus))] if corpus else b""
        # A quarter are fresh, so the corpus cannot get stuck in one basin.
        data = (bytes(rng.getrandbits(8) for _ in range(INPUT_SIZE))
                if rng.random() < 0.25 else _mutate(parent, rng))
        try:
            prog = generate_from_bytes(data, config, swarm=swarm, tail_seed=step)
        except Exception:
            # A generator that refuses an input is not a finding here; the
            # input simply does not describe a program.
            continue
        fresh = _features(prog) - seen
        if fresh:
            seen |= fresh
            corpus.append(data)
    return corpus, seen


def compare(budget: int, config: Optional[Config] = None,
            seed: int = 0, swarm: bool = False) -> Dict[str, int]:
    """The same budget spent on seeds and on an evolved corpus.

    Reported as a count of distinct features, which is the thing the corpus is
    selected on -- so it is a measure of whether steering works, not proof
    that the extra features matter to a compiler. The honest claim is narrow.
    """
    from .gen import generate
    seeded: Set[str] = set()
    for i in range(budget):
        try:
            seeded |= _features(generate(seed * 1000003 + i, config, swarm=swarm))
        except Exception:
            continue
    _, evolved = evolve(budget, config, seed=seed, swarm=swarm)
    return {"programs": budget,
            "features from seeds": len(seeded),
            "features from an evolved corpus": len(evolved),
            "only the corpus found": len(evolved - seeded),
            "only seeding found": len(seeded - evolved)}
