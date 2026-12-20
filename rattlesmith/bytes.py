"""Generation driven by a byte string, so that a mutator can steer it.

A seeded generator can only explore the distribution its author wrote down.
Every seed is an independent sample from the same priors, so no number of
seeds reaches a shape those priors give no mass to -- and the measurements
said so plainly: nested control flow never got past an indent depth of three,
and narrow integer widths never appeared at all.

MoveSmith (aptos-labs/move-smith) takes the other approach, which is worth
copying: "Generation operates by transforming fuzzer input bytes into
structured Move code." Each decision consumes bytes, so a coverage-guided
mutator -- libFuzzer, AFL++ -- can flip one decision, see that the compiler
took a new path, and build on it. What gets explored is then shaped by the
compiler rather than by the author's guesses about it.

`ByteRng` presents the slice of `random.Random`'s interface that `gen.py`
actually uses -- eight methods, all 106 call sites -- so the generator does
not have to change at all to be driven this way.

Two properties matter for a mutator and are deliberate here:

  * **Locality.** One decision reads from one place in the string, so a small
    edit to the bytes is a small edit to the program. A generator that hashed
    its whole input would make every mutation a fresh random program, and the
    feedback would have nothing to climb.
  * **Never failing.** Running out of bytes falls back to a seeded PRNG rather
    than raising, so a short input still yields a whole program and the corpus
    can start from almost nothing.
"""

from __future__ import annotations

import random
from typing import Any, List, MutableSequence, Sequence


class ByteRng:
    """`random.Random`'s surface, answered from a byte string."""

    def __init__(self, data: bytes, tail_seed: int = 0) -> None:
        self.data = bytes(data)
        self.pos = 0
        self.consumed = 0
        # What answers once the string runs out. Seeded, so a given (data,
        # tail_seed) pair is still exactly reproducible -- a finding has to be
        # replayable or it is not a finding.
        self._tail = random.Random(tail_seed)

    def _byte(self) -> int:
        if self.pos < len(self.data):
            value = self.data[self.pos]
            self.pos += 1
            self.consumed += 1
            return value
        return self._tail.getrandbits(8)

    def _number(self, span: int) -> int:
        """A value in [0, span), from as few bytes as span needs."""
        if span <= 1:
            return 0
        out = 0
        needed = max(1, (span.bit_length() + 7) // 8)
        for _ in range(needed):
            out = (out << 8) | self._byte()
        return out % span

    # -- the eight methods gen.py uses ------------------------------------
    def random(self) -> float:
        return self._byte() / 256.0

    def randrange(self, start: int, stop: int = None) -> int:
        if stop is None:
            start, stop = 0, start
        return start + self._number(max(1, stop - start))

    def randint(self, a: int, b: int) -> int:
        return a + self._number(max(1, b - a + 1))

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self._number(len(seq))]

    def shuffle(self, seq: MutableSequence[Any]) -> None:
        # Fisher-Yates, so one byte moves one element: a mutation stays local.
        for i in range(len(seq) - 1, 0, -1):
            j = self._number(i + 1)
            seq[i], seq[j] = seq[j], seq[i]

    def getrandbits(self, k: int) -> int:
        out = 0
        for _ in range((k + 7) // 8):
            out = (out << 8) | self._byte()
        return out & ((1 << k) - 1)

    def sample(self, population: Sequence[Any], k: int) -> List[Any]:
        pool = list(population)
        self.shuffle(pool)
        return pool[:k]

    def gauss(self, mu: float, sigma: float) -> float:
        # Not a real normal, and it does not need to be: the one caller uses it
        # only to prefer the later entries of a sorted list. Two bytes averaged
        # give a centre-weighted value and stay cheap to mutate.
        middle = (self._byte() + self._byte()) / 512.0
        return mu + sigma * (middle - 0.5) * 4.0
