"""Reading back the AnTT we emit, and checking it against the oracle.

Three of this tool's four renderings are cross-checked: the Rust twin is
compiled and run against the oracle, and both come from one IR. The fourth --
the AnTT specification -- is read by nothing but the compiler, so a mistake in
it only ever shows up as a failed proof, long after the fact and hard to tell
apart from prover incompleteness. `goal returns` was exactly that situation.

This parses the term back and evaluates it. It will not catch a conceptually
wrong formula (that knowledge has one source), but it does catch the mistakes
that actually happen: an argument in the wrong order, a missing parenthesis, a
ℕ where a ℤ belongs, an operator spelled for the wrong arity.
"""

from __future__ import annotations

import re
from typing import Dict, List, Optional, Sequence, Tuple

MASK32 = 0xFFFF_FFFF

# Infix operators, by the precedence AnTT gives them. Everything this generator
# emits is fully parenthesised, so precedence only matters for `2 ^ 32`-shaped
# terms it writes without parentheses.
_INFIX = {
    # The boolean operators are infix in what we emit, and lazy in the dialects,
    # so they are lazy here too -- an eager `&&` would evaluate a side the
    # program never takes.
    "&&": (0, lambda a, b: bool(a) and bool(b)),
    "||": (0, lambda a, b: bool(a) or bool(b)),
    "+": (1, lambda a, b: a + b),
    "-": (1, lambda a, b: max(a - b, 0)),        # ℕ subtraction stops at zero
    "*": (2, lambda a, b: a * b),
    "/": (2, lambda a, b: a // b if b else 0),
    "%": (2, lambda a, b: a % b if b else 0),
    "^": (3, lambda a, b: a ** b),
    "+ℤ": (1, lambda a, b: a + b),
    "-ℤ": (1, lambda a, b: a - b),               # ℤ subtraction does not
    "*ℤ": (2, lambda a, b: a * b),
}

_PREFIX = {
    "min": (2, min),
    "max": (2, max),
    "bit_and": (2, lambda a, b: a & b),
    "bit_or": (2, lambda a, b: a | b),
    "bit_xor": (2, lambda a, b: a ^ b),
    "ltb": (2, lambda a, b: a < b),
    "leb": (2, lambda a, b: a <= b),
    "eqb": (2, lambda a, b: a == b),
    "not": (1, lambda a: not a),
    "cond": (3, lambda c, a, b: a if c else b),
    "pos": (1, lambda a: a),
    "count_ones": (2, lambda width, n: bin(n & ((1 << width) - 1)).count("1")),
    "rotate_left": (3, lambda w, n, k: ((n << (k % w)) | (n >> ((w - k % w) % w)))
                    & ((1 << w) - 1)),
    "wrapped": (2, lambda bits, n: ((n + (1 << (bits - 1))) % (1 << bits))
                - (1 << (bits - 1))),
}

_TOKEN = re.compile(r"\s*(\(|\)|\[|\]|[0-9]+|[^\s()\[\]]+)")


def tokenize(text: str) -> List[str]:
    out, at = [], 0
    while at < len(text):
        match = _TOKEN.match(text, at)
        if not match:
            break
        out.append(match.group(1))
        at = match.end()
    return out


class Reader:
    def __init__(self, tokens: Sequence[str], env: Dict[str, int],
                 specs: Optional[Dict[str, Tuple[List[str], str]]] = None) -> None:
        self.tokens = list(tokens)
        self.at = 0
        self.env = env
        # `name_spec` -> (parameter names, body), so a spec that cites another
        # crate function can be followed instead of skipped.
        self.specs = specs or {}

    def peek(self) -> Optional[str]:
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self) -> str:
        token = self.tokens[self.at]
        self.at += 1
        return token

    def value(self, level: int = 0):
        left = self.atom()
        while True:
            token = self.peek()
            if token in _INFIX and _INFIX[token][0] >= level:
                precedence, apply = _INFIX[self.take()]
                right = self.value(precedence + 1)
                left = apply(left, right)
            else:
                return left

    def atom(self):
        token = self.take()
        if token == "let":
            # `let NAME : TYPE = <value> in <body>`
            name = self.take()
            assert self.take() == ":"
            self.take()                      # the type, ℕ or ℤ
            assert self.take() == "="
            bound = self.value()
            assert self.take() == "in"
            self.env = dict(self.env, **{name: bound})
            return self.value()
        if token == "(":
            inner = self.value()
            assert self.take() == ")"
            return inner
        if token.isdigit():
            return int(token)
        if token in _PREFIX:
            arity, apply = _PREFIX[token]
            return apply(*[self.atom() for _ in range(arity)])
        if token in self.env:
            return self.env[token]
        if token in self.specs:
            names, body = self.specs[token]
            args = [self.atom() for _ in names]
            return evaluate(body, dict(zip(names, args)), self.specs)
        raise KeyError("unknown name in a spec: {!r}".format(token))


def evaluate(term: str, env: Dict[str, int],
             specs: Optional[Dict[str, Tuple[List[str], str]]] = None):
    """The value of a rendered AnTT term, under the given bindings."""
    return Reader(tokenize(term), env, specs).value()


def spec_table(prog) -> Dict[str, Tuple[List[str], str]]:
    """Every `f_spec` the crate defines, as parameters and a body."""
    from . import antt
    from .ir import Pure
    table: Dict[str, Tuple[List[str], str]] = {}
    for fn in prog.functions:
        if not isinstance(fn, Pure):
            continue
        text = antt.spec_of(fn)
        if not text:
            continue
        table["{}_spec".format(fn.name)] = (
            [p.name for p in fn.params], text.split("=", 1)[1].strip())
    return table


def disagreements(prog, rounds: int = 5, seed: int = 0) -> List[str]:
    """Where the emitted spec and the oracle disagree, if anywhere."""
    import random

    from .ir import Pure, eval_fn
    rng = random.Random(seed)
    table = spec_table(prog)
    fns = {fn.name: fn for fn in prog.functions}
    out: List[str] = []
    for fn in prog.functions:
        if not isinstance(fn, Pure) or "{}_spec".format(fn.name) not in table:
            continue
        names, body = table["{}_spec".format(fn.name)]
        for _ in range(rounds):
            args = [rng.randint(p.lo, p.hi) for p in fn.params]
            env = dict(zip(names, args))
            try:
                got = evaluate(body, env, table)
            except (KeyError, AssertionError, IndexError, RecursionError) as why:
                out.append("{}: could not read its own spec ({})".format(fn.name, why))
                break
            want = eval_fn(fn, args, fns)
            if got != want:
                out.append("{}: spec gives {}, the oracle gives {}".format(
                    fn.name, got, want))
                break
    return out
