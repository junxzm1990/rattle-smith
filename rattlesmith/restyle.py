"""The same program, written differently, which must be treated the same.

The syntax prober asks whether two hand-written programs agree. This asks the
same question of programs nobody wrote: take whatever the generator produced --
valid by construction, and already checked against the oracle -- and re-render
it with changes that cannot alter its meaning. Every rendering must compile,
and every one must print the same checksum.

That is a stronger oracle than either half alone. A rejection is a parser bug,
because the original was accepted and nothing of substance changed. A different
checksum is a miscompilation, because the two programs denote the same thing.
And it scales the way hand-written cases do not: every seed the generator can
produce becomes a syntax test, instead of someone having to think of the
construct first.

The styles are deliberately cosmetic, and each is a form the language already
accepts somewhere in its own tests:

  * `hex` writes every integer literal in base sixteen;
  * `underscored` groups a literal's digits;
  * `parens` wraps every operand in redundant parentheses;
  * `commented` puts a comment between each mark and the item it marks.

Nothing here changes a type, a value, an order of evaluation, or which
operators are used -- only how the same thing is spelled. That is the point:
the narrower the difference, the sharper the finding when one is refused.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Sequence

STYLES = ("plain", "hex", "underscored", "parens", "commented",
          "keyworded", "long_names")

# The generator names its locals from a handful of stems and a counter, so they
# are recognisable in the emitted text without parsing it. Renaming only these
# cannot touch a parameter, a type, a method or anything in the library.
_LOCAL = __import__("re").compile(r"\b([vwbgmcxyt])([0-9]+)\b")

# Words that introduce a contract clause. They are not reserved -- each works
# as the name of a local, a field and a parameter, which `rsmith syntax`
# checks -- so a program may be written entirely in terms of them. That is a
# deeper test of the same thing than a one-line case: the second reported bug
# is bound parsing stopping at one of these, so the places they appear are
# worth exercising in quantity rather than one at a time.
_KEYWORDS = ("always", "spec", "total_if", "panics_only_if", "canceled",
             "requires", "ensures", "invariant", "measure", "ghost")


def rename_locals(source: str, style: str) -> str:
    """Rename the generator's locals, which cannot change what a program means.

    A name is not a value, so every rendering has to compile and print the same
    checksum. If one does not, the fault is in resolution or in the lexer, and
    neither is something a proof about code generation would catch.
    """
    if style not in ("keyworded", "long_names"):
        return source
    seen: Dict[str, str] = {}

    def fresh(match) -> str:
        old_name = match.group(0)
        if old_name not in seen:
            index = len(seen)
            if style == "keyworded":
                seen[old_name] = "{}_{}".format(
                    _KEYWORDS[index % len(_KEYWORDS)], index)
            else:
                # Long enough to be interesting to a lexer and a symbol table,
                # and still a legal identifier.
                seen[old_name] = "{}_{}".format("n" * 48, index)
        return seen[old_name]

    return _LOCAL.sub(fresh, source)


def _group_digits(text: str) -> str:
    """`1000` as `1_000`, from the right, which is how the tests write them."""
    if len(text) <= 4:
        return text
    out: List[str] = []
    for index, ch in enumerate(reversed(text)):
        if index and index % 3 == 0:
            out.append("_")
        out.append(ch)
    return "".join(reversed(out))


def const_text(value: int, ty: str, style: str) -> str:
    """How a literal of `ty` is spelled in `style`.

    The sign goes outside the base prefix. Writing `"0x{:x}"` of a negative
    `i32` produced `0x-7f192604i32`, which rustc refused with "no valid digits
    found for number" -- a refusal that looked like a finding for about a
    minute and was mine. A signed literal is the only case where the two
    differ, and `signed` is a whole schema, so it came up at once.
    """
    sign = "-" if value < 0 else ""
    size = abs(value)
    if style == "hex":
        return "{}0x{:x}{}".format(sign, size, ty)
    if style == "underscored":
        return "{}{}{}".format(sign, _group_digits(str(size)), ty)
    return "{}{}".format(value, ty)


def restyle(source: str, style: str) -> str:
    """Apply the line-level part of a style to already-emitted source.

    The literal styles are applied where the literal is rendered, in `emit`,
    because that is where the type is known. These two are textual because they
    are about layout rather than about any expression: a comment and a pair of
    brackets have no representation in the IR to hang off.
    """
    if style == "commented":
        out: List[str] = []
        for line in source.splitlines():
            stripped = line.strip()
            if stripped.startswith("#[") or stripped.startswith("#!["):
                out.append(line)
                # Between a mark and what it marks, which is the position the
                # first reported bug lives next to.
                out.append(" " * (len(line) - len(line.lstrip())) +
                           "// a comment the parser has to step over")
                continue
            out.append(line)
        return "\n".join(out) + "\n"
    return source


def needs_emitter(style: str) -> bool:
    """Whether the style changes how an expression is rendered."""
    return style in ("hex", "underscored", "parens")


def after_emitting(source: str, style: str) -> str:
    """Every style that works on the emitted text, in one place."""
    return rename_locals(restyle(source, style), style)
