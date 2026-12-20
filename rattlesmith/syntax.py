"""Programs that differ only where it should not matter, and must agree.

Every bug anyone has reported in Rattle is a **false rejection** by the parser,
not a miscompilation (`[parser] Three unexpected parses`):

  * `#[allow(unreachable_patterns)] 'a'` is refused while `.. 1` is accepted,
    because the stray-token check after a hint inspects the next token and
    refuses a string, char or byte literal;
  * `trait Shown: spec {}` is refused while `trait Shown: spec + Sized {}` is
    accepted, because bound parsing stops at a contract keyword before a brace;
  * a `for` target clause after bounds is read as a higher-ranked bound.

Verification did not prevent any of them, and could not: it proves the parser
agrees with its specification, not that the specification says what its authors
meant. That is the gap this file aims at, and it is the only gap with a track
record.

The rest of rattle-smith cannot see this class at all, for two reasons worth
stating plainly. Its programs use a tiny syntactic subset -- no char or byte
literal, no trait, no impl, no `where`, no lifetime, no `for<>`, no closure,
measured over eighty programs -- so it never reaches the constructs involved.
And when the compiler refuses something it generated, the harness records
`BUILD_FAIL` and treats it as *its own* bug, which is exactly backwards for a
compiler whose characteristic failure is refusing valid code.

So the oracle here is not a value but an **agreement**: a `Case` is a template
with a hole and a set of fillers that should all be equally acceptable. Every
filler is compiled, and they must all be accepted or all refused. A split
verdict is the finding, and it names which filler split. No proofs, no twin, no
checksum -- acceptance is the whole observation.

`KNOWN` holds the three reported bugs. They are the control: a prober that
cannot rediscover them is not yet evidence of anything, exactly as
`rsmith negcontrol` is for the value oracle.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple


@dataclass
class Case:
    """One template, and the fillers that should not change its acceptance."""

    name: str
    why: str                      # what this is probing, in one line
    template: str                 # contains `{hole}`
    fillers: List[str]
    # A filler that is expected to be refused, if any: the case is then about
    # the *others* agreeing with each other, not with this one.
    invalid: List[str] = field(default_factory=list)
    known_bug: bool = False       # one of the three already reported

    def program(self, filler: str) -> str:
        return self.template.replace("{hole}", filler)


def _fn_wrapper(body: str) -> str:
    """A whole crate around a fragment, so it can be compiled on its own."""
    return ("#![allow(unused_parens, unused_mut, unused_variables, dead_code)]\n"
            "\n" + body + "\n"
            "#[unconfined]\n"
            "fn main() {\n"
            '    println!("ok");\n'
            "}\n")


KNOWN: List[Case] = [
    Case(
        name="hint_then_literal",
        why="a hint's stray-token check refuses a string, char or byte literal after it",
        known_bug=True,
        # The filler is a whole function, because the reported bug is about the
        # *kind* of literal following the hint and a char pattern needs a char
        # to match on. Both functions are ordinary; which literal kind the arm
        # uses cannot decide whether the hint parses.
        template=_fn_wrapper("{hole}"),
        fillers=[
            ("pub fn pick(a: u32) -> u32 {\n"
             "    match a {\n"
             "        #[allow(unreachable_patterns)]\n"
             "        1u32 => 1u32,\n"
             "        _ => 0u32,\n"
             "    }\n"
             "}\n"),
            ("pub fn pick(a: char) -> u32 {\n"
             "    match a {\n"
             "        #[allow(unreachable_patterns)]\n"
             "        'a' => 1u32,\n"
             "        _ => 0u32,\n"
             "    }\n"
             "}\n"),
            ("pub fn pick(a: u8) -> u32 {\n"
             "    match a {\n"
             "        #[allow(unreachable_patterns)]\n"
             "        b'a' => 1u32,\n"
             "        _ => 0u32,\n"
             "    }\n"
             "}\n"),
        ]),
    Case(
        name="trait_bound_contract_keyword",
        why="bound parsing stops at a contract keyword before a brace",
        known_bug=True,
        template=_fn_wrapper("trait Shown: {hole} {}\n"),
        # `spec` is one of the contract keywords (with `always`, `canceled`,
        # `panics_only_if`, `total_if`); as a bound before a brace it is
        # reported to stop the parser, while adding a second bound rescues it.
        #
        # `Copy` and `Clone`, not `Sized`: the first version used `Sized` and
        # every filler was refused -- "every type has a size, so `Sized` is
        # only for the dialect's plain bounds". The case tested nothing, and
        # only the vacuity guard said so; a consistent all-refused verdict is
        # otherwise indistinguishable from a clean pass.
        fillers=["Copy", "spec", "spec + Copy", "Copy + spec", "Clone + spec"]),
    # The third reported bug -- a `for` target clause after bounds read as a
    # higher-ranked bound -- is deliberately absent. The reference documents a
    # crate-level `#![targets("x86_64-linux")]` and nothing resembling a `for`
    # clause in that position, so any case written here would be built on
    # invented syntax: every filler would be refused, the verdicts would agree,
    # and the case would report nothing while looking like it had run. A case
    # whose syntax is a guess is worse than no case at all.
]

def _literal_cases() -> List[Case]:
    """Literal spellings that denote the same value, in the same position."""
    out: List[Case] = []
    out.append(Case(
        name="literal_spelling_in_let",
        why="the same number written four ways, bound to the same type",
        template=_fn_wrapper(
            "pub fn value() -> u32 {\n"
            "    let v: u32 = {hole};\n"
            "    v\n"
            "}\n"),
        fillers=["16u32", "0x10u32", "0b1_0000u32", "16_u32", "1_6u32"]))
    out.append(Case(
        name="literal_in_array",
        why="a trailing comma in an array literal",
        template=_fn_wrapper(
            "pub fn value() -> u32 {\n"
            "    let v: [u32; 3] = [{hole}];\n"
            "    v[0]\n"
            "}\n"),
        fillers=["1u32, 2u32, 3u32", "1u32, 2u32, 3u32,"]))
    out.append(Case(
        name="trailing_comma_in_args",
        why="a trailing comma in a parameter list and at the call",
        template=_fn_wrapper(
            "pub fn two(a: u32, b: u32{hole}) -> u32 {\n"
            "    a.wrapping_add(b)\n"
            "}\n"),
        fillers=["", ","]))
    return out


def _attribute_cases() -> List[Case]:
    """The same mark in the places a mark may stand."""
    out: List[Case] = []
    out.append(Case(
        name="mark_before_fn",
        why="marks that take no argument, before a function that satisfies them",
        template=_fn_wrapper(
            "{hole}\n"
            "pub fn quiet(a: u32) -> u32 {\n"
            "    a.wrapping_mul(3)\n"
            "}\n"),
        fillers=["#[total]", "#[never_panics]", "#[unconfined]"]))
    out.append(Case(
        name="allow_list_shape",
        why="one allow with two names against two allows with one each",
        template=_fn_wrapper(
            "{hole}\n"
            "pub fn quiet(a: u32) -> u32 {\n"
            "    let unused: u32 = 1u32;\n"
            "    a\n"
            "}\n"),
        fillers=["#[allow(unused_variables)]",
                 "#[allow(unused_variables, dead_code)]",
                 "#[allow(unused_variables)]\n#[allow(dead_code)]"]))
    return out


def _whitespace_cases() -> List[Case]:
    """Comments and line breaks where they cannot change meaning."""
    out: List[Case] = []
    out.append(Case(
        name="comment_placement",
        why="a comment between a mark and what it marks",
        template=_fn_wrapper(
            "#[total]\n"
            "{hole}\n"
            "pub fn quiet(a: u32) -> u32 {\n"
            "    a\n"
            "}\n"),
        fillers=["", "// a line comment", "/* a block comment */"]))
    out.append(Case(
        name="expression_parenthesising",
        why="redundant parentheses around a whole expression",
        template=_fn_wrapper(
            "pub fn value(a: u32, b: u32) -> u32 {\n"
            "    {hole}\n"
            "}\n"),
        fillers=["a.wrapping_add(b)", "(a.wrapping_add(b))",
                 "((a.wrapping_add(b)))"]))
    return out


def cases(include_known: bool = True) -> List[Case]:
    out: List[Case] = []
    if include_known:
        out.extend(KNOWN)
    out.extend(_literal_cases())
    out.extend(_attribute_cases())
    out.extend(_whitespace_cases())
    out.extend(wide_cases())
    out.extend(wider_cases())
    return out


@dataclass
class Vacuous:
    """Every filler was refused, so the case proved nothing.

    Consistent verdicts normally mean "no finding", which makes an all-refused
    case indistinguishable from a passing one -- and an all-refused case is
    usually a template written against syntax that does not exist. It is
    reported separately so that a prober built on a wrong guess announces
    itself instead of sitting quietly in the pass column.
    """

    case: "Case"
    why: str

    def describe(self) -> str:
        return ("{}: every filler was refused, so this case tested nothing.\n"
                "  the template is probably not valid syntax.\n"
                "      {}".format(self.case.name, self.why))


@dataclass
class Split:
    """A case whose fillers did not agree: the finding."""

    case: Case
    accepted: List[str]
    refused: List[Tuple[str, str]]     # filler, first diagnostic line

    def describe(self) -> str:
        lines = ["{}: {}".format(self.case.name, self.case.why)]
        if self.case.known_bug:
            lines.append("  (one of the three already reported)")
        lines.append("  accepted: {}".format(
            ", ".join(repr(f) for f in self.accepted) or "none"))
        for filler, why in self.refused:
            lines.append("  refused : {!r}".format(filler))
            lines.append("      {}".format(why))
        return "\n".join(lines)


def probe_cases(build, chosen: Optional[Sequence[Case]] = None
                ) -> Tuple[List[Split], List["Vacuous"], int]:
    """Compile every filler of every case and look for disagreement.

    `build(name, source) -> (accepted, first_diagnostic)` is supplied by the
    caller so this file never has to know how a crate is built.

    Returns the splits, the cases that proved nothing, and how many programs
    were compiled -- the last so that a run reporting no findings can be told
    apart from a run that did nothing, which is the distinction that keeps
    being lost.
    """
    splits: List[Split] = []
    vacuous: List[Vacuous] = []
    compiled = 0
    for case in (chosen if chosen is not None else cases()):
        accepted: List[str] = []
        refused: List[Tuple[str, str]] = []
        for filler in case.fillers:
            ok, why = build("{}-{}".format(case.name, len(accepted) + len(refused)),
                            case.program(filler))
            compiled += 1
            if ok:
                accepted.append(filler)
            else:
                refused.append((filler, why))
        if accepted and refused:
            splits.append(Split(case=case, accepted=accepted, refused=refused))
        elif not accepted:
            vacuous.append(Vacuous(case=case, why=refused[0][1] if refused else ""))
    return splits, vacuous, compiled


# ---------------------------------------------------------------------------
# A wider set. Every construct below was taken from the language's own tests or
# reference rather than guessed, because a case built on invented syntax is
# refused in every variation, reads as agreement, and reports nothing.
#
# These templates are filled by `str.replace`, not `str.format`, so braces are
# written singly. Writing them doubled put a literal `{{` in the source and
# every variation was refused -- caught by the vacuity guard, which is what it
# is for.
# ---------------------------------------------------------------------------

_MARK = "#[allow(dead_code)]"


def _hint_position_cases() -> List[Case]:
    """The same mark, in each place a mark may stand.

    The family the first reported bug belongs to: a hint parsed before one kind
    of item and not another. Fixing the mark and varying the position is the
    transpose of fixing the position and varying what follows; the two together
    cover the construct.
    """
    return [Case(
        name="hint_before_each_item",
        why="one mark, before each kind of item it may precede",
        template="{hole}",
        fillers=[
            _fn_wrapper(_MARK + "\npub fn marked(a: u32) -> u32 { a }\n"),
            _fn_wrapper(_MARK + "\nstruct Marked { it: u32 }\n"),
            _fn_wrapper("struct Marked {\n    " + _MARK + "\n    it: u32,\n}\n"),
            _fn_wrapper(_MARK + "\nenum Marked { One, Two }\n"),
            _fn_wrapper("enum Marked {\n    " + _MARK + "\n    One,\n    Two,\n}\n"),
            _fn_wrapper("pub fn marked(a: u32) -> u32 {\n    " + _MARK +
                        "\n    let it: u32 = a;\n    it\n}\n"),
        ])]


def _contract_keyword_cases() -> List[Case]:
    """Contract keywords where they do not introduce a clause.

    The struct derives `Drop`: a value here is linear unless its type says
    otherwise, and without it every variation was refused with "a value that
    can't be dropped is lost here". The vacuity guard caught that too -- the
    third time it has distinguished a template built on a mistake from a case
    that genuinely passed.

    The second reported bug is bound parsing stopping at one of these. They are
    `always`, `canceled`, `panics_only_if`, `spec` and `total_if`, and each is
    tried here as an ordinary name -- the position where a keyword that is not
    reserved has to keep working. `value` is the control: an ordinary name that
    must be accepted, so a split says which keywords differ from it.
    """
    names = ["value", "always", "spec", "total_if", "panics_only_if", "canceled"]
    out: List[Case] = []
    out.append(Case(
        name="contract_keyword_as_a_local",
        why="a contract keyword as the name of a local",
        template=_fn_wrapper("pub fn uses(a: u32) -> u32 {\n"
                             "    let {hole}: u32 = a;\n"
                             "    {hole}\n"
                             "}\n"),
        fillers=names))
    out.append(Case(
        name="contract_keyword_as_a_field",
        why="a contract keyword as the name of a field",
        template=_fn_wrapper("#[derive(Drop)]\n"
                             "struct Holds { {hole}: u32 }\n"
                             "pub fn uses(a: u32) -> u32 {\n"
                             "    let h: Holds = Holds { {hole}: a };\n"
                             "    h.{hole}\n"
                             "}\n"),
        fillers=names))
    out.append(Case(
        name="contract_keyword_as_a_parameter",
        why="a contract keyword as the name of a parameter",
        template=_fn_wrapper("pub fn uses({hole}: u32) -> u32 {\n"
                             "    {hole}\n"
                             "}\n"),
        fillers=names))
    return out


def _bound_syntax_cases() -> List[Case]:
    """The same bound, written the ways the language allows."""
    return [Case(
        name="bound_inline_or_where",
        why="a bound inline against the same bound in a `where` clause",
        template="{hole}",
        fillers=[
            _fn_wrapper("pub fn pass<T: Copy>(it: T) -> T { it }\n"),
            _fn_wrapper("pub fn pass<T>(it: T) -> T\nwhere T: Copy\n{ it }\n"),
            _fn_wrapper("pub fn pass<T: Copy + Clone>(it: T) -> T { it }\n"),
            _fn_wrapper("pub fn pass<T>(it: T) -> T\nwhere T: Copy + Clone\n"
                        "{ it }\n"),
        ])]


def _use_form_cases() -> List[Case]:
    """Import spellings that name the same thing."""
    return [Case(
        name="use_grouping",
        why="a plain import against a grouped one naming the same item",
        template="{hole}",
        fillers=[
            _fn_wrapper("use core::num::MaybeNan;\n"
                        "pub fn pass(it: MaybeNan<f64>) -> MaybeNan<f64> { it }\n"),
            _fn_wrapper("use core::num::{MaybeNan};\n"
                        "pub fn pass(it: MaybeNan<f64>) -> MaybeNan<f64> { it }\n"),
        ])]


def _pattern_cases() -> List[Case]:
    """Patterns in a match, each of which is a pattern."""
    return [Case(
        name="pattern_kinds",
        why="the kinds of pattern a match arm may carry",
        template=_fn_wrapper(
            "pub fn pick(a: (u32, u32)) -> u32 {\n"
            "    match a {\n"
            "        {hole} => 1u32,\n"
            "        _ => 0u32,\n"
            "    }\n"
            "}\n"),
        fillers=["(0u32, 0u32)", "(0u32, _)", "(_, 0u32)", "(_, _)",
                 "it", "(one, two)"])]


def _comment_cases() -> List[Case]:
    """Comments where they cannot change meaning."""
    return [Case(
        name="comment_inside_a_list",
        why="a comment between the items of a parameter list",
        template="{hole}",
        fillers=[
            _fn_wrapper("pub fn two(a: u32, b: u32) -> u32 {\n"
                        "    a.wrapping_add(b)\n}\n"),
            _fn_wrapper("pub fn two(a: u32, // the first\n"
                        "           b: u32) -> u32 {\n"
                        "    a.wrapping_add(b)\n}\n"),
            _fn_wrapper("pub fn two(a: u32, /* the first */ b: u32) -> u32 {\n"
                        "    a.wrapping_add(b)\n}\n"),
        ])]


def _trailing_comma_cases() -> List[Case]:
    """A trailing comma in each list that allows one."""
    return [Case(
        name="trailing_comma_in_a_struct",
        why="a trailing comma in a struct declaration and its literal",
        template="{hole}",
        fillers=[
            _fn_wrapper("#[derive(Drop)]\n"
                        "struct Holds { a: u32, b: u32 }\n"
                        "pub fn make(x: u32) -> u32 {\n"
                        "    let h: Holds = Holds { a: x, b: x };\n"
                        "    h.a\n}\n"),
            _fn_wrapper("#[derive(Drop)]\n"
                        "struct Holds { a: u32, b: u32, }\n"
                        "pub fn make(x: u32) -> u32 {\n"
                        "    let h: Holds = Holds { a: x, b: x, };\n"
                        "    h.a\n}\n"),
        ])]


def wide_cases() -> List[Case]:
    out: List[Case] = []
    out.extend(_hint_position_cases())
    out.extend(_contract_keyword_cases())
    out.extend(_bound_syntax_cases())
    out.extend(_use_form_cases())
    out.extend(_pattern_cases())
    out.extend(_comment_cases())
    out.extend(_trailing_comma_cases())
    return out


# ---------------------------------------------------------------------------
# A second batch, in the territory the reported bugs came from: where a literal
# may stand, where a mark may stand, and the shapes of bounds and generics.
# Grounded the same way -- `impl A0 for u8`, `impl<'a, 'b: 'a, D>`, `0..=9`,
# `const ALL: [u8; 3]` and `mod a` are all taken from tests/language.
# ---------------------------------------------------------------------------

def _literal_position_cases() -> List[Case]:
    """The same literal kinds, in each context that admits a literal.

    The first reported bug is a literal in one position being refused while the
    same literal elsewhere is accepted, so the positions are worth enumerating.
    """
    out: List[Case] = []
    out.append(Case(
        name="literal_in_a_const",
        why="a number written four ways, as a constant",
        template=_fn_wrapper("const SIZE: u32 = {hole};\n"
                             "pub fn size() -> u32 { SIZE }\n"),
        fillers=["16u32", "0x10u32", "0b1_0000u32", "16_u32"]))
    out.append(Case(
        name="char_literal_positions",
        why="a char literal where a char may stand",
        template="{hole}",
        fillers=[
            _fn_wrapper("const LETTER: char = 'a';\n"
                        "pub fn letter() -> char { LETTER }\n"),
            _fn_wrapper("pub fn letter() -> char {\n"
                        "    let it: char = 'a';\n    it\n}\n"),
            _fn_wrapper("pub fn letter(c: char) -> bool { c == 'a' }\n"),
            _fn_wrapper("pub fn letter(c: char) -> u32 {\n"
                        "    match c {\n"
                        "        'a' => 1u32,\n"
                        "        _ => 0u32,\n"
                        "    }\n}\n"),
        ]))
    out.append(Case(
        name="byte_literal_positions",
        why="a byte literal where a u8 may stand",
        template="{hole}",
        fillers=[
            _fn_wrapper("const BYTE: u8 = b'a';\npub fn byte() -> u8 { BYTE }\n"),
            _fn_wrapper("pub fn byte() -> u8 {\n    let it: u8 = b'a';\n    it\n}\n"),
            _fn_wrapper("pub fn byte(c: u8) -> bool { c == b'a' }\n"),
            _fn_wrapper("pub fn byte(c: u8) -> u32 {\n"
                        "    match c {\n"
                        "        b'a' => 1u32,\n"
                        "        _ => 0u32,\n"
                        "    }\n}\n"),
        ]))
    return out


def _range_and_or_pattern_cases() -> List[Case]:
    """Patterns that are ranges or alternatives, which must all parse."""
    return [Case(
        name="range_and_or_patterns",
        why="range and alternative patterns in a match arm",
        template=_fn_wrapper(
            "pub fn pick(a: u32) -> u32 {\n"
            "    match a {\n"
            "        {hole} => 1u32,\n"
            "        _ => 0u32,\n"
            "    }\n}\n"),
        fillers=["0u32", "0u32..=9u32", "0u32..9u32", "0u32 | 1u32",
                 "0u32 | 1u32 | 2u32"])]


def _impl_shape_cases() -> List[Case]:
    """`impl` blocks in the shapes the tests use."""
    return [Case(
        name="impl_shapes",
        why="an inherent impl, a generic one, and one with a lifetime",
        template="{hole}",
        fillers=[
            _fn_wrapper("#[derive(Drop)]\nstruct Holds { it: u32 }\n"
                        "impl Holds {\n"
                        "    pub fn get(&self) -> u32 { self.it }\n"
                        "}\n"),
            _fn_wrapper("#[derive(Drop)]\nstruct Holds<T> { it: T }\n"
                        "impl<T: Copy> Holds<T> {\n"
                        "    pub fn get(&self) -> T { self.it }\n"
                        "}\n"),
        ])]


def _module_cases() -> List[Case]:
    """The same item at the top level and inside a module."""
    return [Case(
        name="item_in_a_module",
        why="a function at the top level against the same one inside `mod`",
        template="{hole}",
        fillers=[
            _fn_wrapper("pub fn inner(a: u32) -> u32 { a.wrapping_mul(3) }\n"),
            _fn_wrapper("mod nested {\n"
                        "    pub fn inner(a: u32) -> u32 { a.wrapping_mul(3) }\n"
                        "}\n"),
            _fn_wrapper("pub mod nested {\n"
                        "    pub fn inner(a: u32) -> u32 { a.wrapping_mul(3) }\n"
                        "}\n"),
        ])]


def _generic_argument_cases() -> List[Case]:
    """Generic arguments, plain and nested."""
    return [Case(
        name="generic_argument_nesting",
        why="a generic argument, and a generic argument of a generic argument",
        template="{hole}",
        fillers=[
            _fn_wrapper("#[derive(Drop)]\nstruct Holds<T> { it: T }\n"
                        "pub fn make(a: u32) -> u32 {\n"
                        "    let h: Holds<u32> = Holds { it: a };\n"
                        "    h.it\n}\n"),
            _fn_wrapper("#[derive(Drop)]\nstruct Holds<T> { it: T }\n"
                        "pub fn make(a: u32) -> u32 {\n"
                        "    let h: Holds<Holds<u32>> = Holds { it: Holds { it: a } };\n"
                        "    h.it.it\n}\n"),
        ])]


def _annotation_cases() -> List[Case]:
    """A type that is written out against one that is inferred."""
    return [Case(
        name="annotation_or_inference",
        why="an annotated let against an inferred one, and a suffixed literal",
        template="{hole}",
        fillers=[
            _fn_wrapper("pub fn value(a: u32) -> u32 {\n"
                        "    let it: u32 = a.wrapping_add(1u32);\n    it\n}\n"),
            _fn_wrapper("pub fn value(a: u32) -> u32 {\n"
                        "    let it = a.wrapping_add(1u32);\n    it\n}\n"),
            _fn_wrapper("pub fn value(a: u32) -> u32 {\n"
                        "    let it: u32 = a.wrapping_add(1);\n    it\n}\n"),
        ])]


def wider_cases() -> List[Case]:
    out: List[Case] = []
    out.extend(_literal_position_cases())
    out.extend(_range_and_or_pattern_cases())
    out.extend(_impl_shape_cases())
    out.extend(_module_cases())
    out.extend(_generic_argument_cases())
    out.extend(_annotation_cases())
    return out
