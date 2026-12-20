## Fully Vibe Coded! So only trust it if you trust Claude Code.

# rattle-smith

A random program generator for [Rattle](../rattle), in the tradition of
[Csmith](https://github.com/csmith-project/csmith). Seed in, program out,
compiler under suspicion.

```
$ ./rsmith zoo --seed 11 | head -24
```
```rattle
#[total]
pub fn fold5(items: &[u32], init_acc3: u32) -> u32
    ensures { result ≡ specs.fold5_spec init_acc3 items.now }
{
    let mut acc3: u32 = init_acc3;
    for &x4 in items {
        acc3 = ((acc3 & acc3).wrapping_mul(x4.wrapping_mul(x4)) >> 16);
    }
    acc3
}
```
```antt
abbrev pub fold5_spec : ℕ → List ℕ → ℕ
fold5_spec acc3 [] = acc3
fold5_spec acc3 (x4 ∷ rest) = fold5_spec ((((bit_and acc3 acc3) * ((x4 * x4) % (2 ^ 32))) % (2 ^ 32)) / (2 ^ 16)) rest
```
```antt
abbrev pub fold5 {𝓁} : fold5-given {𝓁, _}
fold5 = record {
  loop-x4 = λ now. fold5_spec now.acc3 now.x4-iterator ≡ fold5_spec now.init_acc3 now.items.now;
}
```

All three came out of the same seed, and so did the number the program has to
print. That is the whole idea.

## Why a Rattle fuzzer is not just a C fuzzer

Csmith's hard problem is undefined behaviour: it has to generate C that has
*one* meaning before it can ask two compilers to agree on it, and even then its
only oracle is a vote. Rattle has no undefined behaviour to dodge -- it has
proof obligations instead -- and a Rattle program carries a machine-checked
claim about what it computes. So a random Rattle program can be a much more
pointed question than a random C program:

| Csmith asks | rattle-smith asks |
|---|---|
| do N compilers agree? | does the compiler agree with the specification the program was *built from*? |
| (nothing) | can it prove a program that is true by construction? |
| (nothing) | can it be talked into proving one that is false? |
| (nothing) | do the dev and the verified-O3 builds print the same number? |

The third row is the fun one. A compiler that miscompiles is a bug; a prover
that proves something false is a *hole in the trusted base*, and you can go
looking for one on purpose.

## The four judges

**1. The oracle.** The generator builds the code *from* the specification, so
it knows the answer. `oracle.json` ships with every crate: the expected
checksum, and the expected value of every call. No voting, no reference
compiler, no "two out of three". Reduce the program and the oracle reduces with
it, which is the thing C-Reduce cannot do.

**2. The twin.** Every program is emitted twice -- once as `src/main.rt` with
contracts, once as `twin/main.rs` without -- from one IR. The twin goes through
`rustc` at `-C opt-level=0 -C debug-assertions=on` and at `-C opt-level=3`.
Three ways to lose: the twin disagrees with the oracle (our bug), the two
optimisation levels disagree with each other (unlikely, but free to check), or
the debug build panics on an overflow we promised could not happen (our interval
analysis is wrong). This judge runs on any machine with `rustc`, including one
where Rattle has never been built, and it is what keeps the generator honest.

**3. The compiler.** `bazel build //:rsmith_xxxxxxxx` on the generated crate,
then run the executable and compare its stdout to the oracle. Outcomes are
classified, not just pass/fail: `PROOF_OPEN` (it compiled but left goals) is a
different animal from `BUILD_FAIL`, and both are different from
`COMPILER_CRASH` and from `RUN_MISMATCH`, the actual miscompile.

**4. The O3 build.** With `--o3-diff`, the same crate is built again with
`o3 = True` and run. The optimizing backend has to *prove* that it preserves
semantics, so a divergence between the two outputs is a proof that should not
exist. This is the judge pointed most directly at the part of Rattle that has
no counterpart in a C compiler.

**5. The mutants.** See below.

## Swarm testing

A generator that uses every feature on every seed spends its time on programs
that all look alike. With `--swarm`, the seed also picks the feature set: a
random two thirds of the operators, a random subset of the schemas, the depth,
whether branches and cross-function calls are allowed, and how often a
parameter carries a `requires` bound. The choice is recorded in the program's
notes and in `program.json`, so a finding says what was switched on.

```
$ ./rsmith stats --count 300 --swarm | head -3
300 programs, 12209 nodes, 40.7 nodes per program (smallest 4, largest 185)
```

`rsmith stats` builds a batch without compiling anything and reports what is in
it, down to a per-operator histogram and a list of operators that never
appeared -- because an operator that was never generated was never tested,
however long the campaign ran.

## Exact arithmetic on purpose

Csmith avoids overflow by routing arithmetic through `safe_add()` wrappers.
rattle-smith does the opposite: every expression node carries an interval, and a
bare `a + b` is emitted *only where the intervals already prove it cannot
overflow*. Then the compiler has to work it out for itself.

```rattle
let v10: u32 = (a9 % 32);          // interval [0, 31]
(!(v10 + v10)).saturating_sub(..)  //        [0, 62] -- so `+` needs no wrapping
```

A generated program is therefore a pile of small dares: each exact `+`, `-`,
`*`, `/`, `%`, `<<` and `>>` is an obligation the prover has to discharge, and
each one is true. Left to chance these are rare -- the ranges have to line up
-- so the generator tries them first and, when it does, picks the second
operand to suit the first. That took exact arithmetic from 88 occurrences per
300 programs to 603, without making a single one of them unfair. If `rustc -C debug-assertions=on` ever panics on the twin, the
analysis was wrong and the dare was unfair -- which is why that check exists.
The invariant is tested directly: `test_intervals_are_sound_on_random_programs`
re-evaluates every claimed interval against real inputs.

## The mutation oracle, and the canary in it

A fuzzer that only asks "did it build?" has a silent failure mode: a harness
that is wired up wrong reports a flawless compiler. So every batch also
contains programs the compiler is *required to reject*.

| mutant | what it is | must |
|---|---|---|
| `spec_shift` | the code is right, the specification is off by one operator or one constant | fail |
| `code_shift` | the specification is right, the code is off | fail |
| `weak_invariant` | every loop invariant replaced by `⊤` | fail |
| `claim_shift` | a relational bound the result provably cannot satisfy | fail |
| `canary_false` | `ensures { 0 ≡ 1 }` | fail |
| `canary_overflow` | `#[total]` with an unguarded `a + b` and no `requires` | fail |

If a mutant verifies, that is an unsoundness report. If a *canary* verifies,
the bug is in rattle-smith, not in Rattle, and the run is void -- which is the
point of carrying them.

A mutant only means something if it is a mutant. Two ways that failed in
practice, both found by reading the crate rather than trusting the verdict:
`spec_shift` and `code_shift` were being applied to `Relate`, whose contract is
*derived from its own code*, so changing the code recomputed the bound and the
program stayed correct -- reported as unsoundness, wrongly. And
`weak_invariant` was replacing the termination measure as well as the
invariant, which is a type error (`ℕ` expected, `Type 0` found) rather than a
weaker claim. Mutation is now restricted to schemas that state a spec, and the
measure is left alone.

A mutant that is rejected but *not* on a proof goal -- a canary that fails to
parse, say -- is reported as well, rather than quietly counted as a pass. It
proves nothing about the prover, and pretending otherwise is how a fuzzer fools
itself.

The classic trap here is the equivalent mutant: swapping `x | x` for `x & x`
changes nothing, so accepting it is correct, not unsound. rattle-smith can rule
that out exactly rather than statistically -- it evaluates both programs on the
real call sites plus 64 random inputs per function, and only files a mutant that
demonstrably computes something different.

## Saying less than the whole truth

Every schema above says `result ≡ <term>`. Some of the library's nicest
contracts do not: `isqrt` promises `result * result ≤ self × self < (result + 1)
* (result + 1)`, and `saturating_add` promises `self ≤ result × other ≤ result ×
result ≤ self + other`. Proving an inequality is not the same work as proving an
equation, so one schema only writes inequalities:

```rattle
#[total]
pub fn rel1(a2: u32, a3: u32) -> u32
    requires { a2 < 100 }
    ensures bounds { result ≤ 9043 × result < 9044 × result ≤ a3 }
{
    let v4: u32 = (a2.midpoint(a2) % 41958).wrapping_shl(20);
    let outcome: u32 = (v4.abs_diff(a3) % 9044);
    outcome
}
```

There is no `specs/` definition for it at all -- the contract is written out in
the clause. The claims come from two places, and every one of them is true by
construction:

- **the interval analysis**, which already knows a sound `[lo, hi]` for every
  expression, so the generator can simply assert it and leave the prover to
  work it out;
- **a second table of operator facts**, twelve of them, each with a
  justification: `a % k` is below `k` and never above `a`, `a & b` cannot exceed
  either operand, a midpoint lies between its ends, `saturating_add` is at least
  each of its arguments -- that last one quoted from the library's own
  `ensures bounds`.

A fact about something a clause cannot see is dropped rather than written down:
a clause sees the parameters and `result`, never a let-bound local, so
`min(a, v4)` still supports `result ≤ a` and quietly forgets `result ≤ v4`.

The twin checks all of it. Each claim becomes a `debug_assert!` in the Rust
copy, so the `-O0` build tests every contract against real values *before* the
prover is ever asked to establish it -- and a test plants a deliberately false
claim to confirm those assertions have teeth.

Mutating one of these needs more care than an off-by-one. An interval is not
necessarily tight, so weakening `result ≤ hi` to `result ≤ hi - 1` may well
still be true, and the compiler would be right to accept it. The `claim_shift`
mutant instead contradicts the *opposite* bound -- adding `hi + 1 ≤ result` to a
contract that already says `result ≤ hi` -- which no input can satisfy.

## Counting, and terminating

A `for` over a slice terminates by construction. A `while` does not, so in total
code it needs a measure -- and `i = i + 1` needs its own proof that it cannot
overflow, which follows only from the invariant:

```rattle
#[total]
pub fn count5(limit3: u32, seed4: u32) -> u32
    requires { limit3 < 64 }
    ensures { result ≡ specs.count5_spec limit3 seed4 }
{
    let mut i1: u32 = 0;
    let mut acc2: u32 = seed4;
    while i1 < limit3 {
        acc2 = (acc2.saturating_add(i1) ^ acc2.min(i1));
        i1 = i1 + 1;
    }
    acc2
}
```
```antt
abbrev pub count5_go : ℕ → ℕ → ℕ → ℕ
count5_go zero _ acc2 = acc2
count5_go (suc n) i1 acc2 = count5_go n (i1 + 1) (bit_xor (min (acc2 + i1) ((2 ^ 32) - 1)) (min acc2 i1))
```
```antt
count5 = record {
  loop-i1 = λ now. (now.i1 ≤ now.limit3) × (count5_go (now.limit3 - now.i1) now.i1 now.acc2 ≡ count5_go now.limit3 0 now.seed4);
  loop-i1-measure = λ now. now.limit3 - now.i1;
}
```

AnTT recursion is structural, so the specification counts *down* on a ℕ instead
of up to the limit -- which is also what makes the invariant propagate, since
`go (limit - i) i acc` is the same term before and after a step. The bound is
part of the invariant because nothing outside the loop says `i` stays small.

## Changing things

A `&mut` is the one place a contract has to talk about change, so one schema
does nothing else:

```rattle
#[total]
pub fn bump4(p1: &mut u32, by3: u32)
    ensures { p1.new ≡ specs.bump4_spec p1.old by3 }
{
    let old2: u32 = *p1;
    *p1 = (old2.saturating_sub(by3) & (!old2));
}
```

Reading the old value into a local keeps the code and the specification the same
shape, and keeps `*p1` out of the middle of an expression.

## Signed integers

An `i32` is a `ℤ` in a contract, with its own operators, and the library states
its wrapping arithmetic through `specs.int.wrapped`, which a generated crate has
to import from `Rattle.core.specs.Numbers.Int`:

```rattle
#[total]
pub fn signed1(s2: i32, s3: i32) -> i32
    ensures { result ≡ specs.signed1_spec s2 s3 }
{
    let w5: i32 = s3.wrapping_mul(s3.wrapping_add(s2));
    w5.wrapping_add(7i32)
}
```
```antt
abbrev pub signed1_spec : ℤ → ℤ → ℤ
signed1_spec s2 s3 = (wrapped 32 ((wrapped 32 (s3 *ℤ (wrapped 32 (s3 +ℤ s2)))) +ℤ (pos 7)))
```

Two restraints, both because we have not confirmed the spelling: literals stay
non-negative, since `pos` lifts a ℕ into a ℤ and we do not know how its
counterpart is written (values still go negative at run time, through the
wrapping operators); and comparisons on `i32` are not generated, because `<ℤ` is
a proposition and we have not found the `Bool`-valued form that `cond` needs.
Exact signed arithmetic needs a two-sided `requires`, which is `--signed-bounds`
(implied by `--wild`), since that clause's syntax is also unconfirmed.

Getting `i32` into the checksum is the one place a contract was not enough:
`main` folds a signed result in through `cast_unsigned`, which reinterprets the
32 bits rather than sign-extending them. The oracle did not, at first, and the
Rust twin caught it -- the low 32 bits of the checksum matched and the rest did
not. That is exactly the bug class the twin exists for, and it was ours.

## The schemas

Nine shapes, each aimed at a different part of the language rather than at a
different kind of arithmetic. `rsmith stats` reports them, and what they
exercised:

| Schema | What it is for | Contracts |
|---|---|---|
| `pure` | straight-line `u32`, inlined spec: the contract shape itself | yes |
| `signed` | the same over `i32`, so ℤ, `wrapped 32` and `pos` | yes |
| `fold` | a `for` over a slice, with a self-propagating left-fold invariant | yes |
| `filter` | a list-valued result, which needs a generated induction lemma | yes |
| `count` | a `while`, so a termination measure and a ℕ-recursive spec | yes |
| `mutate` | `&mut`, the one place a contract talks about change | yes |
| `relate` | a contract that states a *property*, not a value | yes |
| `shape` | nested data: struct, enum, tuple, array, `Box`, generic | no |
| `flow` | statements: mutable locals, branches that assign, loops, shadowing | no |

The last two have no AnTT spelling for what they build, so they only appear in
a crate that writes no contracts -- which is the right trade when the hunt is
for crashes and miscompiles rather than for proofs.

```
features
  division by a literal  535      requires clause        102
  loop invariant         229      signed (ℤ) contracts    89
  exact arithmetic       163      &mut (old/new)          86
  induction lemma         83      termination measure     63
```

## Taking the shapes from a compiler that already broke

Random generation over one's own imagination plateaus. The Move compiler v2 has
a regression corpus of about 2,490 tests whose directory names map onto compiler
phases and whose *filenames* are a catalogue of what actually broke it. Mining
it was worth more than another thousand seeds.

The biggest cluster -- roughly 130 tests across `variable-coalescing`,
`unused-assignment`, `uninit-use-checker` and `flush-writes` -- describes
something this generator structurally could not write:
`if_assigns_else_doesnt`, `assign_both_branch`,
`branch_assigns_then_moves_then_assigns`, `param_reassigned`,
`unused_call_assign_shadow`, `assignment_in_loops`, `struct_assign_swap`. Every
schema here was SSA-style: each name bound once, no reassignment, no shadowing,
every branch an *expression*. Register allocators and copy propagators break on
the opposite, so the `flow` schema now writes exactly that. The `*_unfoldable`
suffix in that corpus is a hint too -- those tests defeat constant folding on
purpose so the checker has to reason -- so branch conditions depend on runtime
input.

`cyclic-instantiation-checker/recursive_type_instantiation.move` matched
Rattle's own warning about a type that "contains itself or nests too deeply",
and became two probes. Both corrected an assumption; see section G of
`calibration.md`.

## Generating, not stamping

An earlier version of this generator drew each function body from a fixed list
of patterns at a fixed depth. Measured, that produced a mean statement nesting
of **1.49** and **4.5** statements per body -- closer to filling in a template
than to generating. Csmith has no templates: it grows statements and
expressions recursively from a probability table, so one function can be a
hundred lines of nested loops and branches.

`block()` now recurses, and a loop can hold a branch that holds a loop:

| | before | after |
|---|---|---|
| statement nesting | mean 1.49, max 5 | mean **2.31**, max 4 |
| statements per body | mean 4.5, max 6 | mean **25.1**, max 89 |

Recursion immediately found two scoping bugs that the flat version could not
reach. A `let` inside a nested block is scoped to that block in both dialects:
the generator was leaking the *name* outward, and the interpreter was leaking
the *value*. The second was subtle enough to be worth stating in full -- a loop
earlier in the block may legitimately assign the outer variable, so restoring it
from a snapshot taken at block entry threw that assignment away. The outer
binding has to reappear holding what it held at the moment it was shadowed.

## Shared state

Csmith's functions reach each other through global variables, which is why its
checksum is sensitive to almost any wrong decision. Every function here used to
be an island: numbers in, a number out, no effect on anything else, so the
checksum could only catch a wrong return value.

`AtomicU32` statics fix that, spelled identically in both dialects (and
`const_eval = True` on the crate, because a static that calls the library needs
it):

```rattle
static G0: AtomicU32 = AtomicU32::new(0);

G1.store((!(G1.load(Ordering::Relaxed) >> 31)), Ordering::Relaxed);
```

The checksum folds each static's **final** value, so a store that is dropped or
reordered shows up in the output, and the *order* of the calls now matters to
the answer. Threading that state through the oracle found two places it had to
reach: the per-call values in `oracle.json`, and -- the one that actually broke
-- a cross-function call made from inside an expression, which was evaluating
the callee against no shared state at all.

## A sound interval analysis is not a proof

The interval analysis licenses every exact operator the generator emits, and it
is sound -- there is a test that re-checks each claimed interval against real
inputs. That is not the same as being *provable*, and proved builds are where
the difference shows up.

Two ways it bit, both found by the compiler rather than by inspection:

- A bound on `a | b` taken from the mask of the wider operand. True, free for
  the analysis, and out of reach for the tactic: `grind` answered with an
  impossible counterexample, which is the documented sign of a missing fact
  rather than a false goal. Such bounds no longer go into contracts.
- An exact `-` justified through six chained steps. The analysis reasons across
  a whole expression tree; the tactic reasons locally. The generator now states
  each local's bounds with `prove!` where they are still one step from what is
  known, which is what the guide tells you to do, and a six-hint body closed a
  goal that was previously unreachable.

The rule this leaves behind: wherever the generator uses global reasoning to
license a local obligation, it has to hand that reasoning over -- as a
`prove!`, as a lemma, or by not making the claim.

## Bring-up: probe before you fuzz

Fuzzing a compiler you have never built is a good way to collect four hundred
copies of the same mistake. Every program here rests on the same thirty-odd
guesses about Rattle, and if one of them is wrong then every seed fails
identically.

So `rsmith probe` runs twenty-five minimal crates, one per assumption, each
reporting what a rejection would mean:

```
HOLDS  fold_invariant   [D] `loop-x`, `now.x-iterator`, `now.items.now` and
                            `now.init_acc` are the right names
BROKEN signed_bound     [C] `requires { pos 0 ≤ℤ s × s ≤ℤ pos 1000 }` parses
       -> BUILD_FAIL
       means: this one is a guess, and `--signed-bounds` stays off; wrapping
              i32 arithmetic is unaffected

14 held, 1 broken, 1 skipped
sections of calibration.md to revisit: C
```

Sixteen of them come out of the generator under a narrow configuration,
so they exercise the same emitters a real seed does, and each is checked against
the Rust twin first -- a probe has to be a *sound* program before it is fair to
ask whether it is a *provable* one. The last one is the canary: a function
claiming `0 ≡ 1`, which must be rejected *on a proof goal*. If it is accepted
the prover is unsound; if it is rejected for some other reason, the harness is
misreading the output and every mutant verdict in a campaign is worthless.

### Four of them are questions, not claims

The hardest guesses in this whole tool are names: is the goals record really
`f-needs`, is the ensures goal really called `returns`, and what exactly is the
`if` step called, given the skill's instruction to *never guess a name, copy
it*. Rather than guess harder, four probes ask:

| Probe | How it asks | What comes back |
|---|---|---|
| `ask_needs` | imports `rattlesmith-asks-zzz` from the crate's `needs` | "importing `f-zzz` lists names that begin alike" |
| `ask_fields` | `record { rattlesmith-asks-zzz = tt }` | "`record { zzz = tt }` lists a record's fields" -- so, the goals |
| `ask_known` | `grind only (known.rattlesmith-asks-zzz)` | "a wrong field lists them all" -- including the real `if-..` step name |
| `ask_unfinished` | `λ known. ?` in place of the proof | the guide's own answer: what belongs there, with its facts |

All four are *supposed* to be rejected; the answer is the error text, which is
kept whole under `probes-log/`. They turn bring-up from guessing into asking,
and they are how the branch answers get written: once `ask_known` prints the
step name, `elim known.if-..` can be emitted instead of left open.

## Quick start

```sh
./rsmith doctor                     # what this machine can judge
./rsmith probe                      # check the assumptions, one crate each
./rsmith table                      # the operator table, and how much it is trusted
./rsmith zoo   --seed 11            # print a program
./rsmith zoo   --seed 11 --dialect antt   # ...and its specs, invariants and proofs
./rsmith gen   --seed 11 --out /tmp/c     # write the crate + twin + oracle.json
./rsmith selftest --count 120       # check the generator against rustc (needs no Rattle)
./rsmith run   --seed 11            # one seed through every judge
./rsmith fuzz  --count 500 --jobs 8 # a campaign; findings filed by fingerprint
./rsmith reduce --seed 11           # shrink a failure, oracle and all
./rsmith stats  --count 300 --swarm # what a batch contains, without building
./rsmith goals                      # aggregate the open goals a campaign hit
./rsmith run --program <dir>/program.json   # replay a saved program
python3 -m unittest discover -s tests
```

Useful knobs: `--swarm`, `--wild` (also use operators whose contract spelling we
only guessed), `--o3-diff`, `--depth`, `--functions`,
`--schemas pure,fold,filter,signed,mutate,count`, `--no-branches`, `--signed-bounds`,
`--spec-style let`, `--o3`, `--mutate N`, `--engine bazel|rattle|none`.

Every crate carries a `program.json` beside its sources. A seed only reproduces
a program while the generator is unchanged, and a *reduced* program has no seed
at all, so the program itself is the artifact; `rsmith run --program` replays
one. Reading it back re-runs the interval analysis, so a file that claims an
exact `a + b` on unbounded arguments is refused rather than quietly becoming an
unfair test.

A campaign puts its crates in one Bazel module **per worker**, as packages
(`//seed-00000007/base:rsmith_00000007`), with one disk cache shared by all of
them. Two details, both learned the hard way rather than guessed:

- A module per *crate* would rebuild `library/std` once per seed, which is the
  difference between a campaign that finishes and one that does not.
- A single module shared by every worker would be worse than it looks, because
  Bazel takes a lock per workspace: `--jobs 8` would serialise into one. A
  workspace per worker keeps them parallel, and the disk cache still carries
  every built artifact between them.

`--separate-modules` restores the fully isolated layout, and `rsmith gen` always
writes a self-contained module, since that crate is meant to be kept or sent to
someone. Run `rsmith probe` before a campaign: its first build is the one that
compiles the library, so it doubles as warming the cache.

Findings land in `~/.cache/rattle-smith/findings/<fingerprint>/` with the crate,
its mutants, `report.json` and every seed that produced the same fingerprint.
A fingerprint is the outcome plus a hash of the first few error lines with
paths, line numbers and large literals normalised away, so a campaign reports
"four distinct bugs", not "four hundred failures". Each folder also keeps the
full build output under `logs/` and the goal names parsed out of it in
`goals.txt`; `rsmith goals` aggregates those across a campaign into a list of
what the prover or our proof skeleton could not do, ordered by how many seeds
hit each one.

## State of play, honestly

The compiler is built (`bootstrap.sh`, about 90 minutes on 32 cores, stages 4
and 5 byte-identical) and every judge has run.

**What the compiler did.** Across roughly 16,000 generated programs: no crash,
no abort, no miscompile, no divergence between the dev build and the verified
O3 build, and no mutant accepted. In proved mode its diagnostics did the
debugging: it prints the exact proof skeleton it wants, including the real goal
name, and `grind`'s printed values distinguish "a fact is missing" from "your
claim is false" -- which is what resolved most of the list below.

**The mutation result, which is the one worth having.** One campaign of 600
proved seeds built **2,638 mutant crates and the prover rejected every one**:

| kind | built | what it attacks |
|---|---|---|
| `canary_overflow`, `canary_false` | 595, 594 | the harness itself |
| `weak_invariant` | 403 | a loop invariant weakened to `⊤` |
| `spec_shift`, `code_shift` | 373, 370 | spec and code pulled apart |
| `stalled_measure` | 191 | a measure that cannot decrease |
| `claim_shift` | 68 | a bound no input satisfies |
| `weak_requires` | 44 | an assumption the body leans on, removed |

Both canaries green across ~1,200 builds is what makes the other 1,400 verdicts
mean anything: it shows the harness recognises a correct rejection rather than
counting any failure as one.

**What rattle-smith did.** Thirty-one bugs, all of them ours. The twin caught
most; proved builds caught the rest. Two patterns are worth carrying into any
future work on this, and both are written up in `calibration.md`:

- **Fix at the point of production, not at each use site.** The
  library-call-under-`cond` problem was fixed three times in three places before
  being fixed once in `expr`, where every boolean is built.
- **Never verify a fix through a path that depends on the fix.** Four checks
  here shared an assumption with what they checked. One reported 1,052 clean
  bindings while reading the very field it was meant to confirm was propagated.

**Where the testing is weakest.** Every `PROOF_OPEN` finding so far has been the
generator claiming more than it could justify, never a compiler defect, so
proved mode has mostly measured this tool. The axis that can actually catch the
prover is mutation, and that is the table above.

## Wild ideas, not built yet

- **Fuzz the x86 model against real silicon.** The repo ships an executable
  formal model of x86 and Linux that boots a kernel. Generate a program, run the
  verified executable on the model and on a real x86-64 box, and diff. A
  disagreement is either a model bug or a CPU erratum, and both are collector's
  items.
- **Differentially check the proof terms.** AnTT proof terms are data. Generate
  a program, keep the proof, mutate the *term* instead of the program, and check
  that the kernel rejects every mutant -- a fuzzer for the proof checker rather
  than the compiler.
- **Chase O3.** Generate programs whose verified `o3 = True` build and `o3 =
  False` build must print the same checksum. The backend has to prove it
  preserves semantics, so a divergence means a proof that should not exist.
- **Relational contracts, the hard half.** The `relate` schema states bounds and
  order relations. What it cannot yet state is a property that *mentions
  `result` more than once* -- `isqrt`'s `result * result ≤ self`, or
  `IsNextPowerOfTwo` -- which needs the generator to work backwards from a
  property to an implementation, rather than forwards.
- **Floats.** `f64` arithmetic carries a NaN-freedom obligation that the default
  tactic does not know about, which makes it the next interesting column in the
  table. (`i32` is in, as of this round.)
- **Several crates.** A generated library plus an app that imports its specs
  would test the crate boundary: contracts across crates, `lemmas/`, and the
  `Rattle.NAME.specs` import paths that a single crate never exercises.
- **Grow the schema zoo.** Binary search with its `requires`, `Model`
  invariants and ghost fields, `Mutex<T, Leveled>` programs where deadlock
  freedom is the thing under test.
- **Calls inside expressions.** A call is still a statement-level thing, so a
  callee's effect on shared state never interleaves with the evaluation of the
  expression around it.
- **Destructuring.** `let Pair { x, y } = p;` is how a linear value is consumed,
  the Move corpus has `assign_unpack_references` and `unused_in_pattern`, and
  nothing here generates it.
- **Swarm testing.** Per-seed random feature subsets, which is where Csmith got
  a good chunk of its yield.

## Testing the harness without a compiler

The engine takes hours to build and does not exist on every machine, which left
the most consequential paths in the driver never once executed: does an accepted
mutant actually get reported as unsoundness, is a wrong checksum caught, is a
crash told apart from a rejection, is the executable even found in the
workspace. `tests/fake_bazel` stands in for `bazel` and pretends, on request,
to build cleanly, to miscompile, to leave open goals, to fail, to panic, or to
hang; `tests/test_pipeline.py` drives `judge()` through each.

It earned its place immediately. With `--run always` on a machine that is
neither x86-64 Linux nor has qemu, the driver built a run command out of
`[None]` and threw -- which would have taken a campaign worker down with it on
the first real run. Now `runner_for()` returns `None` when it cannot run
something, and a test asserts that no invented runner ever comes back.

## Layout

```
rattlesmith/ops.py       the operator table: Rattle, Rust, AnTT, Python, interval, tier
rattlesmith/ir.py        the IR, and the oracle that evaluates it
rattlesmith/gen.py       the seeded, type-directed, interval-aware generator
rattlesmith/emit.py      IR -> Rattle source, IR -> Rust source
rattlesmith/antt.py      IR -> specs, loop invariants, lemmas, proof skeleton
rattlesmith/crate.py     the crate on disk: Bazel module, sources, oracle.json
rattlesmith/mutate.py    programs that must be rejected, and the canaries
rattlesmith/harness.py   running the toolchains, classifying, fingerprinting
rattlesmith/reduce.py    shrinking a failure while keeping its oracle correct
rattlesmith/probe.py     one minimal crate per assumption, for bring-up
rattlesmith/stats.py     what a batch contains, per operator and per feature
rattlesmith/wire.py      programs as JSON, so a finding outlives its seed
rattlesmith/drive.py     the campaign
rattlesmith/cli.py       rsmith
tests/fake_bazel         a stub engine, so the driver is testable without one
```

No dependencies, Python 3.9, one seed per program. A bug report is a seed, a
config and a fingerprint.
