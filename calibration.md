# Calibration

Everything rattle-smith believes about Rattle, where the belief came from, and
what would settle it. The Rattle compiler was not built on the machine where
this was written, so the Rattle-facing half is written against the repository's
documentation and its library's own contracts. None of the guesses are silent:
each one is listed here and tiered in `./rsmith table`.

The fastest way to settle all of this is the probe suite, which is sixteen
minimal crates, one per row below:

```sh
./rsmith probe                 # every assumption, with what a failure means
./rsmith probe --only fold_invariant,filter_lemma
./rsmith probe --only ask_needs,ask_fields,ask_known,ask_unfinished
```

The last four do not test an assumption; they ask the compiler for the names
this file is guessing at, by importing a name that does not exist, by naming a
record field that does not exist, and by writing `?` where a proof goes. Their
rejections are kept whole under `probes-log/`, and most of sections D and E can
be filled in from them without reading anything else.

Each row's **Settled by** column is what that probe watches for. For a single
crate by hand:

```sh
./rsmith gen --seed 11 --out /tmp/c
cd /tmp/c && bazel run //:rsmith_0000000b.dev 2>&1 | grep -E '^error|^    goal'
```

`.dev` rechecks incrementally and prints each open goal with the facts it may
use, which is exactly the feedback this file is waiting for. `rsmith goals`
collects those names across a whole campaign, and every finding keeps the full
build output under `logs/`.

## A. Operator semantics

| Belief | Source | Settled by |
|---|---|---|
| `wrapping_{add,sub,mul}`, `saturating_{add,sub}`, `wrapping_shl` spell out as in the table | copied from `library/core/src/num/unsigned/arithmetic.rt` and `shifts.rt` | nothing -- these are quoted, not guessed |
| `a & b` is `bit_and a b`, `!a` is `2 ^ 32 - 1 - a`, `a >> k` is `a / 2 ^ k`, `a << k` is `a * 2 ^ k % 2 ^ 32` | `skills/rattle/SKILL.md`, "How clauses see values" | any `pure*` function that uses them verifying |
| `min`/`max` on a `u32` are the prelude's `min`/`max` | the prelude import list in the same skill | same |
| `count_ones` is `popcount` | guessed | `--wild` only; expect this one to be wrong |
| `i32` wrapping is `wrapped 32 (a +ℤ b)` | copied from `library/core/src/num/signed/arithmetic.rt:15` | the contract text is quoted; see the import row below |
| `wrapped` is imported as `from Rattle.core.specs.Numbers.Int use wrapped` | `wrapped` is defined at `library/core/specs/Numbers/Int.antt:75`, and other crates import core specs as `Rattle.core.specs.Numbers.Elementary...` | an import error naming `wrapped` |
| `cast_unsigned()` is total, needs no proof, and is `unsigned 32 self` | `library/core/src/num/signed/signs.rt:14` | `main` verifying; it is the only `i32`→`u32` bridge we use |
| `abs_diff` is `(a - b) + (b - a)` and `midpoint` is `(a + b) / 2` | copied from `arithmetic.rt:195` and `:202` | the `abs_and_mid` probe. `midpoint`'''s sum is exact in ℕ and would not fit a `u32`, so the prover has to see that the implementation cannot overflow |
| `count_ones`/`rotate_left` import from `Rattle.core.specs.Numbers.Bits` | the contracts are quoted from `bits.rt`; the path follows the same shape as `Numbers.Int` | the `bits_import` probe |
| An exact `+`/`*` leaves an overflow obligation that `auto` can discharge from the surrounding `%` and `requires` bounds | `docs/GUIDE.md`, "Operators need proofs" | whether `add_exact`-heavy seeds come back clean or as `PROOF_OPEN` |
| `a << k` drops high bits rather than requiring that none are lost | the guide lists only the amount as an obligation, and the skill's table gives a `% 2 ^ 32` value | same |
| `u32 as u64` needs no proof and is the identity in a contract | both are `ℕ` | same |

If a `documented` row turns out to be wrong, it is as likely to be a
documentation bug as a compiler bug. Either is worth filing; fix the table and
keep the seed.

## B. Crate layout

| Belief | Source | Settled by |
|---|---|---|
| An out-of-tree module needs `bazel_dep(name = "rattle")` plus `local_path_override` | `rattle/tests/outside/MODULE.bazel` | `bazel build` resolving at all |
| The Bazel target name *is* the crate name, so `Rattle.<target>.specs` resolves | `docs/GUIDE.md`, "The crate's name is defined in its Bazel file" | an import error naming the crate |
| `deps = ["@rattle//library/std"]` is enough for the skill's import block, `Vec`, and the `Lemmas.Unsafe.Elements` lemmas | the skill's own crate example uses exactly this | a missing-name error on one of those imports |
| `src/main.rt` + `specs/Lib.antt` + `proofs/{Lib,Invariants}.antt` is the layout | the guide's table | — |

## C. Contracts and attributes

| Belief | Source | Settled by |
|---|---|---|
| `#[total]` + `ensures { result ≡ specs.f_spec a b }` is the right shape for a pure function | the guide's `max` | — |
| `main` must be `#[unconfined]` to use `println!` | the guide says so explicitly | — |
| A helper with a `for` loop and no functional contract (`fold_slice` in the prelude) needs no invariant | "a `for` usually doesn't" need a measure, and it has nothing to prove | whether `fold_slice` shows up with an open goal |
| `requires { a < 100 }` on a `u32` parameter reads as `ℕ` and is dischargeable at a literal call site | the guide's clause table | a goal at a call in `main` |
| A clause may state inequalities joined by `×`, with no `specs` definition | the library's `saturating_add` has `ensures bounds { self ≤ result × other ≤ result × result ≤ self + other }` | the `relational` probe |
| A clause sees the parameters and `result`, never a let-bound local | the guide lists exactly those names | a goal mentioning an unknown name; the generator already drops such facts rather than writing them |
| A `&mut` contract reads `x.new ≡ specs.f_spec x.old by` | the guide's `push` example uses `self.new ≡ self.old ++ [ value ]` | the `mut_contract` probe |
| Reading `*x` into a local before writing it back is allowed under the borrow checker | ordinary Rust, and Rattle's borrow checker follows Polonius | a borrow error in the `mutate` schema |
| Several `requires` clauses may be listed one per line | the reference's contract grammar | a parse error |
| A two-sided bound on an `i32` reads `requires { pos 0 ≤ℤ s × s ≤ℤ pos 1000 }` | `≤ℤ`, `pos` and `×` are all in the prelude import list, but this combination is a guess | `--signed-bounds` runs; it is off by default for this reason |

## D. Loop invariants -- the least certain part

| Belief | Source | Settled by |
|---|---|---|
| A `for &x in items` loop's field is `loop-x` | "A loop is named after its `for` variable" | the field list that a wrong name prints |
| `now.x-iterator` is what the loop has left, at the loop head | the skill's `below` example | the invariant going through |
| A plain by-value parameter is `now.p` inside an invariant | the skill's example reads `now.limit` for a parameter | same |
| A `&[u32]` parameter is `now.items.now` | "A `&` variable is `now.xs.now` in an invariant" | same |
| A left fold's invariant `spec acc rest ≡ spec init all` propagates with no lemma | it is the same term before and after a step, by definition of the spec | whether `fold*` verifies with nothing but the default tactic |
| A filter needs `out ++ spec rest ≡ spec all` plus an induction lemma for `++` | copied from the skill's `small`/`below` pair | whether `keep*` verifies |
| A function with no loop needs no entry in `Invariants.antt` | the skill only shows looping functions there | a missing-field error on `f-given` |
| A `while` loop is named after the first variable in its condition, so `while i < limit` gives `loop-i` | the skill says exactly that | the field list a wrong name prints |
| A `while` in total code needs `loop-i-measure`, and `now.limit - now.i` is one | "In total code, a `while` or a `loop` also needs `loop-i-measure`" | whether `count*` verifies |
| An invariant may be a conjunction written with `×` | `×` is "and" per the guide, and the bound has to travel with the fold fact | a parse error, or an open goal on `i = i + 1` |
| `i + 1` in the code and `suc i` in a ℕ-recursive spec are joined by `grind` | "`suc i` and `i + 1` aren'''t equal by `refl`. `grind` joins them" | an open goal that prints both forms; the fix is the `ap`/`omega` step the skill gives |

If `f-given` turns out to be required for loop-free functions too, `antt.py`
grows one line: emit `f = record {}` for them.

## E. Proofs

| Belief | Source | Settled by |
|---|---|---|
| `mod proofs ⦃this_target : ThisTarget⦄ where` with the two header lines | the guide and the skill agree | — |
| `pub ruleset default_tactic = (auto, ..)` replaces `use auto as default_tactic` | "a rule set of just `auto`" is the same thing | — |
| A lemma cited by the rule set must be defined above it | "It has to be `pub`, and above that line" | — |
| `with_elements`, `with_lists`, `with_powers` come from `Rattle.core.specs.Lemmas.Auto` | the skill's table of what to add for which goal | an import error |
| `let x : ℕ = e in ..` is valid inside an `abbrev` body | the skill uses `let step : a ≡ b = .. in ..` inside a proof | whether the ~20% of pure specs that exceed the inlining cap parse |
| The default tactic does **not** split an `if`, so a generated `select` may leave a goal | "After an `if` or a `match` joins, split on it" | `PROOF_OPEN` on branchy seeds; `--no-branches` is the workaround while it is open |

When a branchy seed does leave a goal, the answer has a known shape --
`elim known.if-a-b.branch [ inl way ↦ grind_qf | inr way ↦ grind_qf ]` -- and
`antt.py` can emit it once the real step name is known. The generator already
knows which two operands the condition compares, which is what the name is
built from.

## F. Not generated, and why

These are deliberate gaps, not oversights. Each is a line of generator work
once the spelling is confirmed.

| Not generated | Why |
|---|---|
| Negative `i32` literals | `pos` lifts a ℕ into a ℤ; we have not found how its counterpart is written. Values still reach negatives through the wrapping operators. |
| Comparisons on `i32` | `<ℤ` is a proposition, and `cond` needs a `Bool`. We have not found the `Bool`-valued form. |
| `f32`/`f64` | Arithmetic carries a NaN-freedom obligation that the default tactic does not know about. |
| `count_ones` and friends | The spec names are guesses; `--wild` only. |
| Narrowing casts (`as u8`) | Provable when the interval fits, but we have not confirmed that the obligation reads the way we expect. |
| Branch answers (`elim known.if-a-b.branch [..]`) | The step name is built from the condition's operands, which the generator knows -- but the skill says never to guess a name, so this waits for one real run. `--no-branches` sidesteps it meanwhile. |

## F2. Open questions

- Does `&data` coerce from `Vec<u32>` to `&[u32]` at a call, or is `&data[..]`
  needed? The skill says a `Vec` reaches a slice "through the step `deref`",
  which reads like a coercion. If not, `emit.py` changes one string.
- Is `vec![a, b, c]` available in plain Rattle, or only in the Rust dialect?
  Falling back to `Vec::new()` plus `push` costs three lines.
- Does `println!("checksum {:016x}", h)` support that format spec?
- Is an unused `let` of a `Copy` type allowed in plain Rattle? It should be --
  linearity is about types that are not `Drop` -- but the reducer leans on it.
- Does a `u32` `requires` bound actually let `auto` discharge an exact `+`, or
  does it need `omega` in the rule set?
- A pure spec is inlined into one closed term unless that term would exceed 400
  nodes, in which case it falls back to a `let` chain (about one spec in five).
  `--spec-style let` forces the chain everywhere, which is the quickest way to
  find out whether the chain or the big term is the problem.

## F3. What the prover needs, measured

Settled by running 400 proved builds rather than by reading.

| Finding | What it means |
|---|---|
| `⟦result ≤ 127⟧` left open on a relational bound over `bit_or`/`bit_xor` | The claim is true (`a8 < 100`, the result reduces to `a8`), but establishing it needs bit-level reasoning. The skill names the remedy -- `digit_laws` and `bit_laws` from `native.Bits` -- and adding them to the rule set closed the goal. The generator now includes them whenever a program can reach such a goal. |
| The compiler prints the answer it wants | On an open goal it prints the exact import, the goal's name (`f-GOAL-goal`) and a `grind_qf` skeleton. That is the shape to emit if a rule set ever stops being enough. |

Two mutants were not testing what they were meant to, and both were ours:

- **`weak_invariant` replaced the measure too.** A measure is a `ℕ`, not a
  proposition, so `λ now. ⊤` there is a type error: "the two types are `ℕ`
  (expected) and `Type 0` (found)". The mutant failed to typecheck and so said
  nothing about the prover. It now weakens only the invariant.
- **`spec_shift` and `code_shift` were applied to schemas with no spec.**
  `Relate` states its contract in the `.rt`, derived from its own intervals, so
  changing the code recomputes the bound and the program stays correct;
  `Shape` and `Flow` state no contract at all. Both mutants compiled, correctly,
  and were reported as compiler unsoundness. Mutation is now restricted to
  schemas that state a spec, and `claim_shift` carries the relational axis.

## F4. Why a true claim can still be unprovable

Three rounds of proved campaigns produced one recurring class, and every
instance was the generator asserting something whose justification it kept to
itself. None was a compiler defect; the diagnostics located each one.

| What the generator did | Why it does not prove | What was done |
|---|---|---|
| Bounded `a \| b` by the mask of the wider operand | A bit-counting argument. `grind` answers with an *impossible* counterexample (`min-v8.result = 131072`, outside that variable's range), which the skill says to read as a missing fact rather than a false goal | Interval-derived claims are dropped when the interval was reached through any bit operation (`ir.BIT_DERIVED`); operator facts stay, since those rest on the library's own `ensures` |
| Justified an exact `-` through a six-step chain (`v17 → v18 → !v18 → v19`) | The analysis reasons across a whole tree; the tactic reasons locally and will not chain that far | Each local's bounds are stated with `prove!` where they are still one step from what is known. The guide prescribes exactly this. Six hints turned an unreachable goal into a clean build |

| Licensed an exact `*` with a bit-derived bound, having already stopped *claiming* and *hinting* that bound | The obligation `(v8 * wrapping_mul) < 2 ^ 32` then rested on a fact nothing in the crate supplied -- and suppressing the hint made it harder to diagnose, not easier | Range-licensed operators (`add_exact`, `sub_exact`, `mul_exact`, and the signed twins) are refused outright when any operand's interval is bit-derived. Locally-licensed ones (`mod_k`, `shr_k`) are untouched: their obligations do not depend on operand ranges. Cost: exact arithmetic falls from about 98 to 72 occurrences per 120 programs |
| Put a library call in a filter's predicate | Inside the spec's `cond` that leaves a callee `ensures` to relate, which the tactic does not do. `x < 1000` closes; `count_ones(x) < x % 8799` leaves `loop-x1-preserved` open | Those operators stay in the emitted values and out of predicates. The real step name, `if-count_ones-x1`, also confirmed the `if-<lhs>-<rhs>` scheme as *observed* rather than guessed |

The useful general shape: **a sound interval analysis is not a proof.** Anywhere
the generator uses global reasoning to license a local obligation, it has to
hand that reasoning over -- as a `prove!`, as a lemma, or by not making the
claim at all.

Two diagnostic habits worth keeping, both from the compiler's own output:

- It prints the proof skeleton it wants, including the import and the goal's
  real name. Copy it; never guess it.
- `grind` prints values. Impossible ones mean a missing fact; real ones mean
  the claim is wrong. That distinction decided several of the rows above.

Anything that lands under a `cond` in a specification has to be free of library
calls: a `select`'s condition, a filter's predicate, a filter's emitted value, a
branch in a flow body. Each one puts a callee `ensures` beneath the `cond`, and
relating the two there is a step the tactic does not take. That was fixed three
times in three places before being fixed once in `expr`, which is where every
boolean is produced. **Fix at the point of production, not at each use site.**

And one lesson about fixing, not diagnosing: the bit-derived bound was patched
three times -- first out of contracts, then out of hints, and only then out of
the licence for exact arithmetic. The first two made the third harder to find,
because they removed the evidence while leaving the cause. A partial fix to a
soundness-shaped problem is worse than none.

The other habit worth naming: **never verify a fix through a path that depends
on the fix.** Four checks here shared an assumption with what they checked --
probes that reported `HOLDS` without reaching their question, mutants that could
not fail, and a `bit_derived` check that read the very field it was meant to
confirm was propagated, reporting 1,052 clean bindings while testing nothing.

## G. Types that eat themselves

Settled by running them, not by reading. Both corrected an assumption, and the
probes now assert the real behaviour.

| Belief | What actually happens |
|---|---|
| A generic function that instantiates itself at a bigger type (`grow<T>` calling `grow<Wrap<T>>`) must be refused | **It compiles and runs correctly.** A Rust intuition says infinite monomorphisation; the guide says monomorphisation is *optional* here and a generic may be laid out at run time, Swift-style, so bounded recursion through a growing type argument is fine. `cyclic_instantiation` now expects acceptance, and checks the answer. |
| A type nested past the documented limit of 128 "may compile and then abort at run time" | **It is refused at compile time**, by the object step, with `error: .. uses a type that is too large, or nests too deeply`. Better than documented. `past_the_depth_limit` now expects that rejection. |

Both probes have to be built `proved = False`. On their first run they were
*proved*, so `rounds - 1` wanted an overflow proof and `main` had unanswered
goals -- the build was refused before the compiler ever reached the question,
and the probe reported a pass. A probe that cannot reach its own question is
worse than no probe.

## H. This host

An arm64 macOS machine cannot run the `x86_64-linux` executable that Rattle
emits, so `rattle:run` -- the judge that catches a miscompile -- reports
`SKIPPED` here. It needs an x86-64 Linux box, `qemu-x86_64` (detected
automatically), or the formal x86 model under `x86-model/`. The twin runs
natively either way, so the oracle is still being checked.

## I. What a crate without contracts can and cannot contain

`--no-contracts` was meant to be the setting that tests code generation rather
than the prover: write no clauses, and nothing has to be proved. It did not
work that way. A no-contracts campaign reported `PROOF_OPEN` on essentially
every seed -- 267 findings out of the first few hundred -- and so tested almost
nothing.

The cause is that an obligation does not come from a contract. It comes from
the operator. Plain `+` on a `u32` leaves `overflow_add`, always; `#[total]`
is not what asks for it, and it is emitted only under contracts anyway. With
contracts, the generated `requires` and loop invariant discharge it. Without,
nothing can, and the consequences cascade: `count9`'s counter leaves
`overflow_add-i5` open, which leaves `count9`'s result range unknown, which
leaves `main` with `goal cast-h : count9.result < (2 ^ 64)` on the `as u64`
in the checksum.

That last goal looked like the interesting one -- a `u32`-typed result ought to
be bounded by its type. A probe settled it: a contract-free crate whose `main`
does `identity(7u32) as u64` **builds**. The widening is free; the open goal
was only the cascade. One root cause, not two.

So: `contracts = False` now also means no operator with an obligation, and the
`count` schema's counter uses `wrapping_add(1)` instead of `+`. The choice is
made where the operator is picked, not at each use site.

`proved = False` is not an escape hatch from this. The rule documents that
"building an unproved one proves nothing", and `--unproved` does reach the
compiler, but goals are still *collected* and still reported as
`error: has goals that proofs/ doesn't answer`. An unproved build skips the
proving, not the asking.

## J. Floats could not appear beside contracts, and now can

`f64` was confined to contract-free crates for the same family of reasons:
every float operator leaves a `NotNan` goal. Adding
`pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic` to
`proofs/Lib.antt` does get the default tactic to attempt them -- the diagnostic
changes -- but it cannot close them, and it should not: the generator bounds
divisors away from zero but never bounds *magnitudes*, so a `mul` can reach
infinity and `inf - inf` is genuinely a NaN.

`MaybeNan<f64>` is the answer the language gives: "`Simd` and `MaybeNan` have
no goals about NaN". So that mode raises nothing, may sit in a crate that
writes contracts, and is free to generate `sqrt` of a negative and `0.0 / 0.0`
on purpose. Two things then have to be kept out of the checksum, because
neither is specified: a NaN payload, and the sign of a zero out of `min`/`max`
(IEEE-754 minNum). `nan_bits` folds both, in the emitted program and the
oracle alike.

Validating it against rustc found 0 disagreements over 150 seeds -- and the
check was not vacuous: those seeds produced 58 NaN results, 6 infinities and
8 negative zeros. Python's floats needed four wrappers to get there, because
`1.0 / 0.0`, `math.sqrt(-4.0)` and `math.floor`/`trunc` of a NaN or an infinity
all *raise* where the hardware returns a value, and `f64::min` prefers a number
over a NaN where Python's `min` returns whichever came first.

Two further things had to follow the flag, and neither was optional:

* `wire.py` did not serialise `nan` (nor `clamp`'s bounds). A finding is
  reproduced from `program.json`, not from its seed, so an unserialised field
  is a finding that cannot be reproduced. This is the third time a new field
  was lost at the wire -- `bit_derived` was the first two.
* `mutate._states_its_spec` did not know about `Floats`. A mutant of a function
  that claims nothing proves nothing when rejected and reports a false
  `UNSOUND` when accepted, which is exactly what `Relate`/`Shape`/`Flow` once
  did. The predicate now lives once, in `antt.states_a_spec`, and the spec
  emitter, the mutation oracle and the tests all ask it.

## K. One campaign at a time

`campaign.pid` was rewritten by each launch, so `kill $(cat campaign.pid)`
only ever reached the newest campaign. Three ran concurrently without my
noticing; each bazel invocation keeps a server JVM per workspace; that reached
63 JVMs and a load average of 1713 on 48 cores, at which point the host stopped
answering ssh. The symptom looked like a hung campaign, which is what made it
easy to "restart" and add a fourth.

`campaign.sh` now stops every harness by pattern and reaps the JVMs before
starting anything. `--jobs` is also far lower than it was: bazel parallelises
internally, so 20 harness jobs on 48 cores oversubscribes badly.

The pattern is written `rattlesmith[.]cli` on purpose. `pkill -f "rsmith fuzz"`
twice matched the ssh command carrying it and killed the session instead of
the campaign; a bracketed character class cannot match the literal brackets in
its own command line.

## L. Two `UNSOUND` findings that were the oracle's fault

Campaign 5 filed two `UNSOUND` reports -- the compiler accepting a mutant that
must be rejected, which would be a prover soundness bug. Both were false, and
in both cases the prover was right.

* `((x <= x) || (x < 16)) || ((x < x) && (x <= x))` with `&&` flipped to `||`.
  `x <= x` is always true, so the first disjunct already decides the whole
  condition and the flip cannot be observed.
* `bit_or` swapped for `max` on `((a * 2^23) % 2^32) * 2^31 % 2^32`, which is
  always zero -- shifting left by 23 clears bit 0, and `* 2^31` keeps only
  bit 0. `bit_or(x, 0)` and `max(x, 0)` are both `x`.

A mutant is a test of soundness only if it really does contradict what it
claims. `_differs` is what decides that, and it was answering True for the
wrong reason: `_inputs` did not know how to build arguments for a float
function, handed one a *slice*, and the resulting `TypeError` was caught by
`except Exception: return True`. An exception there is a fault in the oracle,
not evidence about the two programs.

Both bugs are now fixed at the point of production -- `_inputs` covers
`Floats` and `Flow`, and an evaluation failure answers False while recording
the function in `mutate.unevaluated()`, so a gap of this kind shows up as a
gap instead of as a finding. The oracle still has teeth: 250 programs still
produce mutants of all eight kinds, and `unevaluated()` is empty.

## M. The negative control had the same hole

With that fixed, `negcontrol` failed on seed 42: it corrupted the program and
the harness reported `OK`. The harness was right again. The corruption turns
`h ^ v` into `h + v`, and those agree whenever the folded values are zero or
share no bits with the accumulator, which on that seed they do.

So the control now asks the oracle whether its own corruption is observable
before demanding the harness catch it, and tries further corruptions until one
moves the checksum. Seed 42 skips the first and passes on the second. Three
seeds pass, including the one that used to produce a false failure.

The shape of all three bugs in this session is the same: **a check that does
not establish that what it changed can be seen.** The mutation oracle, the
negative control, and -- in the campaign that produced nothing but
`PROOF_OPEN` -- the assumption that a contract-free crate still has provable
arithmetic. Worth asking of every new judge: what would it report if the thing
it perturbed made no difference?

## N. `NaN != NaN`, and two more false `UNSOUND` findings

Campaign 6 filed the same two `UNSOUND` fingerprints as campaign 5, at new
seeds, despite the `_inputs` fix. The cause was different and simpler: Python's
`!=` on a NaN is always true, so a function that returns a NaN compares unequal
to *itself*. `float13` "differed" on 256 of 256 inputs between two programs
whose float code was byte for byte identical; the mutation was in an unrelated
integer function whose result -- `(v9 >> 17) % 10346` with `v9 < 255` -- is
always zero.

Since `MaybeNan` code reaches a NaN on purpose, this was not a rare accident;
it would have reported a soundness bug against the prover on roughly every
campaign containing floats. `_differs` now compares float results by their
canonical bits, which is what the checksum compares and what the question
actually is: would the two programs print the same line?

Four false `UNSOUND` findings across two campaigns, and the prover was right
every single time.

## O. Half the generated float code could not be seen

Chasing those led somewhere more useful. Deliberately mutating a float
operator was detected only 54% of the time, and of the undetected cases
170 of 220 were **dead bindings** -- a `let` the result never reads. Measured
across the generator: 55% of float bindings were dead, against 9% of integer
ones.

That is not merely waste. A miscompilation in a binding the result never reads
cannot reach the checksum, so the campaign was testing a little over half of
the float code it was generating. Every binding is now folded into the result
if nothing else reads it: 0% dead, live bindings more than doubled, and
detection of genuine float mutations went from 54% to 85%. The remainder are
genuinely equivalent, which is the honest ceiling.

The test suite caught a bug in the fix, which is what it is for: joining on a
random binary operator let `div_f` take a *local* as its divisor, and in `f64`
mode a divisor must be a drawn value with a nonzero offset -- precisely the NaN
that mode exists to avoid.

## P. Conditions that were not conditions

The same measurement found 16.9% of all binary operators had **identical
operands**: `x.wrapping_sub(x)` is always zero, `x.min(x)` is always `x`, and
worst of all `x < x` is always false while `x <= x` and `x == x` are always
true. A condition that cannot vary is a branch that never branches, so the
compiler's branch paths went untested -- and one of those tautologies is what
produced the very first false `UNSOUND`.

Operands are now redrawn when they come out identical, and a comparison whose
operands are still identical after three tries takes a literal on the right,
because retrying cannot help when the environment holds a single number.
Identical operands: 16.9% -> 4.8%. Constant conditions: 16.8% -> 0%.

## Q. A campaign that fills the disk stops being a campaign

A campaign writes a full crate per seed -- source, specs, proofs, the Rust
twin, the O3 copy, one per mutant -- and nothing ever deleted any of it. Eight
campaigns filled a 1.8T disk to 100% with zero bytes free, at which point the
host stopped answering ssh, `cp` could not write, and no campaign could run at
all. The failure mode is quiet: the launcher reported "harnesses now: 0" and
the log said `write error: No space left on device`.

`drive.discard` now removes a seed's crate trees as soon as it has found
nothing, including the empty `seed-N` shell left behind when its `base/` goes.
Findings are untouched: `record` has already copied them into `findings/`, and
`discard` is only reached on the other branch. `--keep-all` opts out.

Volume is the entire point of a campaign, so anything that makes volume
impossible outranks almost any refinement of what is generated.

## R. Integer bindings, the same fix

The float work exposed the same hole on the integer side, smaller but real.
`pure` already tied the last binding into the result -- but only when *every*
binding was dead, which left the mixed case untouched at 9%. Reachability is
transitive (a binding read only by a dead binding is itself dead), so the live
set is now grown backwards from the result and anything still unread is folded
in. Dead integer bindings: 9% -> 0.2%.

`wrapping_add` is the join on purpose: it leaves no proof obligation and spans
the full range, so the folded result gets no `prove!` hint and the prover's
work does not grow. Checked on emitted source -- the bound hints that remain
are the ones that were always there, like `v21 ≤ 7` on a bounded modulo.

Overall perturbation observability: 62% -> 66%. Smaller than the float gain
because integers were only 9% dead to begin with.

## S. The host went away

After campaign 8 launched, `oofuzz` stopped answering ssh and then ICMP --
100% packet loss, sustained. Before that it had been at load average 1713 with
a disk at 100%, and the last thing asked of it was a 25,000-seed campaign at
ten jobs while a recursive delete of several hundred gigabytes was still
running. Whether those wedged it or something unrelated did, it cannot be
recovered from here; it needs console access.

What this says about the loop: the deepening half runs locally, because the
Rust twin is the oracle and rustc runs on this machine. The campaign half does
not. So when the host is gone, the honest thing is to keep deepening and
validating against rustc, and to say plainly that nothing has been checked
against the Rattle compiler since -- not to let a green selftest stand in for a
green campaign. They answer different questions.

## T. The `widen` row, finally reachable

`widen` (`u32 as u64`) has been in the operator table since the start, and the
census has reported it as "not generated, so not tested" in every campaign --
because every generated expression is `u32`, so nothing could consume a `u64`.
Rattle's 64-bit code generation was exercised only through `mix`, the fixed
FNV step in the prelude, and the widening itself not at all.

The new `wide` schema takes `u32` arguments, widens them, mixes in `u64`, and
returns `u64` -- which joins the checksum with no cast at all, unlike every
`u32` schema, so there is no `cast-h` goal to answer. It states no spec, like a
`MaybeNan` function: every operation wraps or is a widening, so none of them
leaves an obligation.

Three bugs in the first version, all caught by reading the emitted source:

* `main` passed a *slice* to it, because `call_site` fell through to the slice
  branch for an unrecognised schema. That would not have compiled.
* `0x91c7...u64.wrapping_mul(..)` -- a bare literal as a method receiver, the
  same positional rule that `MaybeNan` needed.
* `(a8 as u64) ^ (a8 as u64)`, which is zero for every input. The
  identical-operand rule had not been applied to this builder.

Each of those is a rule already learned elsewhere in the generator and not
carried to a new schema. Worth a checklist for the next one: arguments match
the signature, literals only where a type is expected, operands not identical,
every binding reachable, every field serialised, the census counts it.

**Only three `u64` operations are confirmed** -- `^`, `wrapping_mul` and
`as u64`, by `mix` and `fold_slice`, which compile and prove today. `wrapping_add`,
`wrapping_sub`, `&` and `|` on `u64` are reasonable guesses about standard
integer methods and nothing more, so they sit behind `Config.wide_guessed`
until a probe can ask a compiler. A wrong guess fails every seed in a campaign
for a reason that has nothing to do with the compiler, which is an expensive
way to learn one method name.

Validated against rustc: 150 wide-only seeds, 150 mixed swarm seeds, and 40
programs using the guessed operators, all with 0 disagreements. That confirms
the oracle's semantics. It says nothing about whether Rattle accepts them --
that needs the host back.

## U. Eight operators no proved campaign had ever touched

`Config.active_tiers` adds the `runtime` tier only when the crate writes no
contracts. The runtime tier is `isqrt`, `rotate_right`, `swap_bytes`,
`count_zeros`, `leading_zeros`, `trailing_zeros`, `reverse_bits` and
`wrapping_pow` -- the library documents what each computes, but this project
has no AnTT expression for any of them, so a function that states a spec
cannot use one.

The consequence went unnoticed for a long time: **every proved campaign had
zero coverage of those eight operators.** And `isqrt` is the operator in the
one genuine miscompilation this project has found. The gap was not harmless.

The `bits` schema is the same arrangement that `MaybeNan` and `u64` use: a
`Pure` in shape that claims nothing, so it may use them in a crate whose other
functions do claim. Nothing is given up that existed -- the checksum still
compares every result against the oracle, which is what catches a
miscompilation. Only the proof is given up, and there was never a proof to be
had for these.

Measured over 800 seeds with contracts on, all eight now appear. The only
operators still never generated are `add_exact_i`, `sub_exact_i` and
`mul_exact_i`: signed exact arithmetic needs a bound on an `i32` parameter, and
the two-sided `requires` that would give one is unconfirmed syntax behind
`--signed-bounds`. With that flag they generate immediately (202/217/125 in 800
seeds), so the only thing in the way is a probe.

Two bugs, both rules already learned and not carried over:

* A `bits` function **is** a `Pure`, so `try_call` offered it as a callee and a
  spec-stating caller then named `bits8_spec`, which was never defined. The
  same break a `MaybeNan` function once caused in the proofs file. A silent
  function may call a claiming one; the reverse cannot hold.
* `if c { a } else { a }` -- `select` with two identical arms, a branch that
  cannot go two ways whatever the condition does. The identical-operand rule
  had been written for comparisons only. Now 0 of 176 selects have identical
  arms, alongside 0 of 612 constant comparisons.

One test also had to change rather than be worked around: it assumed every
`Pure` defines a spec, and now asks `states_a_spec`. Another was widened from
150 seeds to 400 because a new schema diluted the mix below what it needed to
be a real check -- widened, not weakened.

## V. The host came back, and campaign 8's one finding was the host dying

`oofuzz` returned after roughly ninety minutes away, with the deletion finished
and 563G free. Campaign 8 had filed one `GEN_BUG` before it went.

It was not a finding. The step said "rustc rejected the twin:" and then
**nothing** -- a nonzero exit with no diagnostic at all. The same twin compiles
with zero errors afterwards and prints exactly the checksum the oracle
predicts, on both x86-64 and arm64, bit for bit. What actually happened is that
rustc was killed when the host went down.

A rejection comes with a diagnostic. A nonzero exit and an empty stderr is the
toolchain not finishing, which says nothing about the program, so it is
reported as `SKIPPED` now rather than as a generator bug. Calling it `GEN_BUG`
sends you looking for a bug in the generator when the bug is in the machine.

## W. Everything that was behind a flag, and whether it needed to be

All four `u64` probes held: `wrapping_add`, `wrapping_sub`, `&` and `|` all
work on a `u64`. The guesses were right, so they are no longer behind
`wide_guessed`, and the flag stays with nothing in it for the next guess. That
is the cheap half of the lesson -- the expensive half would have been finding
out during a 25,000-seed campaign.

`signed_bounds` was the other half, and it is a worse story. It was off by
default, commented "unconfirmed syntax", and it is the only thing that makes
`add_exact_i`, `sub_exact_i` and `mul_exact_i` generatable at all. A probe was
written to settle it -- and the probe list *already contained* `signed_bound`,
section C, which had been reporting HOLDS all along: "`requires { pos 0 ≤ℤ s ×
s ≤ℤ pos 1000 }` parses and lets an exact `+ℤ` through". The caution had been
answered and the comment never updated, and three operators went ungenerated
for the whole project because of it.

**Operators exercised with contracts on: 33 -> 45 of 45.**

Worth asking of any flag that guards an uncertainty: has something already
settled it? A probe that holds and a default that still says "unconfirmed" are
a contradiction that nothing will report.

The new probe also found a real gap in the probe machinery itself. `proofs`
was honoured only for a program-based probe; a `files`-based one silently
ignored it, so the probe asked for the default tactic, did not get it, and
reported BROKEN on the ordinary proof burden -- `overflow_add-result` and
`returns` -- while the clause it was asking about had parsed perfectly and
produced a sensible goal. Which is the trap from section H again, in a new
place: **a probe that fails for a reason other than its question is worse than
no probe**, because it answers confidently and wrongly. `proofs` now means the
same thing whichever way the crate is written.

## X. The rustc bug was already reported

The loop-vectorizer wrong-lane miscompilation had been reported upstream before
rattle-smith rediscovered it. I characterised it carefully -- bisected the
flag, found the wrong-lane mechanism, swept the lengths -- and never once
checked whether it was known, then presented it as the session's one real
finding. Characterising and *novelty* are different questions and only one of
them was asked.

What the episode is actually worth: it is evidence that the differential twin
works. A random generated program found a genuine miscompilation with no
knowledge of the bug, and the reduction got to twenty lines. That is the
machinery doing its job. It is not a finding.

The standing consequence is operational. For as long as the installed rustc
carries this bug, any generated program of the same shape makes the twin
disagree with itself across optimisation levels on x86-64 -- and the harness
was filing that as `GEN_BUG`, a bug in *this* project. It is not: when -O0
agrees with the oracle and only -O3 does not, the generator and the oracle have
both been vindicated by the -O0 run and the fault is in how rustc compiled the
twin. That is now `TWIN_OPT_BUG`, reported separately and never counted as a
Rattle finding.

Two rules out of this, for anything the tool reports in future:

* before calling something a finding, check whether it is already known; and
* when two judges disagree, say *which* judge is wrong, not merely that they
  differ. "The twin disagrees with the oracle" is three different findings
  depending on which one is right, and only one of them is about Rattle.

## Y. The one GEN_BUG of campaign 9 was a program with no determined answer

Campaign 9's only `GEN_BUG` was at `twin:debug` -- `-O0`, so nothing to do with
the vectorizer. The oracle and the twin agreed on this machine and disagreed on
the host, with the checksums differing only in their high bits.

The program contained:

    (-(x as f64)).min((x as f64).clamp(-1.0, 10.0))

and when `x` is zero that is `(-0.0).min(0.0)`. IEEE-754 `minNum` does not say
which operand that returns, and the platforms genuinely differ:

    (-0.0).min(0.0)        arm64: -0.0      x86-64: +0.0

`nan_bits` canonicalises a zero, so this looked covered. It is not, and the
reason is worth keeping: the undetermined sign **escapes into a magnitude**.

    1.0 / (-0.0).min(0.0)  arm64: -inf      x86-64: +inf

Canonicalising the result cannot undo that, because by then the sign is in the
exponent of something that is not a zero at all. Canonicalising at the end only
works for a value that is still the ambiguous one when it arrives.

`neg_f` was left out of the plain `f64` table for precisely this reason, and the
docstring saying so is still sitting above the table I added `nan_neg` to. I
reintroduced a hazard that this file already documented.

The fix is not to canonicalise harder but to decline: `min`/`max` of two zeros
with opposite signs raises `floats.Indeterminate`, and such a seed is skipped
everywhere -- a program whose answer the standard does not fix cannot be
evidence about any compiler. It costs almost nothing: 1 seed in 4000.

The general form, which is the third time this session: **a check that
normalises an ambiguity has to normalise it at the point where it arises, not
at the point where it is read.** The same mistake as suppressing a bit-derived
bound at the claim and the hint while still letting it license exact
arithmetic.

## Z. What the compiler actually proves, and what that leaves to test

Reading `bootstrap/recheck/README.md` and `Result.antt` settles the question
that nine campaigns of zero findings should have raised much earlier.

    Wanted claim = IsVerified x86_64 limits linux_calls linux_loader crates main claim
                 × ((hints : Hints) → Meets limits crates indices main statics hints claim)

The *executable*, on a formal model of x86-64 with Linux syscalls and loader,
**meets the claim**. There is a formal x86 model in this repository, in Lean
and in AnTT, covering decoder, encoder, memory order, paging and interrupts,
and a build carries a proof against it. "The executable meets its claim even if
the compiler that made the proofs was wrong."

So differential testing of codegen, for anything the claim covers, is
re-deriving a theorem. A function with `ensures { result ≡ specs.f_spec args }`
has its result pinned as a function of its arguments; comparing it against this
project's oracle cannot find a miscompilation that the proof permits. That
accounts for zero findings far better than any story about the generator being
weak, and the directory `x86-model/` was sitting in plain sight the whole time.

What is **not** covered, and is therefore where the remaining value is:

* **Functions that state no spec.** `bits`, `wide` and `MaybeNan` floats carry
  no `ensures`, so nothing pins their results. The three schemas added this
  session turn out, by accident, to be the only ones where the oracle still
  has teeth.
* **`main` is `#[unconfined]`** -- the checksum fold itself is unproved.
* **`proved = False` builds**, where the rule's own documentation says
  "building an unproved one proves nothing".
* **The compiler's own termination and resource use.** No theorem says it
  halts or does not abort. `--stress` exists for that.
* **Wrong rejection.** Soundness is not completeness; a valid program refused
  is a real bug and no proof excludes it. Some `PROOF_OPEN` may be that rather
  than noise, which means my own noise has to be cleared first.
* **Bootstrap stages 2 to 5**, explicitly "compiled a crate at a time and
  linked with an image, by code that has no theorem", AnTT linked as foreign
  code, and sealing being outside the proved kernel's theorem.

The reframing also makes an earlier decision right for a better reason. Folding
unread bindings into the result was reverted for `pure` because it broke the
`ensures` -- but the real argument is that a claimed function's result is
already pinned, so observing it buys nothing. Folding is kept exactly where it
pays: the schemas that claim nothing.

## AA. The guard was after the cost

`--stress` immediately exposed a defect in this project, not the compiler:
`specs_file` on a 716-node program did not finish in a hundred seconds.

`pure_spec` substituted every binding into a fully inlined tree and *then*
checked `whole.size() > INLINE_CAP`. With bindings that read earlier bindings
the expansion is exponential, so the cap could never help -- it was measuring
something it had already paid to build. `_inlined_size` now counts the same
number bottom-up, reusing each binding's count and saturating at the cap, and
the substitution happens only on the branch that uses it. From over 100s to
0.00s; 40 stress seeds now take 34s where 8 used to time out.

Both spec styles are still chosen as before -- 447 inline against 197
let-chain over 400 programs -- and `speceval` confirms all 400 specs still
agree with the oracle, so this is a change in when the decision is made, not
in what is emitted.

## AB. The disk was the cache, not the campaigns

`drive.discard` worked: campaign 10's own artifacts were 137M. Meanwhile
`bazel-disk` was **107G** and climbing. Bazel's disk cache has no bound by
default -- `--experimental_disk_cache_gc_max_size` is 0 -- so it grows for as
long as campaigns run, and that is most of how a 1.8T volume reached zero bytes
free and the host stopped answering ssh. It is now bounded to 48G and 12h.

Two things fixed the same symptom and only one of them was the cause. Cleaning
up the seeds was right and insufficient; measuring *what* was large would have
found this in one command, and I deleted several hundred gigabytes of campaign
trees before ever running `du`.

## AC. Templated schemas cannot be unexpected

The measurement that should have been taken on day one, over 600 seeds:

    indent depth of emitted lines:  0: 9540   1: 14456   2: 1805   3: 159
    integer widths that ever appear: u64, u32, f64, i32, f32 -- no u8, no u16,
                                     no usize
    function shapes: ten fixed schemas, evenly sampled, never composed

Essentially every generated program was flat. Csmith nests control flow five
to ten deep as a matter of course; this reached three, 159 times out of 26,000
lines, and never further.

Part of that was a stale gate. `no_contract_only` held `flow` and `shape` on
the grounds that a mutable local or a struct "has no AnTT spelling" -- but
neither states a spec, so nothing ever asks for one, exactly as with
`MaybeNan`. `flow` is the *only* schema with nested control flow, and it was
excluded from every proved campaign this project has ever run. Lifting the
gate took lines at depth three or more from 159 to 2950 and the maximum depth
from 3 to 5.

Freeing it broke three things, each a rule already learned elsewhere and not
carried across: `#[total]` was emitted for a function with no measure behind
it; `_contract` wrote `ensures result ≡ specs.flow6_spec` for a function that
defines no spec; and `try_call` offered a silent callee to a claiming caller.
All three are now decided by `states_a_spec` rather than by a list of kinds,
so the next silent schema gets them right without being added anywhere.

## AD. What MoveSmith does that a seeded generator cannot

The deeper problem is not the gate. It is that **a seeded generator can only
explore the distribution its author wrote down.** Every seed is an independent
sample from the same priors; no number of seeds reaches a shape those priors
give no mass to. Thirty-four thousand programs did not find the flat-control-
flow problem, because flatness was in the priors, and running more seeds would
never have found it either.

MoveSmith (aptos-labs/move-smith), for Move -- a far closer language than C --
is built the other way: "Generation operates by transforming fuzzer input bytes
into structured Move code", driven by libFuzzer, honggfuzz or AFL++, with
coverage reports at the end. Each decision consumes bytes, so a mutator can
flip one decision, observe that the compiler took a new path, and build on it.
What gets explored is then shaped by the compiler instead of by the author's
guesses about it. Its oracles are worth noting too, and are the same family as
this project's: V1 against V2, optimised against unoptimised, and crashes.

`bytes.ByteRng` adopts the mechanism. It answers the eight `random.Random`
methods that `gen.py` uses -- all 106 call sites -- from a byte string, so the
generator needed no change at all. A seed alone still behaves exactly as
before, so every existing finding still reproduces.

Two properties were designed for and then measured:

  * **Locality.** One decision reads one place in the string. Over 40 single-bit
    flips of a 400-byte input: median source similarity 1.000, minimum 0.475,
    and *no* mutation produced a wholly different program. A generator that
    hashed its input would make every mutation a fresh random program and give
    feedback nothing to climb.
  * **Never failing.** Running out of bytes falls back to a seeded PRNG, so an
    empty input still yields a whole program and a corpus can start from
    nothing. Generation consumes about a thousand bytes.

What is still missing is the feedback half. Real coverage needs the compiler
built with instrumentation, which is its own project. The honest interim
signals are the ones already to hand: the set of distinct goal names a build
reports -- `overflow_add-i5`, `not_nan_mul-g21`, `cast-h` name the compiler's
own obligations, so a new one is new territory -- plus outcome fingerprints
and structural novelty. That is diversity-guided, not coverage-guided, and
should be called that.

## AE. Steering loses to widening, at this budget

Having built the byte-driven generator, the obvious next step was the feedback
half. It was measured rather than assumed, twice, and both times the answer was
that it does not work here.

**Diversity-guided** (the signal is the program's own structure -- operators,
parent/child operator pairs, nesting depth, schema pairs), 400 programs:

    pure mutation (0% fresh inputs)   381 features
    mixed (25% fresh)                 668
    pure random bytes (100% fresh)    697
    plain seeding                     686

Pure random bytes match plain seeding, which is the check that the experiment
is wired correctly -- they are the same thing. Mutation is *worse*, and the
reason is not subtle in hindsight: **the features are the prior.** Selecting for
novelty within a distribution cannot beat sampling that distribution directly,
and mutation concentrates on one basin of it.

So the signal was replaced with a real one -- the opcodes and adjacent opcode
pairs of the *emitted machine code*, restricted to the generated functions
because std otherwise swamps it. That is the backend's behaviour, not the
generator's prior. 60 programs:

    machine-code features from seeds          601
    machine-code features from an evolved corpus  458
    corpus kept                               8 of 60 inputs

Still worse. The corpus barely grew, so most of the budget went into a narrow
neighbourhood. MoveSmith and Csmith run under libFuzzer or AFL++ for millions
of executions; a Rattle build takes seconds, so a campaign affords perhaps
10^4 programs. **Coverage-guided search pays at a scale this project does not
operate at.** Below it, random sampling of a broad prior dominates.

And the alternative hypothesis measured well:

    before the schema unlock (7 schemas)   404 machine-code features
    after (12 schemas)                     601

Widening the support of the distribution: **+49%**. Steering within it: worse.
At this budget the lever is what the generator *can* produce, not which of its
outputs gets chosen.

That sharpens the original criticism rather than dismissing it. The generator
did lack unexpectedness -- but the cause was the narrow support, not the search
method, and the fix is to keep widening it. The next known gap is the one the
width census named: no `u8`, no `u16`, no `usize`, so mixed-width promotion is
still untested.

`ByteRng` stays regardless. It costs nothing, it keeps every existing seed
reproducing exactly, and it is the thing that would have to exist first if the
budget ever changed -- a cheap compiler, an emulator, or a proof-free mode fast
enough to run millions of programs.

## AF. Narrow widths: built, validated, and the metric says they add nothing

Predicting from an isolated comparison, `u8`/`u16` looked like a clear win:
compiling one expression at each width and diffing the opcodes of the emitted
functions gave `and` and `ubfx` -- an unsigned bitfield extract, the masking a
narrow width forces and `u32` code never needs.

So `narrow.py` was built on the pattern that worked twice before: parameters
already narrow, so no narrowing cast exists to prove anything about; wrapping
operations only, so no obligation; stating no spec, so it may sit beside
functions that claim. Semantics validated against rustc twice -- 120
hand-built expressions including rotate and shift modulo width at both widths,
0 disagreements, then 150 generated seeds, 0 disagreements.

Then the full measurement:

    without narrow   521 machine-code features
    with narrow      522

Nothing. The isolated test compared against *one* `u32` expression; against the
whole generator the `bits` schema already emits masking, so `and` and `ubfx`
were already reachable. A prediction from a comparison narrower than the thing
being changed is not a prediction.

Two things follow, and the second matters more:

* By the stated metric this was not worth building, and it stays behind
  `--narrow-widths` rather than being switched on.
* **The metric is crude.** Opcode n-grams see instruction kinds, not values, and
  a truncation bug is about values -- a wrong mask width emits exactly the same
  opcodes. So the metric cannot see the bug class this schema exists to find,
  and "adds no coverage" is not the same as "finds no bugs". It is evidence
  about where to spend effort, not a verdict on the surface.

Which is the real lesson of this stretch: there is no good metric for "will
this find bugs". Opcode coverage is the best to hand, it said schema variety
mattered a great deal (+49%) and that depth and narrow widths do not, and that
is worth acting on -- while remembering it is a proxy chosen because it was
available, not because it was right.

Also caught, and the reason to re-measure after every change: the first
`narrow` selftest reported 150 seeds and 0 disagreements while generating no
narrow functions at all, because `narrow_widths` defaults off and `--schemas`
does not imply it. A green run of nothing.

## AG. The host keeps dropping off the network, and bazel owns all the cores

`oofuzz` has become unreachable three times, each during a campaign, twice
mid-command -- once losing an rsync. The first occasion had a load average past
1700 and a full disk, and both of those were fixed: `drive.discard` for the
seeds, a 48G bound for the bazel cache. It happened twice more anyway, so
neither was the whole cause.

What was never capped is bazel's *own* parallelism. Every invocation defaults
to using every core, and a campaign runs several at once: eight harness jobs on
a 48-core host is eight JVMs each believing it owns all 48, which is wholesale
CPU and memory oversubscription rather than a disk problem at all.

The generated `.bazelrc` now carries `--jobs=6` and `--local_resources=cpu=6`,
so harness jobs times bazel jobs is about the core count. Deliberately a cap
rather than a tuning: a campaign that finishes slowly beats a host that has to
be power-cycled, and every hour the host is unreachable is an hour in which
nothing can be checked against the compiler at all.

Worth recording as a pattern: three symptoms -- load average, full disk,
unreachable host -- and I fixed the first two in the order I happened to notice
them, each time believing the cause was settled. The question that would have
got here sooner is not "what is large" but "what is this host's capacity, and
what am I asking of it".

## AH. The actual diagnosis: memory, and output bases

Asked to diagnose the host properly rather than keep patching, two causes came
out, and neither was what the three previous "disk fixes" had addressed.

**The unreachability was memory.**

    Mem:  93Gi total, 93Gi used, 612Mi free, 203Mi available
    Swap: 8.0Gi total, 8.0Gi used, 32Ki free
    memory pressure: full avg300=26.40

Sixteen `rattle` processes at 5.5-6.1 GB each, 89.6 GB on a 93 GB machine. The
host was never crashed; it was alive and thrashing, which is exactly why ssh
timed out and why it "came back" later. The compiler proves as it compiles --
`bootstrap/recheck/README.md` wants 33 GB for a whole verified build -- so ~6 GB
per invocation is by design, and eight harness jobs times bazel's own
parallelism reached sixteen of them.

Worse, **the cleanup never killed them**. Harness 0, java 0, bazel 0, and still
sixteen compilers holding all of RAM: bazel spawns `rattle` and the processes
are orphaned when their parents die. Killing them took the host from 93G used
to 3G, swap 8G to 0G, in seconds. Every "the host has gone away again" was this.

**The disk was bazel output bases.** 171 of them, 2.6-7.1 GB each, of which 129
were orphaned -- their workspace directory already deleted. Bazel keys an output
base by workspace *path*, and `Options.workspace` was nested under `--work`, so
every campaign invented a fresh set and deleting the campaign tree never touched
them. Reaping the orphans recovered about 530 GB: 1.3T used to 785G, 0 free at
worst to 955G.

Note what this says about the earlier work. `drive.discard` was correct -- the
campaign's own artifacts really were 137M. The 48G cache bound was correct. Both
were beside the point, and I asserted each in turn as the cause. Three symptoms
-- load average, full disk, unreachable host -- fixed in the order I noticed
them. **I never once ran `free`.**

What is now in place, since a fix without a guard is a fix that comes undone:

* `campaign.sh` kills `rattle` as well as the harness and the JVMs, computes
  `--jobs` from `MemTotal` at about 6 GB per compiler, and caps an explicit
  `--jobs` that exceeds it -- tested by asking for 16 and getting 6.
* The generated `.bazelrc` carries `--local_resources=memory`, so bazel will not
  start an action it has no memory budget for, whatever the core count says.
  Capping cores alone does not prevent running out of memory.
* `Options.workspace` is a fixed shared path like the disk cache, so output
  bases are bounded by slot count rather than multiplying per campaign -- with
  the incidental benefit that a later campaign starts against a warm
  `library/std`.
* The campaign loop stops itself when `MemAvailable` falls below 6 GiB,
  reporting how many compilers are running. It already stopped on low disk; it
  should also notice when it is the reason the host is dying.
* Four tests in `TestHostResources` pin all of it: workspace paths independent
  of `--work`, the cache bounded, bazel bounded by memory and not only cores,
  and a passing seed leaving nothing behind.

The general form, and the reason this took three attempts: **when several
symptoms appear together, fixing the one you noticed first feels like progress
and tells you nothing.** Measure the resource, not the mess.

## AI. Generator work, and the metric measuring the wrong compiler

Told to enhance the generator rather than run more campaigns -- which the
measurements already argued for, since widening it moved coverage 49% while
campaigns against the narrow version found nothing.

**Composition.** `flow` is the only schema with nested control flow, and it
could not call anything: `block` and `statement` never received `fns`, and
`wrapping_expr` has no call path. So the one schema with interesting control
flow had no way to combine with the eleven that produce values, and every value
in a `flow` body was u32 wrapping arithmetic. Threading `fns` through -- and
through the *nested* blocks, which is where it first only reached the top level
and gave 4 calls instead of 35 -- produced cross-schema calls for the first
time: `flow>bits`, `flow>pure`, `bits>flow`, 7 distinct caller/callee pairs.
Still narrow: only 4 of 13 schemas can be called at all.

**Vectors.** `Simd<u32, N>` is the largest kind of construct left, and an
unclaimed one -- "its operators need no proof: integers wrap, and a shift takes
its amount modulo the width". The twin cannot use `std::simd`, which is nightly,
so it computes the same thing with arrays one lane at a time. That is the
better oracle rather than a workaround: Rattle vectorises, the twin does not,
and an agreement between them is a statement about the vectorisation. Rattle's
own `tests/library/simd/integers.rt` checks itself the same way. The lanes are
all folded into the result, because reducing to one lane would hide the other
fifteen -- the same mistake as a binding nothing reads. 150 seeds, 0
disagreements with rustc.

**And the metric is measuring the wrong compiler.** Adding vectors moved it from
526 features to 527, with *zero* vector opcodes, because the opcode census
disassembles the **twin** -- which is scalar by design. So for the one change
whose entire purpose is that the two renderings diverge, the proxy is
structurally blind. It was useful for "is the generator producing varied code",
which is how it earned the +49% result, and it cannot evaluate a change aimed at
the compiler under test. The right census disassembles Rattle's own output, and
needs the host.

Three things the metric has now failed to see: truncation (narrow widths),
interaction (composition), and vectorisation (simd). It sees instruction
variety in rustc's output and nothing else. Worth keeping, worth not obeying.

**A real bug, caught by accident.** `states_a_spec` classified both `Narrow` and
`Simd` as claiming, because two edits to it were `replace` calls that silently
matched nothing -- no assert, no failure, no sign. The exposure: `try_call`
would offer a silent callee to a claiming caller, whose spec then names a spec
that was never defined, which is the break `MaybeNan` and `flow` each caused
before. It is fixed, and the fix is not the list but
`test_spec_emission_matches_the_predicate`, which checks that `states_a_spec`
agrees with what `spec_of` actually emits, for every schema the generator can
produce, and fails if it has seen fewer than ten. A schema added later is
covered without anyone remembering this.

## AJ. What people actually find in Rattle, and why this project could not

Searching for reported bugs settled the question of where to aim. Every bug
anyone has reported is the **parser refusing valid code** -- `[parser] Three
unexpected parses`, filed by Modestas Valauskas within a day of the release:

  * `#[allow(unreachable_patterns)] 'a'` refused, `.. 1` accepted, because the
    stray-token check after a hint inspects the next token and refuses a
    string, char or byte literal;
  * `trait Shown: spec {}` refused, `trait Shown: spec + Sized {}` accepted,
    because bound parsing stops at a contract keyword before a brace;
  * a `for` target clause after bounds read as a higher-ranked bound.

And the reason verification did not prevent them is the sharpest sentence in
any of the coverage: **it proves the parser agrees with its specification, not
that the specification says what its authors meant.** Three specification
mistakes, faithfully implemented, faithfully proved.

Which makes the gap in this project embarrassing and precise. Measured over
eighty generated programs: no char literal, no byte literal, no trait, no
impl, no `where`, no lifetime, no `for<>`, no closure -- *never*, not rarely.
The constructs every reported bug lives in are outside the generated subset
entirely. And worse, when the compiler refuses something, the harness records
`BUILD_FAIL` and treats it as its own bug, which is exactly backwards for a
compiler whose characteristic failure is refusing valid code. Thirty-four
thousand programs could not have found any of these, however long they ran.

So `syntax.py` is a different shape of tool. A `Case` is a template with a hole
and fillers that should all be equally acceptable; every filler is compiled and
they must all be accepted or all refused. The oracle is an **agreement**, not a
value: no proofs, no twin, no checksum, because acceptance is the whole
observation.

**It rediscovered two of the three from scratch**, which is the control --
a prober that cannot find the known ones is not yet evidence of anything:

    hint_then_literal            1u32 accepted; 'a' and b'a' refused,
                                 "error: expected a pattern"
    trait_bound_contract_keyword Copy accepted; spec refused,
                                 "error: expected `{`"

The third is deliberately absent. The reference documents a crate-level
`#![targets("x86_64-linux")]` and nothing like a `for` clause after bounds, so
any case written for it would be built on invented syntax -- every filler
refused, verdicts in agreement, nothing reported, and the case sitting in the
pass column looking as though it had run. **A case whose syntax is a guess is
worse than no case.**

Which is what the vacuity guard is for, and it paid for itself on the first
run: `trait_bound_contract_keyword` was first written with `Sized`, every
filler was refused -- "every type has a size, so `Sized` is only for the
dialect's plain bounds" -- and only the guard distinguished that from a pass.
An all-refused case is otherwise indistinguishable from a clean one.

## AK. Widening the syntax prober, and what it says so far

Eighteen cases, seventy programs, every construct taken from the language's own
tests or reference rather than guessed. Two splits, both of them bugs already
reported, which is the control passing. Sixteen cases agree.

The agreements are worth as much as the splits here, because they narrow the
known bug. `always`, `spec`, `total_if`, `panics_only_if` and `canceled` all
work as the name of a local, a field and a parameter -- so what is broken is
**bound parsing specifically**, not the handling of those keywords in general.
Also agreeing: a mark before each kind of item it may precede, a bound inline
against the same bound in `where`, grouped against plain imports, every kind of
match pattern, comments inside a parameter list, and trailing commas.

The vacuity guard has now caught three templates built on my own mistakes, and
each would otherwise have sat in the pass column looking as though it had run:

  * `Sized` as a bound -- "every type has a size, so `Sized` is only for the
    dialect's plain bounds";
  * a struct with no `#[derive(Drop)]`, twice -- "a value that can't be dropped
    is lost here". A value in this language is linear unless its type says
    otherwise, which I had written down and then wrote a case against anyway.

That is the whole argument for the guard. In a prober whose verdict is
agreement, *all variations refused* is agreement, so a case that cannot even be
parsed is indistinguishable from one that passes cleanly. Three for three, on
the first runs, from a guard that took four lines.

It also caught a plain coding error: the templates are filled by `str.replace`
rather than `str.format`, so the doubled braces I wrote out of habit went into
the source literally and every variation was refused.

## AL. Every seed as a syntax test

Hand-written cases run out: twenty-six of them, ninety-seven programs, and only
the two already-reported splits. Thinking of the twenty-seventh construct is the
bottleneck, not running it.

So `restyle.py` asks the same question of programs nobody wrote. Take whatever
the generator produced -- valid by construction, already checked against the
oracle -- and re-render it in a way that cannot change its meaning. Every
rendering must compile, and every one must print the same checksum.

    plain         265125768u32
    hex           0xfcd7f88u32
    underscored   265_125_768u32
    parens        redundant brackets around each operand
    commented     a comment between each mark and what it marks

The oracle is stronger than either half alone. A **refusal** is a parser bug,
because the plain rendering was accepted and nothing of substance changed. A
**different checksum** is a miscompilation, because the two programs denote the
same thing. And it scales: every seed the generator can produce becomes a syntax
test, where before someone had to think of the construct first.

Checked against rustc before spending any Rattle cycles -- 200 renderings, none
refused, none giving a different answer -- which establishes that the restyling
really is meaning-preserving rather than assuming it. Then against Rattle: 40
renderings over 8 seeds, all treated alike, and a larger run going.

One implementation note worth keeping. The literal styles are applied in `emit`,
where the type is known, through a module-level `_STYLE` set by a context
manager; `render` has a dozen callers and threading a cosmetic argument through
all of them would be worse than the global. The layout styles are textual,
because a comment and a redundant bracket have nothing in the IR to hang off.

## AM. Two renderings that compared a file with itself

The restyling went in and reported agreement over three hundred renderings. Then
a check of whether each style *actually changes the source*:

    plain        SAME
    hex          SAME
    underscored  SAME
    parens       SAME
    commented    differs

Four of the five were comparing a program with itself, and the run had reported
that as agreement, because identical files do compile the same and print the
same. Two separate causes:

* `parens` was listed in `STYLES` and implemented nowhere. It fell through to
  the plain spelling.
* `hex` and `underscored` were implemented in `render`, but `main` formats its
  call arguments directly with `"{}u32".format(a)` -- and on a typical seed
  *every literal in the file* is a call argument. The style reached nothing.

Both are now fixed, and the guard that matters is in `cmd_restyle`: a style
whose source equals the plain one is counted and reported, never quietly
passed. On sixty seeds it reports `parens` inert on 3, `underscored` on 6,
`hex` on 5 -- programs with no literal in a styled position at all, which is
honest and visible rather than inflating a pass count.

This is the fourth time a check has reported success while testing nothing --
the vacuous float selftest, the `Sized` bound, the struct without `Drop`, and
now four of five renderings. The shape is always the same: the oracle's "equal"
case is also what a non-test produces. **Whenever agreement is the verdict, ask
what an empty test would report.**

Validating against rustc first paid again, and immediately: `"0x{:x}"` of a
negative `i32` gives `0x-7f192604i32`, which rustc refuses with "no valid digits
found for number". That looked like a finding for about a minute and was mine;
the sign belongs outside the base prefix. `signed` is a whole schema, so it came
up on the first run rather than in a campaign a day later. 286 renderings now
compile with no refusal and no wrong answer.

## AN. Three guesses settled, and the restyle run that built nothing

The probes the host was owed all held: `narrow_u8`, `narrow_u16` and `simd_u32`.
Wrapping arithmetic, the bit operations and `rotate_left` work at both narrow
widths, and `u32x4` arithmetic with `splat`, `from_array` and `to_array` works
in plain Rattle. Both schemas are on by default now -- fourteen in all, every
one of the forty-five operators generated, and 200 swarm seeds agreeing with
rustc.

Keeping them behind flags until a compiler had been asked cost nothing and was
the right call twice over: the `u64` guesses were right too, and finding out in
a campaign would have meant twenty thousand seeds failing for a method name.

**And the restyle runs had built nothing at all.** Three hundred renderings,
then two hundred and forty, both reporting "every spelling treated alike" --
with zero binaries produced. The crate was written with a stub spec file while
the emitted source still says `ensures { result ≡ specs.NAME_spec }`, so every
rendering was refused, every verdict agreed, and agreement is what the command
reports as success.

Fifth time, and this one in the very function where I had just added an
inertness guard: I checked that each style differed from plain and never that
anything compiled. The guard answered the question I thought to ask. The test
now writes the real crate and checks its premise -- if the plain rendering is
refused there is nothing to compare, and it says so.

The rule, now stated as a question to ask of any new check: **what would this
report if it did nothing at all?** Five of them answered "success".

## AO. Vector arithmetic that meets a branch

`Simd` returns a `u32` and takes `u32` parameters, so it is callable from any
expression -- and until now it was a value world of its own. Vector code that
only ever appears in a function of its own never meets a branch, a loop or a
shared static; reached from a `flow` body it does, and these are the schemas
nothing pins, so an interaction between two of them is where a miscompilation
could still hide. Cross-schema call pairs: 7 to 9, now including `bits>simd`
and `flow>simd`.

`Narrow` stays uncallable, for a reason worth recording rather than fixing
blindly: it returns a `u32` but takes `u8` or `u16`, which the integer
expression builder cannot produce -- `Const(value, "u8")` raised `KeyError`
on the first attempt -- and making one with `as u8` is a narrowing cast, which
carries an obligation. Reaching it means teaching the integer IR two more
widths, which is a larger change than it looked.

## AP. Testing only what has no proof

Told to test the no-spec, no-proof case and nothing else, which is the right
reading of what the compiler guarantees: for anything a contract covers, the
executable is proved to meet it against a formal model of x86, so a campaign
there is re-deriving a theorem and the only thing it produces is proof noise.
Campaign 14 made the point -- nineteen findings, every one `PROOF_OPEN`, and
not a single miscompilation.

With `--no-contracts --unproved` the configuration is clean:

    150 seeds in 28.3s, 150 OK, 0 findings
    covered: 39 of 45 operators, all fifteen schemas including `recurse`

The six missing operators are the exact-arithmetic ones, excluded by design
because their obligations are the thing nothing can discharge here -- and they
are precisely the operators whose correctness the proof covers anyway.

The judges keep their teeth. A verbose run shows the steps: `twin:debug`,
`twin:release`, `rattle:build`, **`rattle:run`** -- the binary is executed and
its output compared against the oracle -- and the canaries, programs whose
contract is false, still have to be rejected. Nothing has been given up except
the half that was redundant.

And it is roughly ten times faster, because nothing is proved: 150 seeds in
28 seconds against minutes. Volume was the thing campaigns were short of.

## AQ. The obstacle that was not there

`Narrow` could not be called from an ordinary expression because its parameters
were `u8` or `u16`, which the integer builder cannot produce. The conclusion
recorded last iteration -- that reaching it meant teaching the IR two more
widths -- was wrong, and wrong in a way worth noting: I had described the
obstacle in terms of the design I happened to have written.

Narrow parameters existed so that no narrowing cast would need proving. A probe
settles the premise: `let narrowed: u8 = (a as u8);` builds without complaint
where nothing is proved. So the schema now takes `u32` and narrows inside,
which costs nothing, makes it callable like any other function, and puts the
narrowing cast itself under test rather than avoiding it.

It also removes campaign 14's largest source of noise. Those `goal cast-result`
failures were `narrow`'s *widening* `as u32` on the way out, under contracts --
so the schema belongs with `recurse` in the contract-free set, which is where it
is now.

Cross-schema call pairs: 7, then 9, now **15** -- `pure>narrow`, `bits>narrow`,
`flow>narrow`, `flow>simd`, `pure>simd` among them. Every unclaimed value domain
now meets control flow and the others, which is the only place a miscompilation
could still be hiding.

## AR. The first real finding, and what it took

Campaign 16, in the no-spec no-proof configuration, found a deterministic
miscompilation in Rattle. One source file built twice, differing only in `o3`:

    rustc -O0 / rustc -O2 / an independent Python model / Rattle o3
        40681 59045 38822
    Rattle, default optimisation
        366911209 281306789 91559846

Three implementations agree and one does not. Three runs of each binary,
identical every time; no shared statics, no threads, no I/O but the final
`println!`, so there is nothing for nondeterminism to come from. Reduced from
the seed to about fifteen lines.

**The characterisation was wrong at first and had to be corrected.** On one
seed the default level is wrong; on another, `o3` is. So this is not "one level
is broken" but that the two disagree, and which is wrong depends on the
program. I had titled the file after a single example.

**Four findings, one common factor.** Every `RUN_MISMATCH` in the campaign's
first fifteen hundred seeds contains a `narrow` function -- a `u32` cast to
`u8` or `u16`, computed on, cast back. The other schemas involved vary
(`pure`, `bits`, `fold`, `signed`); nothing else is shared. In all four, both
rustc builds agree with the oracle, so the programs are well formed.

What the reduction ruled out matters as much as what it kept. `narrow1` alone
agrees at both levels. Every operator involved -- `midpoint`, `reverse_bits`,
`trailing_zeros`, `abs_diff`, `rotate_right`, `wrapping_shl`, `saturating_sub`
-- agrees at both levels on its own. The duplicate call is not needed.
Rebuilding the same shape from literals does *not* reproduce it: the arguments
have to be computed. And two hypotheses were tested and rejected -- `u16`
rotate with an amount past the width (correct at both levels), and "the call
returns its second argument", which matched one input exactly and the other two
not at all, and so is recorded as an observation rather than a mechanism.

Both of the steers that produced this were the user's. Testing only the no-spec
no-proof case put the tool where no theorem reaches -- `rules.bzl` says
"building an unproved one proves nothing". Widening the generator is what made
a `narrow` function composable into a `pure` one at all, which did not exist
two iterations earlier. Neither came from the measurements I was taking.

## AS. Deepening where the findings are

Narrow widths went from 7 operators to 19: `rotate_right`, `wrapping_shr`,
`min`, `max`, `abs_diff`, `saturating_add`, `saturating_sub`, `midpoint`,
`reverse_bits` and `swap_bytes`, all total at any width and so free of
obligations, each checked against rustc before use (200 narrow-only seeds and
200 swarm seeds, no disagreement). `midpoint` earns its place by appearing in
the first confirmed finding.

`reverse_bits` and `swap_bytes` needed the width rather than the mask, which is
the one structural thing the table did not already express -- a third kind of
entry beside the plain ones and the ones carrying a shift amount.

## AT. A u16 holding 870528878

Campaign 17, weighted towards narrow widths with the deepened operator set,
produced 42 `RUN_MISMATCH` findings in about 2,800 seeds -- every one a program
containing a `u8`/`u16` cast. Split by how the two optimisation levels behaved:
18 where the default is wrong and `o3` right, 8 the other way round, and 16
where both are wrong.

A rate of 1.5% is high enough to suspect the oracle rather than the compiler, so
that was checked directly against Rattle rather than against rustc:

* 190 operator cases -- every narrow operator, both widths, five input pairs --
  agree at both levels;
* 136 shift and rotate amounts, including 23, 24, 27, 32, 33 and 40 at both
  widths, all agree, so masking the amount to the type's width is not it;
* every operator in isolation agrees, and so does every small composition
  tried.

Then the clearest single fact fell out of printing each binding of one
function:

    default   m5 = 41610   m6 = 2048    m7 = 870528878   m8 = 51801   r = 870546760
    o3        m5 = 23669   m6 = 45056   m7 = 16383       m8 = 45140   r = 4052

`m7` is declared `u16`. **870528878 is not a `u16`.** This needs no oracle, no
twin and no model: a `u16` local cannot hold that value, and a function whose
body is `(u16 expression) as u32` cannot return 870546760. `m7` ends in
`.wrapping_shr(18)`, so it cannot exceed 16383, which is what `o3` gives --
along with rustc at both levels, and hand-computation of `m5`.

That is worth noting as a kind of evidence. Every finding so far has rested on
agreement between implementations, which always leaves the question of whose
model is right. **A value outside its own type's range answers that question
without any comparison at all** -- and it was found by printing intermediates
during reduction, not by any judge in the harness. Worth considering whether the
harness should check range invariants directly rather than only the checksum.

Eight rounds of bisection did not get below the whole function: operators,
amounts, and compositions of two or three bindings all agree, and rebuilding
the shape from literals does not reproduce it -- the arguments have to be
computed. The 25-line function is the repro, which is small enough to report.

## AU. Localising a finding instead of reporting one

Forty-six `RUN_MISMATCH` findings are not worth much more than two if each one
names a whole program. The checksum is a single number folded from every call,
so a mismatch says "something here is wrong" and leaves twenty expressions to
bisect -- which took eight rounds of hand-built probes for the first one.

`rsmith localise` does that automatically. It re-emits the program with a
`println!` after every binding of a value-domain function, builds it at both
optimisation levels, and reports two things:

    seed 20003057: 1 functions, 4 printable bindings
      default: narrow1.m7 is declared u16 and holds 870528878, which no u16 can hold

    first binding where the two levels differ:
      default: BIND narrow1 m5 = 41610
      o3     : BIND narrow1 m5 = 23925

The range check is the part worth having. Every finding before this rested on
*agreement between implementations*, which always leaves open whose model is
right -- and that question cost a whole iteration of verifying narrow semantics
against Rattle directly, 190 operator cases and 136 shift amounts, before the
findings could be trusted. A value outside its own type's range needs none of
that. It is wrong on its face.

Two honest limits, both found by running it:

* Instrumenting **changes the program**. The printed `m5` read 23925 where the
  plain build gave 23669, because a `println!` after every binding is a
  different program to compile. The range check survives that; "the first
  binding where the levels differ" is where to start reducing, not the finding.
* It needs the campaign's **exact** configuration. The first run passed
  `--swarm` without the campaign's `--schemas` list, regenerated a different
  program with no narrow bindings, and said so rather than reporting nothing.

The general lesson is about what kind of evidence to prefer. Given a choice
between "two implementations disagree" and "this value cannot exist", the
second is worth more, costs less to establish, and should be looked for first.

## AV. The reducer was broken four ways, and had never worked

Asked to debug the two findings, the first thing that needed debugging was the
tool for debugging them. Eight rounds of hand-built probes had gone into the
first reduction; the reducer that exists for exactly that was broken in four
independent ways, each sufficient on its own to make it useless.

**1. It ignored `--swarm`.** `cmd_reduce` called `generate(seed, opts.config)`
while `test_one` on the next line called it *with* `swarm=opts.swarm`. For a
swarm seed those are different programs. So it verified that one program
reproduced and then shrank another. Every campaign this project has run used
`--swarm`, so the reducer has never once worked on a real finding -- and the
unrelated programs it printed had looked like reduction failures rather than
like the wrong input.

**2. It never checked its premise.** Having regenerated the wrong program it
announced "keeping RUN_MISMATCH" regardless. The program it was shrinking --
`shape4`, built from structs and enums and no narrow width at all -- agrees
with the oracle, with rustc, and with both Rattle levels. It now judges the
program it is about to shrink and refuses to start if that does not reproduce.

**3. `_smaller` ignored call sites.** `Program.size()` sums its *functions*, so
dropping a call changes neither it nor the function count -- and the guard
compared only those two. On a one-function program with no droppable bindings,
every candidate offered was a dropped call site, every one looked no smaller,
and `shrink` returned after **zero probes** while reporting "43 -> 43 nodes"
and printing its input back as the reduction. Call sites count now.

**4. It did not know the expression types added since it was written.**
`_roots` returned `[]` for `narrow`, `wide` and `simd`, so those bodies had no
reducible positions at all -- forty-three of them, in the function under
investigation. `_child_container` and `_to_child` did not know them either.

After the fixes: 43 paths where there were none, 29 candidates where 5 were
offered and 0 accepted, and the finding reduces from five call sites to one --
`narrow1(7, 65536, 4294967294)`.

The pattern is the one from section AU, in a new place. Three of these four
report *success* while doing nothing: "keeping RUN_MISMATCH" on a program that
does not mismatch, "43 -> 43 nodes" after zero probes, and a reduction that is
its own input. A tool that cannot shrink should say so, and each of these said
the opposite.

## AW. Three checks in one task that would have passed on an empty program

Verifying the new `--no-narrow-widths` switch took four attempts, and the first
three each reported a clean result while measuring nothing.

1. `gen --seed 1` with and without the flag: both "0 casts". One seed that
    generates no narrow code either way cannot distinguish a working switch
    from a missing one.
2. Sixty seeds, still both 0 -- because `narrow` is gated behind
    `--no-contracts`, which the command did not pass. The schema was
    unreachable in both arms.
3. Sixty seeds with `--no-contracts`, still both 0 -- because `gen` prints a
    *summary* and writes the source to a directory. The grep was reading
    "nodes 47" and "expects checksum ...", where `as u16` was never going to
    appear whatever the generator did.

Only the fourth, which grepped the written `src/main.rt`, separated the arms:
23 casts across 8 of 60 seeds by default, 0 with the flag.

Each wrong version produced the output a *working* switch would produce. The
question from section AU -- "what would this report if it did nothing at all?"
-- catches all three, and the specific form it takes for a suppression flag is
that **the control arm has to be seen doing the thing being suppressed.** A
suppression test that never observes the behaviour in the first place is
measuring the harness, not the flag.

The same reading explains the no-op flag that prompted this: `--narrow-widths`
was `store_true` against a default that had since flipped to `True`, so passing
it changed nothing, while its help text still read "off until the narrow_u8
probe has run". It had been inert for as long as the default had been true, and
nothing failed, because a flag that does nothing looks exactly like a flag whose
work was already done.

## AX. Three pattern forms, probed before being generated

Destructuring existed but in one form only: flat, every field named, one level,
`let Rec { f0: a, f1: b } = v;`. Three extensions went in, and each was asked of
the compiler first rather than assumed -- the practice that the `narrow_u8` and
`simd_u32` probes established, and that the five vacuous checks of section AU
argued for.

| form | probe | answer |
|---|---|---|
| nested struct pattern | `let Outer { f0: Inner { g0: p, g1: q }, f1: r } = v;` | `nested 216` = (7+11)×12 |
| `_` in a field position | `let Outer { f0: Inner { g0: p, g1: _ }, f1: r } = v;` | `wild 84` = 7×12 |
| nested tuple pattern | `let (p, (q, r)) = v;` | `tup 30` = 7+11+12 |
| `_` on a composite field | `let Outer { f0: _, f1: r } = v;` | `ws 12`, `wb 4` |

All accepted, all computing the right answer. The last was its own question: a
wildcard might plausibly fail to *consume* a linear field, and the linearity
checker would have been right to object. It does consume it, for a struct field
and for a `Box` one.

**The gate was wrong where the syntax was not.** The wildcard first fired only
when `part.kind == "u32"`, which seemed the conservative reading of a probe
that had used a `u32` field. It produced 0 wildcards in 119 seeds. Counting the
pattern positions explains it: of 156, the kinds were array 30, generic 29,
tuple 27, enum 26, struct 23, box 18 -- and **u32 just 3**. Generated structs
hold composite fields almost always, so a rule about `u32` fields was a rule
about nothing. With the gate widened (and the composite case probed first), 31
of 88 patterns carry a wildcard and 22 nest.

That is section AW's lesson from the other side: there, a check could not see
the behaviour it meant to suppress; here, a feature could not reach the
positions it meant to occupy. Both look like working code, and only counting
tells them apart.

The evaluator got a negative control rather than a clean run taken on trust.
Reversing a nested pattern's binds crashed -- which proves the path is reached,
but not that a wrong *value* would be caught -- so a subtler break followed:
adding one to each value bound inside a nested pattern. That gives 3
disagreements against rustc where the correct code gives 0. The test has power
over exactly the thing it was written for, which a passing run alone never
shows.

## AY. A crash filed against the component that could not have caused it

Campaign 18's first finding was `GEN_BUG` on seed 21000104, step `generator`,
detail `ZeroDivisionError('integer division or modulo by zero')`. That is three
pieces of information and two of them were wrong.

The generator does not divide. `div_k` and `mod_k` pin their divisor to a
constant in `[1, 2^16]` via `const_args` and `const_range`, so no generated
program can divide by zero. Six attempts to reproduce it therefore failed:
`generate` alone over 400 seeds, then the exact CLI config over 1,000, then the
oracle, then the coverage accumulator, then the whole `test_one` with
`engine=none` -- all clean. A seventh, on the host with the real engine, printed
the traceback: `mutate.py:211` in `_differs`, through `checksum`, to
`ops.py:217`.

The cause was the catch site:

    try:
        covered.add(generate(seed, opts.config, swarm=opts.swarm))
        return test_one(seed, opts.for_slot(slot), found)
    except Exception as error:  # a generator bug is a finding too
        report.steps.append(Step("generator", GEN_BUG, repr(error)))

Two statements under one `except`, and the label names only the first. Anything
that goes wrong in generation, building, running, judging or mutation is filed
as a generator bug. **A finding that names the wrong component is worse than one
that names none**: it does not merely fail to help, it actively directs the
search away from the fault. The two are now caught separately, and `_traced`
adds the innermost frame -- file, line, function, source -- because
`ZeroDivisionError('integer division or modulo by zero')` localises nothing on
its own.

The defect itself was a policy applied to all but one line. `_differs` already
held, in a docstring longer than the function, that an evaluation which throws
is "a fault in *this* oracle, not evidence about the two programs" -- a lesson
learned from two `UNSOUND` findings filed against a prover that was right. The
per-function loop catches accordingly. The `checksum` comparison on the first
line predates that reasoning and was never brought under it. A mutant may write
`0` where `div_k` requires nonzero; `checksum` raises; the exception leaves the
module whose stated policy is to swallow it.

Worth noting what did *not* go wrong: the generator, which was blamed for an
hour, and the new pattern code, which was the obvious suspect because it had
shipped minutes earlier. The timestamps ruled out the "stale code on the host"
theory (the finding is 73 seconds after the restart) and `md5sum` on both sides
ruled out a failed sync. Checking those two cheap things before theorising
would have saved most of the hour.

## AZ. The root cause was in the disassembly, not in the source tree

Asked for the root cause, the first instinct was to read the compiler, and it
produced a sequence of plausible wrong answers. Each was checked and discarded
by reading a little further:

* `cast_value` converts without extending, `truncated_value` extends -- so
  perhaps narrowing casts take the wrong one. But `convert` already truncates.
* `word_binary` re-extends only `if may_wrap(op)` -- so perhaps `may_wrap`
  omits an operation that overflows the width. But it covers every `wrapping_*`
  and `Shl`.
* `shift` emits `Shift(op, Rax)` on the 64-bit register, where x86 masks the
  count mod 64 rather than to the type's width -- but `wrapping_shl` is not
  `is_common`, so it routes to `move_bits`, which masks with `last_bit` first.
* `move_bits` leaves the result unextended and `funnel` documents that it does
  -- but the caller's `_ =>` arm extends immediately after.
* `o3` versus default is a difference of *fuel*, so perhaps optimisation
  stopping partway leaves inconsistent code -- but fuel bounds inlining and
  specialisation, not correctness.

Five readings, five dead ends, and each one felt like the answer while it
lasted. What settled it in one step was `objdump`. The functions survive as
real symbols, and the fault is plain in eight instructions: the `u32`
parameters are zero-extended on entry and never truncated, while the source
reads `(n as u16)` at every use, and `cmp %rsi,%r8` then compares the full
65536 against a value that has been truncated. **The question "which code is
wrong" was answerable from the output; it did not need the compiler's source at
all.**

Two of this project's own claims died with it.

1. "They are not the same defect." They have different triggers and one root
   cause: a narrowing cast emits no truncation, and the compiler
   re-canonicalises only after operations whose low bits depend on nothing but
   the operands' low bits. `max`, `midpoint` and `!` each break that.
2. "The default level is wrong precisely where a shift amount reaches the
   width, on an operation the compiler specifies." The spec citations were
   right -- `amount_of` really does mask to `width - 1` -- and the conclusion
   was wrong: the emitted code masks correctly (`wrapping_shr(27)` becomes
   `shr $0xb`). Reducing the amounts mod 16 removed the two `rotate_left`
   calls, and a rotate is a funnel shift whose downward half drags high garbage
   into the low bits. **A successful experiment localised a trigger and was
   read as a cause.**

The pattern across AU, AW, AX and now AZ is one pattern: a result that is
consistent with the hypothesis is not the same as a result that distinguishes
it. `masked` returning the right answer was consistent with "the shift amounts
are mishandled" and equally consistent with "removing two rotates removed the
operations that move garbage downward", and nothing in the experiment chose
between them.

## BA. Campaign 18: the negative result that justifies the positive one

Campaign 18 ran with `--no-narrow-widths`, to find out whether anything is
broken outside the class that two campaigns had been saturated by. In roughly
2,550 seeds it produced **no miscompilation at all** -- its one finding was a
crash in this project's own mutator.

That is worth as much as a finding. Campaigns 16 and 17 filed 110
`RUN_MISMATCH`es, every one of them a program containing a `u8`/`u16` cast, and
the obvious worry was that the generator simply produced narrow code more often
than anything else. Suppressing the class answers it: the other twelve schemas,
at volume, agree with the oracle, with rustc and across both optimisation
levels. **The narrow-width defect was not merely the easiest to hit, it was the
only one being hit.**

Two campaign findings in a row were my own code, which is its own signal:

* `ZeroDivisionError` in `mutate._differs`, from a mutant writing `0` where
  `div_k` requires a nonzero divisor (section AY).
* `OverflowError('int too big to convert')` from `swap_bytes`, from a mutant
  putting an **exact** operator -- one carrying a no-overflow obligation, which
  the generator refuses outright when contracts are off -- where a wrapping one
  stood. `swap_bytes` is merely where the out-of-range value first met an
  operator that could not hold it.

Both are the same gap: `_perturb` filters candidate swaps by type signature
alone, while the generator also filters on `cfg.contracts or not op.obligation`
and on interval validity. Its docstring promised "type-correct, interval-safe";
the first was true, the second was a statement about static ranges and not
about the values a mutant is then evaluated with. It now checks the promise by
evaluating each candidate and retrying if the oracle cannot.

The reporting fix from AY paid for itself within one campaign: the second crash
arrived labelled `harness` rather than `generator`, with
`at ops.py:568 in <lambda>` and the offending source line, and was located in
one step instead of seven.

### The test that tested nothing, again

The first regression test for this generated 60 seeds, built four mutants each,
and asserted the oracle did not raise. It passed. It also passed with the fix
removed -- none of those 240 mutants overflowed. Only replaying campaign 18's
own seed (21002550) under campaign 18's own configuration reproduces it, and
that is what the test does now: it fails without the guard and passes with it.
Four sections of this file now say the same thing, and it keeps needing saying.

## BB. Campaign 19: the amplifiers, and what a correlation does not mean

Campaign 19 put narrow widths back on with the truncation-revealing constants
and found 52 `RUN_MISMATCH`es in about 2,810 seeds -- a 1.8% hit rate against
nothing at all from campaign 18's 2,550 seeds with the class suppressed.

Two things came out of it that the single reduced cases could not give.

**Both widths are affected, `u8` more than `u16`.** Of the 52, thirty-five hold
only `u8` casts, eighteen only `u16`, eight both. The finding files had said
`u16` throughout because that is what the first two reductions happened to use.

**The operations that correlate with failure are the ones that read the whole
register.** Against a control of 291 generated narrow programs that do not
fail, the excess is `count_zeros` +29.2 points, `swap_bytes` +16.4,
`count_ones` +15.1, `leading_zeros` +13.6, `saturating_sub` +13.4, `max` +13.2
-- against `wrapping_add` +5.4 and `reverse_bits` +2.3. Bit counting, byte
swapping, comparison and saturation limits all depend on bits above the type's
width; the operators whose low bits depend only on their operands' low bits
show almost nothing. That is the root cause showing up in aggregate, found
independently of the disassembly that established it.

### The correlation nearly became a false mechanism

`count_zeros` at +29 points looked like a sharper, smaller reproducer: counting
zeros of a `u16` held in a 64-bit register should give 48 extra. A six-function
probe says otherwise -- `count_zeros`, `count_ones`, `leading_zeros`,
`trailing_zeros`, `swap_bytes` and `reverse_bits` applied directly to a single
narrowing cast are **all correct**, at both the values that expose the fault
elsewhere.

So these operations do not create the fault. They *amplify* one already
present, turning a latent non-canonical register into a visibly wrong answer.
The correlation is real and the obvious reading of it was wrong, which is the
same shape as section AZ: a result consistent with a mechanism is not evidence
for that mechanism over the alternatives.

It also explains a pattern that had been accumulating without explanation:
every attempt at a small reproducer has failed. `1u16.max(n as u16)`,
`1u16.midpoint(n as u16)`, `(!(n as u16))`, and now six bit-counting
operations, are each correct in isolation. The fault needs the composition
that leaves a register untruncated in the first place, and no single operation
applied to a single cast will produce it.

### Measuring a change against its own before

The deepening this round favours one parameter inside a narrow function, so a
single source is cast repeatedly -- the shape both reductions share, where
`(n3 as u16)` occurs five times. The first measurement said "83% of casts go to
the most-cast parameter", which is a number that means nothing alone. Measured
before the change: 72% overall, and 60% on the multi-parameter functions where
the setting can actually bite, against 74% after. That is the claim; 83%
was mostly an artefact of one-parameter functions, where concentration is 100%
by definition.

## BC. Why the narrow-free campaigns find nothing, from the instruction set

Campaigns 18 and 20 have now run about 5,390 seeds with `--no-narrow-widths`
and found no miscompilation at all, against 52 in 2,810 seeds with the class
on. Before treating that as weak fuzzing, two things were measured.

**Coverage is not the explanation.** `stats` over 800 programs in campaign 20's
exact configuration exercises all thirteen schemas at 75 nodes per program, and
the only operators never generated are the six `*_exact` ones -- correctly, as
they carry obligations and contracts are off. The non-narrow space is being
covered.

**The instruction set is the explanation.** The disassembly of the reduced case
opens with

    72e1:  mov    %edi,%edi
    72e3:  mov    %esi,%esi
    72e5:  mov    %edx,%edx

which is the x86-64 zero-extend idiom: every write to a 32-bit register clears
bits 32-63. So a `u32` is canonical *for free*, with no instruction needed to
keep it so, and a `u64` fills the register with nothing above it to be wrong.
`u8` and `u16` are the only widths that need an explicit `movzx` to stay
canonical, and they are exactly where it is missed.

That reframes the negative result. The narrow-free campaigns are not failing to
find this defect class; they are searching a space where it **cannot exist**.
It also predicts that no amount of `u32`/`u64` fuzzing will ever surface it,
and that `u8` should break more often than `u16`, having more bits above the
width to be wrong about -- which campaign 19 had already shown independently,
with 35 `u8`-only findings against 18 `u16`-only.

### The deepening, and a campaign deliberately not restarted

The narrow schema chose one width per function, so each function had exactly
one truncation boundary -- the thinnest version of the shape the defect needs.
A `recast` node now passes a sub-expression through the other narrow width and
back, `((x as u8) as u16)`, giving a second boundary inside the expression and
putting both widths in one function, which the width census had recorded as
never generated. 183 of 199 narrow programs now contain one; 250 seeds agree
with rustc.

Campaign 20 was left running rather than restarted to pick the change up. It
suppresses narrow widths, so `recast` cannot appear in it at all, and
restarting would have discarded 3,400 seeds of an accumulating negative result
in exchange for nothing. The loop's instruction is to launch the next campaign
each round; doing so here would have been motion rather than progress.

## BD. A campaign that could have reported "all correct" by failing to build

Campaign 21 moved the non-narrow hunt to `--big` -- 373 nodes per program
against 76 -- on the reasoning that composition was essential to every narrow
reproduction and that 76 nodes may simply be too small for anything else to go
wrong.

Its first finding arrived within thirty seconds, and was not a compiler bug:

    error: a type or a bound here is circular, or too large or deep for
    `--search-depth`

A `canary_false` mutant is *meant* to be rejected, and this one was -- for the
wrong reason. The harness said so itself: "rejected, but not on a proof goal --
the mutant may not be testing what it was meant to". That check earned its
keep; without it the rejection would have counted as the mutant working.
`--big` programs exceed the compiler's type search depth, so every canary
mutant at that size is vacuous, and the campaign runs with `--mutate 0`.

The more interesting hazard was the next one. **A campaign whose programs all
fail to build reports zero findings, which is indistinguishable from a campaign
whose programs are all correct.** Having just claimed ~7,810 clean narrow-free
seeds as a meaningful negative result, the same claim about `--big` would have
been worthless if the builds were failing. So it was checked rather than
assumed: no `BUILD_FAIL` filed, `bazel-bin` present in the live workspaces,
seeds advancing at about 35 per minute (against 109 for the smaller programs,
which is the expected cost), and the programs genuinely large -- 9 and 11
functions, 4.4 KB and 12 KB.

That is section AW's question asked of a campaign instead of a flag: what would
this report if it were doing nothing? Zero findings, in exactly the shape that
zero findings takes when everything is fine.

## BE. The coverage census, and the pass nothing had ever reached

Operator coverage was nearly complete -- `stats` showed every operator
generated except the six `*_exact` ones, correctly excluded with contracts off.
That is one dimension. The question it does not answer is which *language
constructs* the generator never emits at all, so the corpus was counted against
Rattle's own: 2.7 MB of generated code against 2.9 MB of the compiler's tests,
examples and library.

| construct | Rattle's corpus | mine |
|---|---|---|
| `impl .. for` | 1171 | 0 |
| `type ` | 1131 | 0 |
| `const ` | 1153 | 0 |
| `unsafe` | 801 | 0 |
| `trait ` | 787 | 0 |
| `Option<` | 711 | 0 |
| `dyn ` | 363 | 0 |
| `.iter()` | 329 | 0 |
| `if let` | 129 | 0 |
| `loop {` | 109 | 0 |
| `match ` | 520 | 45 |

Several of these are front-end surface and unlikely to produce a wrong answer.
One was not, and the compiler says so itself.
`compiler/backend/passes/optimize/src/passes/devirtualize.rt`:

    Makes a call direct where inlining has shown its `dyn`'s table or its
    function pointer.

With zero `dyn` and zero function pointers in the corpus, **that entire
optimiser pass had never run on a generated program** -- and dispatching
through the wrong table entry is a way for a backend to be wrong while still
returning a value, which is this project's target exactly.

A probe came first, as usual, and found the one requirement: `trait T: Drop`.
Without it the build fails with "a value that can't be dropped is lost here",
because a trait object whose method takes `&self` is a linear value the call
never consumes. Rust has no such bound, so the twin omits it.

The schema is validated at three levels, not one: 150 seeds agree with rustc,
the wire round-trip preserves the checksum, and -- the one that actually
matters -- a generated program built by **Rattle** printed
`checksum 4b5c0bbb199ce73c` against an oracle of `4b5c0bbb199ce73c`. Agreement
with rustc says nothing about whether Rattle accepts the construct at all.

### Two latent faults the schema exposed by being new

Adding a schema touched five integration points, and two of them were already
wrong for anything new.

**`call_site` had the fallthrough inverted**, and its own comment said so:
"Third schema in a row to need adding here, each one handed a *slice* by the
fallthrough until it was." Mine was the fourth. The common case -- a function
taking its declared `u32` parameters -- was an `isinstance` list that every new
schema had to be added to, while the rare slice-taking case was the default. It
is now the other way round, and a future schema needs no change there.

**`main_fn` dropped the call silently.** Its `elif` chain had no fallthrough at
all, so an unhandled kind emitted *no call* while the oracle went on counting
one. Every program using a new schema would have reported `RUN_MISMATCH` --
a false finding shaped exactly like the real miscompilations this project
hunts, and the most expensive possible way to be wrong. It now raises, with a
test that asserts it raises.

`wire.fn_to_json` did the right thing by comparison: it already ended in
`raise TypeError(fn)`, so it failed loudly the moment a `Dispatch` reached it.
That is the difference between a missing case that costs a minute and one that
costs a day.

## BF. Reading the optimiser's own pass list as a coverage map

The construct census of section BE answered "what does the generator never
write". A sharper question is "which part of the compiler does it never
reach", and the backend answers it directly: each pass in
`compiler/backend/passes/optimize/src/passes/` opens with a one-line statement
of what it does, which says what a program must contain for it to run at all.

| pass | needs | reached |
|---|---|---|
| `control`, `fold`, `propagate`, `sweep`, `separate` | ordinary code | yes |
| `inline`, `specialize`, `quick-specialize` | calls, generics | yes |
| `split` | a struct or enum local | yes, `shape` |
| `pick` | a load at an index | yes, arrays |
| `promote` | an address used to load and store | yes, `mutate` |
| `devirtualize` | a `dyn`'s table or a function pointer | **no** -> `traits` |
| `resolve` | a reader of a **trait's constant** | **no** -> this round |
| `atomics` (a pass of its own) | an atomic | **no** -> `--globals` |

Two were still unreachable after the trait schema went in. `resolve` -- "Gives
the reader of a trait's constant the body that it has at a known impl" --
needs an associated constant, and the schema had only a method. `atomics`
needs an atomic, and `globals_count` defaults to `(0, 0)` with no campaign ever
passing `--globals`, so not one generated program in this project's history has
contained one.

Both were probed before being generated, and both work: `c 11 5000 a 23`, which
is `7 + 4`, `1000 * 5`, and `10 + 13` for a store, a load, a `fetch_add` and a
load.

### Where the twin had to stop being a copy

Adding the constant broke the Rust twin outright -- 150 of 150 seeds
disagreeing, in two seconds, which is the signature of a twin that does not
compile rather than one that computes something else:

    error[E0038]: the trait `Tr13` is not dyn compatible

**Rust will not build a `dyn` for a trait with an associated constant. Rattle
will** -- the probe compiled and ran exactly that. So for the first time the
twin cannot mirror the structure, and it no longer tries: it puts the constant
and the method on inherent impls and dispatches with an `if`/`else` chain,
computing the same number by a route Rust allows. The twin is a value oracle,
not a structural copy, and this is where that distinction started to matter.
What the `dyn` itself compiles to is tested by the Rattle build and by
comparing its two optimisation levels against each other, which is where a
devirtualisation fault would show anyway.

Validated at three levels once more, because agreement with rustc says nothing
about whether Rattle accepts the construct: 150 seeds against rustc, 149 unit
tests, and a generated program **built by Rattle** printing
`checksum 748fd83e70ae86a4` against an oracle of `748fd83e70ae86a4`.

One stale test came out of it -- `": Drop { fn "` no longer matched once the
trait became multi-line. It now asserts the divergence itself: `Box<dyn ` in
the Rattle source, no `dyn ` in the twin, and the constant present in both.

## BG. Equivalence modulo inputs, which this project was already set up for

The literature's most productive idea after random generation is Le, Afshari
and Su's equivalence modulo inputs (PLDI 2014): take a program and the inputs
it runs on, change code those inputs never reach, and the output must not move.
It needs no oracle for the value -- the original program's own output is the
reference -- so a difference is a compiler fault by construction.

The usual cost is knowing what ran, which needs a profiler. Here it was nearly
free: this project already has an interpreter that walks the same statements
the binary will, so `flow.run` now collects the path of every branch it enters
and everything else is dead for those inputs. Across 79 generated flow programs
there are 1,092 branch sides, of which the inputs take 118 -- **974 places to
insert code that must not matter**, about twelve per program.

What goes in is deliberately not inert: an assignment to a variable the
function goes on to read, with an expression lifted from elsewhere in the same
program. If the compiler hoists it, speculates it or merges the branch wrongly,
the checksum moves. The guard that keeps this honest is absolute and cheap --
the oracle is re-run on the mutant, and one whose *oracle* checksum differs is
discarded, because that means the branch was not dead and the difference is
mine.

### Four rounds of invalid mutants, each found by a compiler and not by me

The analysis was right from the start; the *insertion* was wrong four times,
and every time a compiler said so rather than a test of mine.

1. **Out-of-scope target.** `_writable` collected every assignable name in the
   function, including `let`s in sibling branches. Rustc rejected a third of
   the mutants. Now only names in scope *at the insertion point* are used --
   parameters, plus `let`s that precede it, plus the enclosing loop counter.
2. **Out-of-scope expression.** The same mistake on the other side: an
   expression lifted from a sibling branch may name that branch's `let`. The
   pool is now filtered by whether its free variables are visible here.
3. **Wrong type.** Ten mutants failed with `E0308: mismatched types`, because
   the pool holds every expression in the body and `If.cond` is a `bool`.
   Filtered to `u32`.
4. **Immutable target**, and this one only Rattle caught: "a variable that
   isn't `mut` is assigned twice". `Let.mutable` is fixed when the program is
   generated, not recomputed at emit time, so assigning to a binding that was
   never reassigned is invalid. The mutant now marks that `let` `mut`, which is
   a compile-time property and cannot change what executed code does.

After the four: 55 of 69 programs yield a mutant, all 55 agree with the
original under `rustc -O`, and **zero fail to compile**. Then 40 seeds built and
run by Rattle itself, all OK, no `BUILD_FAIL`.

The order matters. Validating against rustc first was cheap and caught three of
the four; the fourth needed Rattle, because Rattle's rules are stricter. Had
this gone straight to a campaign, every one of those four would have arrived as
a `BUILD_FAIL` finding -- the compiler refusing code that was genuinely invalid,
filed as though the compiler were at fault.

One more of the same: the first run against Rattle filed nine `PROOF_OPEN`
findings, because `write_crate` was called without `proved=opts.proved` and
defaulted to running the prover on a campaign that had asked for `--unproved`.
Nine findings, none of them about anything.

## BH. Campaign 24, a fifth invalid insertion, and EMI that reaches live code

Campaign 24 ran about 3,029 seeds with EMI on and produced one finding, which
was mine: `emi:build BUILD_FAIL` on seed 27000084, and the error names it
exactly.

    error: expected `Atomic<u32>`, found `u32`
      --> seed-27000084/emi/src/main.rt:36:14
       |
    36 |         G0 = x3;

`_in_scope` collected `GlobalSet` names as assignable locals, but a global here
is an `Atomic<u32>` written with `.store(..)`, not with `=`. That is the fifth
distinct way this one insertion has been invalid -- after out-of-scope target,
out-of-scope expression, wrong type, and immutable target -- and the second
found only by Rattle rather than by rustc. The pattern is consistent: the
*analysis* of which code is dead has been right every time, and what to put
there has been wrong five times.

A negative control confirmed the fix rather than assuming it: with the bug
restored, 5 of 88 mutants assign a static with `=`; with it fixed, 0.

### Live code, from the later EMI work

Athena and Hermes make the point that confining mutation to dead regions leaves
most of a program untouched. The cheapest transformation that reaches live code
and is still unconditionally meaning-preserving is to replace a statement `S`
with `if c { S } else { S }`: both arms are the same statement, so the result
cannot depend on `c` however it evaluates. It aims at `control.rt` --
"Simplifies control flow, and threads jumps" -- and at whatever merges
identical arms.

It yields far more than dead-branch insertion, 99 mutants from 119 programs
against 62 from 79, because live statements are plentiful where dead branches
are not. 47 pairs agree under `rustc -O` with **zero** compile failures on the
first attempt -- the scope filtering and the `let` exclusion carried over from
the four earlier rounds, which is the first time that work paid forward instead
of being relearned.

The one case needing care: a `let` must not move inside a branch, since the
binding would stop being visible to the statements after it. `Break`,
`Continue` and `Return` are excluded for the same reason.

Both modes alternate by seed parity so the cost stays at one extra build. And
because "both modes ran" is exactly the sort of claim that has been false here
before, it was checked: `-v` prints only failing steps, so the log could not
confirm it, but the kept crate directories can -- 2 `emi-insert` and 3
`emi-mirror`.

## BI. The other arm of `extend`

Campaign 25 added nothing: about 3,014 seeds with both EMI modes, no findings.
The cumulative narrow-free total is now roughly 15,000 seeds across campaigns
18, 20, 21, 22, 23, 24 and 25 with no miscompilation.

The gap for this round came from re-reading the function the confirmed defect
lives in. `codegen/baseline/src/number/scalar.rt`:

    pub fn extend(&mut self, scalar: Scalar) {
        if scalar.is_signed() { self.extend_if_signed(scalar); }
        else { self.zero_extend(scalar.width()); }
    }

and `extend_if_signed` emits `SignExtend` for `I8 | I16 | I32`. **Two
implementations, and the corpus had only ever exercised one of them at a narrow
width**: the `narrow` schema was `u8`/`u16` and the `signed` schema was `i32`.
The known defect is a missing `zero_extend`; nothing had tested the arm that is
supposed to emit `SignExtend`.

A probe confirmed `i8`/`i16` arithmetic, and rustc and Rattle agreed exactly on
all four hand-written values -- as minimal forms always do here.

### What had to be excluded rather than modelled

Most operators are identical on the bit pattern in two's complement:
`wrapping_add`, `wrapping_sub`, `wrapping_mul`, the bit operations, the
rotates, `wrapping_shl`, `reverse_bits`, `swap_bytes`. Four read the sign and
got signed implementations: `min`, `max`, `saturating_add`, `saturating_sub`,
plus `wrapping_shr`, which becomes an arithmetic shift.

Two are **not generated at a signed width at all**. `abs_diff` on `i8` returns
`u8`, so it needs a cast this schema does not emit, and `midpoint` rounds
towards zero for a signed type. Both could be modelled with more care; neither
is, because generating something the oracle cannot model exactly is precisely
how a tool starts filing its own errors as findings, which this project has
done enough times to recognise.

### The bug the new widths exposed in old code

250 seeds, 35 disagreeing with rustc. The operators were not at fault -- 1,296
operator cases and 736 shift, rotate and width cases all agree -- and finding
that out first was what made the real cause obvious by elimination.

It was the `recast` node added two rounds earlier: `((x as i8) as u16)`
**sign-extends** on the way back out, so it is 65535 for `x = 255`, not 255. The
evaluation was a single mask, which was correct for exactly as long as every
width in the table was unsigned. Adding two signed widths made a two-round-old
line wrong without touching it.

Afterwards: 250 seeds agree, 149 unit tests pass, all four widths appear in
roughly half of programs each, and a generated program built by Rattle prints
`checksum 7d404e181dda5731` against an oracle of `7d404e181dda5731`.

### Campaign 26: the signed path breaks at roughly 23%

The first ten seeds produced three findings, and the first 145 produced 34 --
about **23%**, against 1.8% for the unsigned narrow campaign and zero across
~15,000 narrow-free seeds.

The evidential structure is the one that matters, and it was checked before
anything was claimed, because a brand-new oracle is the obvious suspect:

       twin:debug      -> OK          (rustc -O0 agrees with the oracle)
       twin:release    -> OK          (rustc -O2 agrees with the oracle)
       rattle:build    -> OK
       rattle:run      -> RUN_MISMATCH
       rattle:build-o3 -> OK
       rattle:run-o3   -> RUN_MISMATCH

Both rustc levels agree with the oracle; Rattle disagrees at both of its own,
and on seed 29000002 with two *different* wrong values. The oracle behind this
is not taken on trust either: 1,296 signed operator cases, 736 shift, rotate and
width cases, and 250 whole programs all agree with rustc.

Two campaigns' worth of searching outside narrow widths found nothing, and the
one place the instruction set says a fault can hide -- a width needing an
explicit extension -- is broken on both of its arms, the signed one far worse.

## BJ. Campaign 26 saturated at 25%, and the widths that need two registers

Campaign 26 reached 858 `RUN_MISMATCH` findings in 3,419 seeds -- **25%** --
and classifying them settles the question the single reduction could not:

| contains | count |
|---|---|
| signed narrow only | 166 |
| unsigned narrow only | 20 |
| both | 674 |

**166 programs with only signed widths fail**, so the signed defect stands on
its own rather than needing the unsigned one alongside it. Reduced, it gives
`OUT OF RANGE 34117` from a function whose body is `(i8 expression) as u32`,
where 34117 is `0x8545` and its low byte is 69 -- the right answer, with debris
above, the same signature as the unsigned findings.

### The next place the register file suggests

`is_signed` in the backend matches `IntTy::I8 | I16 | I32 | I64 | I128`, so
there is a 128-bit type, and it cannot live in a register. It goes through
`codegen/baseline/src/long.rt` -- `narrow_long`, `funnel`, `shifted_left` --
a separate implementation from the scalar path, and nothing generated had ever
been wider than `u64`.

The reasoning that picked it: every finding so far is at a width needing an
*explicit instruction* to stay canonical, because `u32` and `u64` are canonical
for free on x86-64. The widths needing *two registers* are the other departure
from the easy case.

It cost two lines. `narrow.py` already carried `WIDTHS`, `mask_of`,
`is_signed`, `as_signed` and per-sign operator variants, so adding `u128` and
`i128` to the table made the whole machinery apply -- generation, rendering,
evaluation, the wire format and the reducer. Writing a parallel module would
have duplicated all of it.

### And broke the same boundary line a third time

50 of 200 seeds disagreed with rustc. Not the operators: the final cast. The
oracle returned the computed value unmasked, which was correct for exactly as
long as every width in the table fitted in 32 bits. `u128` does not, and
`(x as u32)` truncates.

That is three rounds in a row where the *new width* was fine and a line about
the *boundary* was wrong -- the signed recast two rounds ago, the signed
sign-extension last round, the wide truncation now. The operators get probed
and differential-tested; the conversions at the edges are where the assumptions
live, and each one held only for the widths that existed when it was written.

## BK. The 128-bit hypothesis was wrong, and a schema that fell out of every campaign

Campaign 27 produced 498 findings in 2,846 seeds, and the classification is the
result:

| contains | count |
|---|---|
| 128-bit only | **0** |
| narrow (8/16) only | 194 |
| both | 304 |

**Not one finding is 128-bit alone.** Every single one contains a sub-register
width, so the register-pair path shows no independent defect and all 498 are
the already-known narrow bugs arriving again.

So the reasoning that chose 128-bit was wrong, and worth recording as wrong: it
was that every finding sits at a width needing an *explicit instruction* to stay
canonical, so the widths needing *two registers* were "the other departure from
the easy case". They are a departure, and they are correct. The fault is
specific to sub-register widths, not to unusual widths in general. The
hypothesis cost two lines to test and one classification to refute, which is
the right price for a wrong idea.

### A gap made by my own campaign commands

Checking what the recent schema lists actually contained --
`narrow,bits,wide,pure,flow,shape,traits` -- turned up something the construct
census could not see, because it compares the *generator* against Rattle's
corpus and not the generator against itself: **`floats` has been absent from
every campaign since 17.**

`number/float.rt` is a separate backend implementation using different
registers, and it had been excluded for eleven campaigns by nothing more than
the schema lists I was typing. The gap analysis kept looking for constructs the
generator could not produce and missed one it produces fine and was never asked
for.

Floats generate without contracts in both `MaybeNan<f64>` and plain `f64`
forms, 200 seeds agree with rustc, and a generated program built by Rattle
prints `checksum 399a4b6b11466a1b` against an identical oracle.

Campaign 28 runs them with `--no-narrow-widths`, because a class that fires on a
quarter of programs would otherwise bury whatever else is there -- the same
reason campaign 18 existed.

## BL. Proved builds: auto is sound, and the verdict is about main

Enabling proved builds for spec-less programs (the `auto` default tactic,
section ... this file's latest) opened a proved-campaign hunt: any RUN_MISMATCH
under a verdict would be a real proved miscompilation, and UB self-filters
because a false obligation (an out-of-range narrowing cast) can't be
discharged.

A proved narrow campaign confirmed the filtering: 0 RUN_MISMATCH where the
unproved one had ~25%. A contracts-on proved campaign mapped the proof surface:
`div_k`/`mod_k`, `saturating_*`, `*_exact` and cast obligations all discharge
under `auto` (strong), while function-level `returns`/`returns-goal` relational
specs are where `auto` leaves goals open (weak) -- the only PROOF_OPEN class.

### Two false-finding classes, and a real positive

The no-contracts proved campaign filed UNSOUND. All of it was spurious, in two
ways, and chasing it produced one genuinely good result.

* **No-op mutants.** `spec_shift`, `weak_invariant` and `code_shift` mutate a
  spec or (code_shift) the source. On a no-contracts program there is no spec,
  so spec/invariant mutants are byte-identical to the base; building an
  unchanged program with `expect=reject` files a spurious UNSOUND. Fixed by
  skipping any mutant whose crate matches the base (`_same_crate`).

* **Uncalled canaries.** `canary_false` injects `fn f(a) ensures {result ≡ a+1}
  { a }` -- a false spec that must be rejected. But it is injected *uncalled*,
  and Rattle's verdict is about `main`, so a dead `pub fn` is never theorem
  checked and the crate builds. That is correct, not unsound. The mutant
  machinery was built for contracts-on crates, where it mutates a *called*
  function's spec; uncalled, it tests nothing.

* **The positive:** making `canary_false` *called*, with `auto` on, Rattle
  refuses it -- "grind_qf: the goal does not follow ... if a goal is false, fix
  the code." So `auto` does not prove `a ≡ a + 1`. The default tactic is sound
  on a false goal; it is not a hole.

The lesson is the recurring one in a new place: a soundness mutant that the
verdict's scope never reaches reports rejection-failure while testing nothing.
For the proved RUN_MISMATCH hunt, `--mutate 0` removes the canaries entirely.

## BM. A differential over the team's own gotcha corpus found no real divergence

The dialect tests under `tests/dialect/*/src/main.rs` are the compiler team's
minimal reproductions of front-end gotchas, written as `.rs` and passing under
Rattle. If rustc runs the same source differently, that is a confirmed
Rattle-vs-Rust divergence on compilable code -- a lead with no hand
construction. Sweeping all 71:

* 54 compile under rustc, 17 use Rattle-only features (named impls and the
  like) and don't -- not twinnable.
* Of the 54, 52 run and agree with Rattle (exit 0 both).
* The 2 that "diverged" (`messages`, `tree_model`) are artifacts of the sweep,
  not bugs. `messages` is `std::env::args().nth(1).unwrap()` -- it panics under
  rustc only because the sweep ran it with no argument; Rattle's harness runs
  it with one. `tree_model` is the documented `BTreeMap` drop/clone order its
  own header names.

So the richest available corpus of Rattle front-end gotchas yields no
undocumented Rattle-vs-rustc value divergence. Together with the proved
campaign at zero findings, the picture is consistent: Rattle's documented
front-end divergences are known, the proved path is correct where it gets a
verdict, and a *new* front-end miscompilation is beyond what this generator and
these differentials have reached. That is a result, not a failure -- it bounds
where the remaining risk is (undocumented elaboration corners, reachable only
by a generator that models inference), and it is honest about not having found
one.

## BN. An analysis-test-enhance loop, iteration 1: the division proof was unexercised

A `--bare-proofs` mode (write no proof tactic, so every obligation is reported
as an open goal) turns `goals` into a proof-coverage meter. A 70-program
contracts-on sample, aggregated by goal kind:

  cast 367, loop 275, returns 92, overflow_add 42, overflow_mul 12,
  overflow_sub ~2, and -- the tell -- *no division/remainder goals at all*.

`div_k`/`mod_k` are generated heavily, but their divisor is a constant in
`[1, 2^16]`, so "divisor nonzero" is trivially true and never emitted as a
goal. The division-nonzero proof was effectively unexercised.

**Enhance:** `div_or1`/`mod_or1`, dividing by `(b | 1)` -- a variable forced
nonzero. (AnTT's `|` is a pattern separator, not bit-or; the first cut rendered
`(b | 1)` in the spec and 50% of builds failed to parse. The spec spelling is
`(bit_or b 1)`.)

**Test:** now the goal *is* raised -- `nonzero_div-*`, `nonzero_rem-*` -- and
`auto` cannot discharge it. `x | 1` is nonzero because its low bit is set, bit
reasoning `auto` does not do, so these programs get no verdict (PROOF_OPEN).
That is a thin-automation spot, not a bug: `auto` correctly declines a true
goal it cannot find, rather than wrongly accepting it.

**Confirmed minimal, with the full tactic ladder.** `fn divide(a,b) -> u32 {
a / (b|1) }`, proved:

  * `auto` (default): leaves `nonzero_div-result : 0 < bit_or args.b 1` open.
  * `grind_qf`: "finds no proof" -- no model of `bit_or`, and reports the
    spurious counter-model `b = 0 ⟹ bit_or b 1 = 0`.
  * `grind` (fullest): "did not look into `bit_or ... 1`" -- opaque too.

So no automated tactic proves `b | 1 ≠ 0`. The fact is true (the low bit is
set) but needs a hand-written bit-or lemma; the automation has none. Not
unsoundness -- a documented automation boundary -- but a concrete friction
point: `x | 1`, the usual guard against division by zero, cannot be proved
non-zero automatically.

### Why the thin spots are thin (the meta-finding)

Three of the thinnest proof areas share one cause. `div`/`mod` by a variable
needs `divisor ≠ 0`; `sub_exact` needs `left ≥ right` (its interval guard
`x[0] ≥ y[1]` is false for two full-range params, so it is never selectable);
`overflow_mul` needs a product bound. Each is a *relational or bit* fact that
neither the generator's interval analysis nor the prover's automation supplies.
They are thin because they are hard for exactly the machinery that would have
to exercise them -- which is itself the useful result: the thin-proof frontier
is the relational/bit frontier, on both the generator and the prover sides.

## BO. Iteration 3: observable "generic at another type" is blocked under a verdict

The coverage meter put generic functions at 0%; iteration 2 added identity and
selection helpers (`thread`, `first`), which verdict and run correctly. But
identity generics cannot reveal a *mono-morphization* bug by value --
`identity(x) = x` for any `T`, so specializing it at the wrong type changes
nothing observable.

Iteration 3 tried a generic whose result depends on `T`: `szof<T>(&T) -> u32 {
size_of::<T>() as u32 }`, its byte size folded in at several widths. It does
not get a verdict. The prover keeps `size_of` symbolic -- its ensures are
`2*result < 2^usize_bits` and `result < address_space` (2^48 on x86-64) -- so
`size_of::<T>() < 2^32` is not provable (and is false for a type above 4 GiB).
`auto` leaves `cast-result` open; no verdict.

So there is a tension at the heart of hunting a *proved* "runs at another type"
miscompilation: the generic value that would expose it (a size, a
type-dependent constant) is exactly the kind of value whose obligation the
automation cannot discharge. An observable, verdict-able type-dependent generic
needs a trait with an associated constant (`trait Tag { const N: u32; }`,
impl'd per type), which is the `resolve`-pass territory -- traits, which in turn
do not get a verdict without a hand proof (section BL). The reverted `szof` is
kept out; the identity/selection generic schema stays, exercising the
front end's specialization and inference paths even though it cannot, by value,
catch a mono-morphization fault.
