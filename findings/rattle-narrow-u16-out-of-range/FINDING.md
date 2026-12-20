# Rattle: a narrow-width function returns a value outside its own type

**Found by** rattle-smith, campaign 17, seed 20003057 (`--no-contracts --unproved`).
**Status:** confirmed, deterministic, reduced, and checked in uninstrumented code.
**Related:** `../rattle-default-opt-divergence/` shows the same *symptom* -- a
`(u16 expression) as u32` returning far above 65535 at the default level, with
`o3`, both rustc levels and an independent model agreeing on the right value --
but **not the same trigger**. That one contains no shift or rotate whatsoever,
only `!`, `&`, `wrapping_sub` and `wrapping_mul`, so the out-of-width shift
amount localised below cannot be the general mechanism. What the two share is
narrow intermediates reaching a `u32` untruncated; what produces them differs.

## The fact

`repro.rt` is one function and one call, no instrumentation. Built with
`proved = False`, once plainly and once with `o3 = True`:

    default   checksum af43db82e5cb8ad9
    o3        checksum afa3ea4c866ec456
    oracle    checksum afa3ea4c866ec456

Inverting the checksum fold recovers what `narrow1` returned:

    default   536879206   (0x20002066)   <- exceeds u16 range
    o3             16503   (0x4077)

The body of `narrow1` is `(u16 expression) as u32`. Its result cannot exceed
65535. **No model is needed to call 536879206 wrong**, and nothing was printed
from inside the function to obtain it -- it is recovered from the checksum of a
program whose only output is that checksum.

Checked again without any widening at all: the comparison `a > 65535u32` is a
`u32` comparison driving control flow, and the binary prints `orig OUT OF
RANGE`. Nothing on the deciding path formats or widens the suspect value, so
the earlier worry about `as u64` is answered too.

The low 16 bits of the wrong value are **not** the right answer either
(`0x2066` = 8294, against 16503), so this is not a correct result with garbage
bits above it -- the whole computation differs. Saying only that truncation is
skipped would be more than the evidence shows.

## Root cause, from the generated code

`patprobe::orig` survives as a real function in the binary, so the defect can
be read directly rather than inferred.

The three `u32` parameters are zero-extended on entry and **never truncated**,
although every use in the source reads `(n as u16)`:

    72e1:  mov    %edi,%edi        ; n2, full u32
    72e3:  mov    %esi,%esi        ; n3 = 65536, full u32  <- as u16 this is 0
    72e5:  mov    %edx,%edx        ; n4, full u32

Truncation is applied only *after* selected operations -- `movzwl` after
`imul`, after `shl`. That is sound for an operation whose low 16 bits depend
only on its operands' low 16 bits. It is unsound for one that reads the whole
register, or that moves bits downward. Both occur here:

    732b:  movzwl %r8w,%r8d        ; m6 truncated to 16 bits  OK
    732f:  cmp    %rsi,%r8         ; m6.max(n3 as u16): compares the FULL 65536
    7332:  mov    %r8,%r9
    7335:  cmovb  %rsi,%r9         ; picks 65536, where (n3 as u16) is 0

`max(m6, 65536)` is computed where the source says `max(m6, 0)`. **This is why
the argument has to be 65536** -- a value whose `u16` truncation differs
maximally from its `u32` value. `midpoint`, emitted as `a + ((b - a) >> 1)`,
is the other half: its `shr $1` drags untruncated high bits *down into bit 15*,
which is why the wrong answers have corrupted low bits rather than merely
garbage above them.

The companion finding is the same cause at a different operation: `!(x as u16)`
is emitted as `xor $0xffff,%reg`, which complements the low 16 bits and clears
nothing above them. The baseline generator does it correctly --
`xor rax, -1` followed by `extend` -- so the `xor $mask` form belongs to the
optimizing generator and is valid only on an already-canonical operand.

### What this corrects

An earlier version of this file argued that the defect lay in shift amounts at
or past the type's width, citing the compiler's own formal model
(`amount_of b = both b.low (number (width ty - 1))`, and `rotate_left`'s
`count % bits w`) and the fact that reducing every amount mod 16 by hand gives
the right answer at the default level.

**The citations are right and the conclusion was wrong.** The emitted code
masks shift counts correctly: `(n3 as u16).wrapping_shr(27)` becomes
`shr $0xb`, and 27 & 15 is 11. Reducing the amounts did not repair a shift; it
removed the two `rotate_left` calls, and a rotate is emitted as a funnel shift
whose downward half pulls high garbage into the low bits. `masked` localised a
trigger and was read as a cause.

## Two corrections this file has been through

Worth recording, because both were mine and the second nearly buried the
finding.

1. It first said "the default optimisation level is wrong". The campaign tally
   below has 8 seeds where `o3` is the wrong one and the default right, so
   which level errs depends on the program. What is constant is that they
   disagree. (The companion finding is *not* one of those 8 -- its default
   build is the wrong one too, as here.)

2. It then said the out-of-range value was an artefact of instrumentation.
   That came from a fair worry -- the value 870528878 had been observed through
   `println!("{}", (m7) as u64)`, which is itself a widening and so the very
   path under suspicion -- and from a probe where the same local printed
   untruncated while its arithmetic uses were correct. But the worry was
   wrong: recovering the returned value from the checksum of a program with no
   `println!` of any intermediate gives 536879206, which is out of range just
   the same. **Checking the doubt was right; the doubt was not.**

## Scale

Campaign 17 weighted towards narrow widths produced 42 `RUN_MISMATCH` findings
in roughly 2,800 seeds, every one of them a program containing a `u8`/`u16`
cast. By how the two optimisation levels behaved:

| `rattle:run` / `rattle:run-o3` | count |
|---|---|
| wrong / correct | 18 |
| correct / wrong | 8 |
| wrong / wrong | 16 |

The 26 where the levels disagree are internal inconsistencies: one compiler,
one program, two answers.

## What was ruled out, and how

The obvious suspicion is that *this project's* model of the narrow operators is
wrong rather than the compiler. It was checked directly against Rattle, not
merely against rustc:

* **190 operator cases** -- every narrow operator, at `u8` and `u16`, on five
  input pairs -- agree with the oracle at both optimisation levels.
* **136 shift and rotate amounts** -- 0, 1, 7, 8, 9, 11, 15, 16, 18, 20, 23,
  24, 27, 31, 32, 33, 40, at both widths -- all agree. In isolation the
  compiler masks exactly as its own model says. Note that this does *not* make
  the amounts irrelevant: `masked` above shows the composition becomes correct
  once no amount reaches the width. Each operator masks correctly on its own
  and the composition of them does not, which is the whole finding.
* Each operator **in isolation** agrees at both levels. So does every small
  composition tried: `max` then `saturating_add` then `wrapping_shr`, the whole
  of `m5`, and `m5` together with `m6`.

So the trigger is neither an operator nor a shift amount but the composition --
in this case four interdependent narrow bindings in one function. Rebuilding
the same shapes from literals does not reproduce it, as with the other finding:
the arguments have to be computed.

## Why no proof prevented this

`proved = False`. `bazel/rules.bzl`: "building an unproved one proves nothing".
`bootstrap/recheck/Result.antt` proves the executable meets any claim that is
proved of it; with no claim there is nothing to transfer.

## Reproducing

`o3` is an attribute of the build rule, not a command-line flag, so the two
builds differ by one line of `BUILD.bazel`:

    rattle_binary(
        name = "repro",
        deps = ["@rattle//library/std"],
        proved = False,
        # o3 = True,        <- the only change between the two builds
    )

Then `bazel run //:repro` twice, once with that line commented and once not:

    default   checksum af43db82e5cb8ad9
    o3        checksum afa3ea4c866ec456

`repro.rt` prints nothing but the final checksum, so neither reading depends on
a `println!` of an intermediate.

**`range-check.rt` is the self-contained version** and needs no checksum
arithmetic to read. It holds the same function twice -- once as found, once
with every shift amount reduced mod 16 -- and decides in the `u32` domain. At
the default level it prints:

    orig OUT OF RANGE
    masked in range
    orig 536879206 masked 16503

The first line is a compiler bug on its own terms: a `(u16 expression) as u32`
cannot exceed 65535.
