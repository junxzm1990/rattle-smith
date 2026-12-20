# Rattle: the two optimisation levels disagree on narrow-width arithmetic

**Either level can be the wrong one.** The title of this file said "the default
level is wrong" after one seed; a second seed shows the opposite, so that was
an over-generalisation from a single example.

**Found by** rattle-smith, campaign 16, seed 19000081 (`--no-contracts --unproved`).
**Status:** confirmed, deterministic, reduced. **Not** reproduced through the twin
or any rustc behaviour -- this is Rattle's own code generation.

## The same symptom as `../rattle-narrow-u16-out-of-range/`, by a different route

Both are a `(u16 expression) as u32` returning a value no `u16` can hold, at
the default level, with `o3` and every independent implementation agreeing on
the correct one. 366911209 here, 536879206 there.

**The root cause is now established and it is shared.** Narrowing casts emit no
truncation; a narrow value is re-canonicalised only after selected operations,
which is sound only where the low 16 bits of the result depend on nothing but
the low 16 bits of the operands. Each finding is that assumption failing at a
different operation. See the companion file for the disassembly.

Here the operation is `!`. For `stage(65535)` the generated code reads:

    7332:  imul   $0xc22b,%ecx,%esi    ; wrapping_mul
    7338:  movzwl %si,%esi              ; truncated            OK
    731f:  and    $0x3dd4,%edx          ; truncated by its mask OK
    733b:  xor    $0xffff,%ecx          ; !(n3 as u16)          NOT truncated
    7341:  xor    %edx,%ecx
    7343:  xor    %esi,%ecx             ; the high bits survive into the result

`xor` with the width mask complements the low 16 bits and clears nothing above
them, so `ecx` keeps the high half of `v15`. The arithmetic confirms it: the
first wrong value is `0x15de9ee9`, whose **low 16 bits are 40681 -- exactly the
correct answer** -- with `0x15de` of debris above. The other two have corrupted
low bits as well, because `stage` ends in `midpoint`, whose `shr $1` pulls that
debris down.

The baseline generator emits `xor rax, -1` followed by `extend`, which is
correct. The `xor $mask` form is the optimizing generator's, and it is valid
only on an operand that is already canonical.

## What happens

One source file, built twice, differing only in `o3`:

    o3 = True     40681 59045 38822
    default       366911209 281306789 91559846

Three independent implementations agree with the `o3` answer and disagree with
the default one:

| | result |
|---|---|
| rustc `-O0` | 40681 59045 38822 |
| rustc `-O2` | 40681 59045 38822 |
| an independent Python model | 40681 59045 38822 |
| Rattle `o3 = True` | 40681 59045 38822 |
| **Rattle, default** | **366911209 281306789 91559846** |

Deterministic: 3 runs of each binary, identical each time. The program has no
shared statics, no threads and no I/O beyond the final `println!`, so there is
nothing for a nondeterminism to come from.

## How it was reduced

From the original seed (two functions, six calls) by bisection:

* `narrow1` alone agrees at both levels, and with rustc -- it is not the bug;
* `pure10` diverges, and within it the divergence appears at the **third**
  binding; the first two agree;
* the duplicate `narrow1` call in the first binding is **not** needed;
* `narrow1`'s body **is** needed: replacing it with a single
  `wrapping_add` makes both levels agree, as does dropping either `m4` or the
  `^ m5` chain;
* building the same shape up from literals does **not** reproduce it. The
  arguments have to be computed.

Each individual operator -- `saturating_sub`, `rotate_right`, `trailing_zeros`,
`reverse_bits`, `abs_diff`, `midpoint`, `wrapping_shl` -- agrees at both levels
when called on its own, so this is not one operator being compiled wrongly.

## What is not established

**The mechanism.** On the original seed the default build's answer matched
exactly what `midpoint(v14, a13 | v15)` would give -- as though the call
`narrow1(v14, v15)` had yielded its second argument instead of its result. That
is an exact match on one input and *not* on the other two in the reduced case,
so it is at best part of the story and is recorded here only as an observation.

## Four findings, one common factor

Campaign 16 produced four `RUN_MISMATCH` findings in its first ~1,500 seeds,
and **every one of them contains a `narrow` function** -- a `u32` argument cast
to `u8` or `u16`, computed on, and cast back. Nothing else is common to all
four: the other schemas involved are `pure`, `bits`, `fold` and `signed` in
various combinations. In all four, both rustc builds agree with the oracle, so
the programs are well formed and the model of them is right.

**The direction is not fixed.** Two cases, both deterministic:

| seed | default | o3 |
|---|---|---|
| 19000081 | **wrong** | correct |
| 19001151 | correct | **wrong** |

    seed 19001151   oracle / rustc debug / rustc release   a61d67cf6666d908
                    Rattle, default                        a61d67cf6666d908  correct
                    Rattle, o3 = True                      734600a78b8fe33a  wrong

So this is not "one optimisation level is broken". It is that the two levels
compute different answers for programs using narrow widths, and which of them
is wrong depends on the program. A compiler giving two answers for one program
has a bug whichever answer is the intended one.

## Why no proof prevented this

The crate is built `proved = False`. `bazel/rules.bzl` says "building an
unproved one proves nothing", and `bootstrap/recheck/Result.antt` proves that
the executable meets *any claim that is proved of it* -- with no claim, there is
nothing to transfer. This is the configuration rattle-smith was pointed at for
exactly that reason: it is the part of the compiler no theorem covers.

## Reproducing

`repro.rt` in this directory, built twice with and without `o3 = True`, both
with `proved = False`.
