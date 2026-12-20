# rustc: loop vectorizer extracts the wrong lane (returns items[len-4])

> **Already known.** This was reported upstream before rattle-smith rediscovered
> it; it is not a new bug. Keep this directory as a *regression fixture* and as
> evidence that the differential twin works -- it found a genuine miscompilation
> independently, from a random program, with no knowledge of the bug. Do not
> count it as a finding.
>
> It also has a standing consequence: for as long as the installed rustc carries
> this bug, any generated program of the same shape will make the twin disagree
> with itself across optimisation levels on x86-64. The harness classifies that
> as `TWIN_OPT_BUG` rather than `GEN_BUG`, so it stops being filed against this
> project. See `harness.TWIN_OPT_BUG`.

**Component:** rustc / LLVM loop vectorizer. **NOT a Rattle bug.**
**Version:** rustc 1.100.1 (20ddd0171 2026-11-25)
**Target:** x86-64 Linux. Does NOT reproduce on aarch64-apple-darwin.
**Trigger:** opt-level >= 2. Correct at opt-level 0 and 1.
**Safety:** safe Rust, no `unsafe`, no UB, no overflow. min/saturating_add/isqrt are total.

## Symptom
A loop whose body is provably `acc = x` returns `items[len-4]` instead of `items[len-1]`.

## Compiled output

    f:  mov 0x90(%rdi),%eax   ; items[36]
        ret

0x90 = 144 = items[36]. Correct would be 0x9c = 156 = items[39].
LLVM proved the loop reduces to "last value loaded" and folded it to a single load,
but took lane 0 of the final 4-wide SSE2 group [36,37,38,39] rather than lane 3.

## Length sweep (array of n elements; returned index / expected index)

    n=8  ->  7/7  ok        n=12 ->  8/11 WRONG     n=16 -> 12/15 WRONG
    n=32 -> 28/31 WRONG     n=40 -> 36/39 WRONG     n=41 -> 40/40 ok
    n=44 -> 43/43 ok        n=48 -> 44/47 WRONG

Pattern: returns items[n-4] for most n divisible by 4 and >= 12.

## Flag bisection (all at opt-level=3, identical source)

    (default flags)                        WRONG
    -C no-vectorize-loops                  correct   <-- culprit isolated
    -C no-vectorize-slp                    WRONG
    -C target-cpu=x86-64                   WRONG
    -C target-cpu=native (avx512)          correct

Both `isqrt` and `saturating_add` are load-bearing: replacing `acc.isqrt()` with a
constant, or `saturating_add` with `wrapping_add`, makes it correct.

## Note for rattle-smith

The Rust twin is the differential oracle for Rattle. Since the twin can disagree with
itself across optimisation levels on this platform, every finding resting on the twin
must also check -O0/-O3 agreement. The harness already does this -- that disagreement
is exactly how this was caught (filed as GEN_BUG because twin:release disagreed with
the oracle while twin:debug agreed).
