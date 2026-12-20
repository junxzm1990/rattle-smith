# Findings

Everything here was found by rattle-smith and then reduced and checked by hand.
Each folder holds a `FINDING.md` and a standalone `.rt` that reproduces it.

| folder | what | status |
|---|---|---|
| `rattle-narrow-u16-out-of-range/` | a `(u16 expression) as u32` returns 536879206 | confirmed Rattle bug |
| `rattle-default-opt-divergence/` | the same symptom, 366911209, with no shift involved | confirmed Rattle bug |
| `rattle-signed-narrow-out-of-range/` | a `(i8 expression) as u32` returns 34117 | confirmed Rattle bug |
| `rustc-vectorizer-lane/` | LLVM loop-vectorizer wrong lane | **already reported upstream**; kept as a regression fixture |

## The two Rattle findings

Both are miscompilations of narrow-width (`u16`) arithmetic under
`proved = False`. In both, a function whose body is a `(u16 expression) as u32`
returns a value far above 65535, which that type cannot hold.

What makes them compiler bugs rather than disagreements about semantics:

* **One source, two answers.** The same byte-identical `src/main.rt`, built
  twice with nothing changed but `o3`, gives two deterministic results. Source
  identity was checked mechanically across all 105 base/o3 pairs in campaign
  17; none differ. One compiler contradicting itself needs no external oracle.
* **The impossible value is observed without any widening.** `range-check.rt`
  decides with a `u32` comparison driving control flow, so no cast or
  `println!` of the suspect value is on the path that reports it.
* **The behaviour is specified.** The natural defence -- that shifting a `u16`
  by 18 or rotating it by 32 might be unspecified -- is closed off by Rattle's
  own formal model, which masks shift amounts to `width - 1` and rotate counts
  modulo the width. See the first finding for the citations.
* **Three independent implementations agree** against the wrong build: rustc at
  `-O0`, rustc at `-O2`, and a model of the same arithmetic written separately.

### One root cause, two triggers

Read from the generated code, not inferred. A narrowing cast `x as u16` emits
**no truncation**: the value is used at its full width, and the compiler
re-canonicalises only after selected operations (`movzwl` after `imul`, after
`shl`). That is sound only where the result's low 16 bits depend on nothing but
the operands' low 16 bits.

Each finding is that assumption failing at a different operation:

| finding | operation | emitted | why it is wrong |
|---|---|---|---|
| 1 | `m6.max(n3 as u16)` | `cmp %rsi,%r8` / `cmovb` | compares the full 65536 where `(n3 as u16)` is 0, so it picks the wrong operand |
| 1 | `midpoint` | `a + ((b - a) >> 1)` | the `shr $1` pulls untruncated high bits down into bit 15 |
| 2 | `!(n3 as u16)` | `xor $0xffff,%ecx` | complements the low 16 bits and clears nothing above them |

The baseline generator handles the last of these correctly (`xor rax, -1` then
`extend`), so the `xor $mask` form belongs to the optimizing generator and
assumes a canonical operand.

### The signed arm, found later and much easier to hit

`extend` has two arms -- `zero_extend` for an unsigned width, `extend_if_signed`
for a signed one -- and the first two reports are both the unsigned arm. The
third is the signed one, and it is far more readily hit: **34 of the first 145
generated programs, about 23%**, against 1.8% for the unsigned schema.

It has the same signature. 34117 is `0x8545`, whose low byte is 69 -- exactly
the right answer -- with debris above, so again the correct value sits in the
low bits of something that kept too much width.

For scale in the other direction: **~15,000 generated programs containing no
narrow width at all produced no miscompilation**. On x86-64 a write to a 32-bit
register zero-extends for free and a `u64` fills the register, so `u32` and
`u64` are canonical by construction; `u8`, `u16`, `i8` and `i16` are the only
widths needing an explicit instruction to stay so, and they are where every
finding is.

### Severity, stated honestly

Both require `proved = False`. Rattle's `bazel/rules.bzl` says building an
unproved target "proves nothing", and `bootstrap/recheck/Result.antt` transfers
a claim only where one was proved. So **no guarantee Rattle makes is broken by
either of these.** That is also exactly why the unproved path is the only place
a miscompilation can hide, and why this project tests it -- but a maintainer may
reasonably rank it below anything touching the proof-carrying path.

Whether these are already known internally is unverified. Publicly reported
Rattle bugs are all parser false-rejections, so this class is not among them;
that is weak evidence and should not be read as more. The `rustc` finding in
this folder was a duplicate of an existing upstream report, which is the reason
for stating this rather than assuming novelty.
