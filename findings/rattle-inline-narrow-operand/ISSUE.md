# Miscompilation: inlining a narrow-width operation drops the operand narrowing

`u16` comparison operations return the wrong answer at the default optimisation
level, because the specialiser inlines `core`'s narrow-width functions without
keeping the `movzwl` that narrows their operands. The operation then runs on the
full 32-bit value. See the root cause section below for the detail.

Found by [rattle-smith](https://github.com/junxzm1990/rattle-smith) commit
`7096650`.

Rattle `3237c149` (Initial release, 2026-12-17), x86_64 linux, `proved = False`.

## PoC

`src/main.rt`:

```rust
#![allow(unused_parens)]
use std::sync::atomic::{AtomicU32, Ordering};

// An atomic load cannot be constant-folded, so these are compiled rather than
// computed at build time. With literal arguments the folder gets it right and
// the bug does not appear.
static SEED: AtomicU32 = AtomicU32::new(0);

pub fn m_max(a: u32, b: u32) -> u32 { ((a as u16).max((b as u16))) as u32 }
pub fn m_min(a: u32, b: u32) -> u32 { ((a as u16).min((b as u16))) as u32 }
pub fn m_mid(a: u32, b: u32) -> u32 { ((a as u16).midpoint((b as u16))) as u32 }
pub fn m_absdiff(a: u32, b: u32) -> u32 { ((a as u16).abs_diff((b as u16))) as u32 }

#[unconfined]
fn main() {
    SEED.store(65536u32, Ordering::Relaxed);
    let a: u32 = SEED.load(Ordering::Relaxed);   // 65536; as u16 this is 0
    println!("max(0,1)      {}   expect 1", m_max(a, 1u32));
    println!("min(0,1)      {}   expect 0", m_min(a, 1u32));
    println!("midpoint(0,0) {}   expect 0", m_mid(a, 0u32));
    println!("abs_diff(0,1) {}   expect 1", m_absdiff(a, 1u32));
}
```

`BUILD.bazel`:

```python
load("@rattle//bazel:rules.bzl", "rattle_binary")

rattle_binary(
    name = "repro",
    deps = ["@rattle//library/std"],
    proved = False,
    const_eval = True,
)
```

`MODULE.bazel`: a `bazel_dep` on `rattle` with a `local_path_override` to the
checkout.

## How to reproduce

```sh
bazel build //:repro && ./bazel-bin/repro
```

Output, with nothing set in `BUILD.bazel` beyond the above:

```
max(0,1)      65536   expect 1
min(0,1)      1       expect 0
midpoint(0,0) 32768   expect 0
abs_diff(0,1) 65535   expect 1
```

Every answer is the operation applied to **65536 instead of 0** -- the `as u16`
never took effect.

Adding `fuel = 0` to the rule gives the correct `1 0 0 1`. That is the only
setting that avoids it, and it switches the optimiser off altogether
(`Config::dev_over_optimized_library` returns plain `Config::dev` at fuel 0).
`fuel = 1` already reproduces, and the default is 1024.

## Root cause

With `fuel = 0` the call is left as a call, and the callee narrows its own
operands. `core::cmp::impl-u16::max`:

```
movzwl %di,%eax      ; narrow argument 1 to 16 bits
movzwl %si,%ecx      ; narrow argument 2 to 16 bits
cmp    %cx,%ax       ; 16-bit comparison
cmovb  %rcx,%rax
ret
```

With fuel non-zero, which includes the default, the specialiser inlines the
call. The arithmetic is copied but the two `movzwl` are not, and the comparison
is emitted at the wider width:

```
cmp    %rcx,%rdi     ; 64-bit comparison of un-narrowed values
cmovae %rdi,%rcx
```

So `max` sees 65536 rather than 0, and returns 65536. `midpoint` is the same:
`cmp %si,%di` with two `movzwl` as a function, against `cmp %esi,%edi` with
none once inlined.

Interestingly, this shares a similar root with [Goose issue #313](https://github.com/aardappel/goose/issues/313).
