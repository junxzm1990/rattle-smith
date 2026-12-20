# Narrowing casts are not truncated, so `max` and `midpoint` read the full width

Rattle `3237c149` (Initial release, 2026-12-17), x86_64 linux, `proved = False`.

## What happens

`orig` below returns **536879206** from a body whose type is
`(u16 expression) as u32`. No `u16` can hold that value.

Build it twice, changing only `o3` in `BUILD.bazel`:

| build | `orig` | `masked` |
|---|---|---|
| default | **536879206** | 16503 |
| `o3 = True` | 16503 | 16503 |

rustc at `-O0` and `-O2` both give 16503. The two functions differ only in
having every shift and rotate amount reduced mod 16, which by the compiler's
own model (`amount_of b = both b.low (number (width ty - 1))`) changes nothing.

```rust
#![allow(unused_parens)]

pub fn orig(n2: u32, n3: u32, n4: u32) -> u32 {
    let m5: u16 = ((n2 as u16) ^ (n4 as u16).abs_diff((n2 as u16)));
    let m6: u16 = m5.midpoint((n3 as u16)).wrapping_shl(11);
    let m7: u16 = m6.max((n3 as u16)).saturating_add((n3 as u16).midpoint(m5)).wrapping_shr(18);
    let m8: u16 = (n3 as u16).midpoint((n4 as u16)).wrapping_mul((n3 as u16).wrapping_shr(27)).midpoint(m5.max(m6).max((n4 as u16).wrapping_shl(9)));
    ((((n2 as u16).reverse_bits().rotate_left(23) ^ m8.rotate_left(32).rotate_left(16)) ^ m7)) as u32
}

pub fn masked(n2: u32, n3: u32, n4: u32) -> u32 {
    let m5: u16 = ((n2 as u16) ^ (n4 as u16).abs_diff((n2 as u16)));
    let m6: u16 = m5.midpoint((n3 as u16)).wrapping_shl(11);
    let m7: u16 = m6.max((n3 as u16)).saturating_add((n3 as u16).midpoint(m5)).wrapping_shr(2);
    let m8: u16 = (n3 as u16).midpoint((n4 as u16)).wrapping_mul((n3 as u16).wrapping_shr(11)).midpoint(m5.max(m6).max((n4 as u16).wrapping_shl(9)));
    ((((n2 as u16).reverse_bits().rotate_left(7) ^ m8) ^ m7)) as u32
}

#[unconfined]
fn main() {
    let a: u32 = orig(7u32, 65536u32, 4294967294u32);
    let b: u32 = masked(7u32, 65536u32, 4294967294u32);
    if a > 65535u32 { println!("orig OUT OF RANGE"); } else { println!("orig in range"); }
    if b > 65535u32 { println!("masked OUT OF RANGE"); } else { println!("masked in range"); }
    println!("orig {} masked {}", a, b);
}
```

Output at the default level:

```
orig OUT OF RANGE
masked in range
orig 536879206 masked 16503
```

The range test is a `u32` comparison driving control flow, so nothing on the
deciding path widens or formats the suspect value.

## Cause

`orig` survives as a symbol, so the generated code can be read directly. The
three `u32` parameters are zero-extended on entry and never truncated, although
every use in the source reads `(n as u16)`:

```
72e1:  mov    %edi,%edi        ; n2, full u32
72e3:  mov    %esi,%esi        ; n3 = 65536, full u32  <- as u16 this is 0
72e5:  mov    %edx,%edx        ; n4, full u32
```

Truncation is applied only after some operations, which is sound only where the
result's low 16 bits depend on nothing but the operands' low 16 bits:

```
732b:  movzwl %r8w,%r8d        ; m6 truncated to 16 bits    OK
732f:  cmp    %rsi,%r8         ; m6.max(n3 as u16)
7332:  mov    %r8,%r9
7335:  cmovb  %rsi,%r9         ; picks 65536, where (n3 as u16) is 0
```

`max(m6, 65536)` is computed where the source says `max(m6, 0)`. This is why
the argument has to be 65536 -- a value whose `u16` truncation differs
maximally from its `u32` value. `midpoint`, emitted as `a + ((b - a) >> 1)`,
compounds it: the `shr $1` moves untruncated high bits down into bit 15, which
is why the result's low bits are wrong and not merely its high ones.

Shift amounts are **not** the problem: the emitted code masks them correctly
(`wrapping_shr(27)` becomes `shr $0xb`). `masked` differs because it has no
`rotate_left`, and a rotate's funnel shift is another downward move.

## Scope

Both widths are affected, `u8` more often than `u16`. Of 52 instances from one
campaign, 35 contain only `u8` casts, 18 only `u16`, and 8 both.

The operations that correlate with a wrong answer are those whose result
depends on bits **above** the type's width. Comparing their frequency in the 52
instances against 291 generated programs that do not fail:

| operation | in failures | in all | excess |
|---|---|---|---|
| `count_zeros` | 51.9% | 22.7% | +29.2 |
| `swap_bytes` | 73.1% | 56.7% | +16.4 |
| `count_ones` | 38.5% | 23.4% | +15.1 |
| `leading_zeros` | 40.4% | 26.8% | +13.6 |
| `saturating_sub` | 80.8% | 67.4% | +13.4 |
| `max` | 78.8% | 65.6% | +13.2 |
| `wrapping_add` | 82.7% | 77.3% | +5.4 |
| `reverse_bits` | 63.5% | 61.2% | +2.3 |

Bit counting, byte swapping, comparison and saturation limits all read the
whole register; `wrapping_add` and `wrapping_sub`, whose low bits depend only
on the operands' low bits, show almost no excess. Only `count_zeros` is
individually significant at this sample size (about 5 sigma; the rest are near
2 sigma with twenty operations tested, so the pattern is the evidence, not any
single row).

These operations do not appear to *create* the fault -- applied directly to a
single narrowing cast they are all correct, including
`(n as u16).count_zeros()` with `n = 65536`. They make an already
non-canonical value visible.

## Note

Smaller forms do not reproduce. `1u16.max(n as u16)`, `1u16.midpoint(n as u16)`
and `(!(n as u16))` with `n = 65536` are each correct on their own, so the
composition matters.

Found by a random program generator; this is reduced from one generated
function and one call.
