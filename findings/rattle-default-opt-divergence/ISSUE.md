# `!` on a narrow integer is emitted as `xor $mask`, which does not clear the high bits

Rattle `3237c149` (Initial release, 2026-12-17), x86_64 linux, `proved = False`.

## What happens

`narrow1` below has the type `(u16 expression) as u32`, so its result cannot
exceed 65535. At the default optimisation level `stage` prints values in the
hundreds of millions.

| build | output |
|---|---|
| default | **366911209 281306789 91559846** |
| `o3 = True` | 40681 59045 38822 |

rustc at `-O0` and `-O2` both give the second row.

```rust
#![allow(unused_parens)]

pub fn narrow1(n2: u32, n3: u32) -> u32 {
    let m4: u16 = (!(n2 as u16)).wrapping_sub(((n3 as u16) & (n2 as u16)));
    let m5: u16 = (n3 as u16).wrapping_mul(49707u16);
    ((((!(n3 as u16)) ^ m4) ^ m5)) as u32
}

pub fn stage(a13: u32) -> u32 {
    let v14: u32 = narrow1(a13, a13);
    let v15: u32 = v14.wrapping_add(v14.reverse_bits().abs_diff(v14));
    let v16: u32 = v14.midpoint((a13 | narrow1(v14, v15)));
    v16
}

#[unconfined]
fn main() {
    println!("{} {} {}", stage(65535u32), stage(19011u32), stage(5628u32));
}
```

## Cause

`narrow1` is inlined into `main`, where the generated code shows the
asymmetry in one basic block:

```
7332:  imul   $0xc22b,%ecx,%esi    ; wrapping_mul
7338:  movzwl %si,%esi              ; truncated             OK
731f:  and    $0x3dd4,%edx          ; truncated by its mask OK
733b:  xor    $0xffff,%ecx          ; !(n3 as u16)          NOT truncated
7341:  xor    %edx,%ecx
7343:  xor    %esi,%ecx             ; the high bits reach the result
```

`xor` with the type's mask complements the low 16 bits and clears nothing above
them, so `ecx` keeps the high half of `v15`, which is a full `u32`.

The arithmetic confirms it. The first wrong value is `0x15de9ee9`: its **low 16
bits are 40681, exactly the correct answer**, with `0x15de` of debris above. The
other two also have wrong low bits because `stage` ends in `midpoint`, emitted
as `a + ((b - a) >> 1)`, whose `shr $1` pulls that debris down.

The baseline generator does this correctly --
`xor rax, -1` followed by `extend` (`codegen/baseline/src/number/scalar.rt`) --
so the `xor $mask` form is valid only on an operand already known to be
canonical.

## Relationship to the other report

Same underlying assumption -- that a narrow value in a register has its high
bits clear -- broken at a different operation, and needing a different fix.
There, a narrowing cast emits no truncation and `max`/`midpoint` then read the
full width. Here, `!` itself produces a non-canonical result.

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

`(!(n as u16))` alone, with `n = 65536`, is correct; the composition matters.
Found by a random program generator.
