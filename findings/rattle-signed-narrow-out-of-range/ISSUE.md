# A narrow *signed* value keeps its intermediate width: `(i8 expr) as u32` returns 34117

Rattle `3237c149` (Initial release, 2026-12-17), x86_64 linux, `proved = False`.

## What happens

`narrow6` below ends in `(i8 expression) as u32`. Only a sign-extension of an
`i8` can come out of that: `0..=127`, or `4294967168..=4294967295`. It returns
**34117**.

```
in range 69            <- expected (rustc -O0, rustc -O2, and an independent model)
OUT OF RANGE 34117     <- Rattle, default level
```

34117 is `0x8545`. **Its low byte is 0x45 = 69, exactly the right answer**, with
`0x85` of debris above it -- the value still has the width of the `as i16`
intermediate in the expression, so the narrowing back to `i8` never happened and
the final cast extended sixteen bits instead of eight.

`repro.rt` is the reduced program; `narrow6` is the function at fault:

```rust
pub fn narrow6(n7: u32, n8: u32) -> u32 {
    let m9: i8 = ((n7 as i8) ^ 23i8);
    let m10: i8 = ((((n7 as i8) ^ m9) as u8) as i8);
    let m11: i8 = (((m10 & (n8 as i8)) as i16) as i8);
    (((((((n7 as i8).wrapping_shl(26) as i16) as i8) ^ m9) ^ m10) ^ m11)) as u32
}
```

The range test in `main` is a `u32` comparison driving control flow, so nothing
on the deciding path widens or formats the suspect value.

## Scope

This is the signed counterpart of the two reports on `u8`/`u16`, and it is far
easier to hit: **34 of the first 145 generated programs (about 23%)**, against
1.8% for the unsigned schema and **zero across ~15,000 programs that contain no
narrow width at all**.

Both of Rattle's optimisation levels are wrong, and on some programs they are
wrong differently -- seed 29000002 gives `02a6fa13dc700b18` at the default level
and `4daefb1f22eea318` at `o3`, where both should be `4df8fb1f236c6118`.

## Why this is the compiler and not the report

Every generated program is also built by rustc at `-O0` and at `-O2`, and both
agree with the independent model on all of these:

       twin:debug      -> OK
       twin:release    -> OK
       rattle:build    -> OK
       rattle:run      -> RUN_MISMATCH
       rattle:build-o3 -> OK
       rattle:run-o3   -> RUN_MISMATCH

The model of signed narrow arithmetic behind that was itself checked against
rustc before being trusted: 1,296 operator cases, 736 shift, rotate and width
cases, and 250 whole programs, all agreeing.

## Where to look

`codegen/baseline/src/number/scalar.rt`:

```rust
pub fn extend(&mut self, scalar: Scalar) {
    if scalar.is_signed() { self.extend_if_signed(scalar); }
    else { self.zero_extend(scalar.width()); }
}
```

Two arms, and both are now known to produce out-of-range values -- the signed
one much more readily. `extend_if_signed` emits `SignExtend` only for
`Scalar::Int(IntTy::I8 | I16 | I32)`, so anything that reaches it with a
different scalar, or that never reaches it at all, keeps whatever width it had.

## Note

As with the unsigned reports, no small form reproduces: the composition is what
matters. Found by a random program generator.
