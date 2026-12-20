// rustc miscompilation, found by rattle-smith (seed 2009908, schema "fold").
// Safe Rust, no unsafe, no UB, no overflow: min/saturating_add/isqrt are total.
//
// `x.saturating_add(k)` is always >= x, so `x.min(x.saturating_add(k)) == x`
// for every k. The loop therefore returns the LAST element of `items`.
// At opt-level >= 2 on x86-64 it returns `items[len - 4]`.
#[inline(never)]
fn f(items: &[u32], init: u32) -> u32 {
    let mut acc: u32 = init;
    for &x in items {
        acc = x.min(x.saturating_add(acc.isqrt()));
    }
    acc
}

fn main() {
    let data: [u32; 40] = core::array::from_fn(|i| (i as u32 + 1).wrapping_mul(2654435761));
    let got = f(&data, 1119099556);
    assert_eq!(got, data[39], "got data[{:?}] instead of data[39]",
               data.iter().position(|&v| v == got));
}
