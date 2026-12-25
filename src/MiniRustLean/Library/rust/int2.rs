//! More integer methods of `std` that VerificationGym's translations call, for the bundles of
//! `src/MiniRustLean/Library/Int/Ops2.lean`, as `int.rs`: `u64`'s `checked_div`, `checked_rem` and
//! `saturating_sub`, `Option::<u64>::unwrap_or` (their usual continuation), and `i64`'s `signum` and
//! `unsigned_abs`. `main` only has to reach every function; what it computes does not matter.
use std::hint::black_box;

fn main() {
    let a: u64 = black_box(7);
    let b: u64 = black_box(3);
    black_box(a.checked_div(b).unwrap_or(0));
    black_box(a.checked_rem(b).unwrap_or(a));
    black_box(a.saturating_sub(b));
    let c: i64 = black_box(-7);
    black_box(c.signum());
    black_box(c.unsigned_abs());
}
