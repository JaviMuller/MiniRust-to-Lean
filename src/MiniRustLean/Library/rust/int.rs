//! The integer methods of `std` that VerificationGym's translations call, for the bundles of
//! `src/MiniRustLean/Library/Int/Ops.lean`, as `lib.rs` for `Box` and `Vec`: `i64::rem_euclid`
//! (Python's `%`) and `i64::abs`. `main` only has to reach every function; what it computes does
//! not matter.
use std::hint::black_box;

fn main() {
    let a: i64 = black_box(7);
    let b: i64 = black_box(3);
    black_box(a.rem_euclid(b));
    black_box(a.abs());
}
