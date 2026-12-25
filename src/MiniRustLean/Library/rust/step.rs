//! Ranges with a step that are collected into a `Vec`, for the bundles of `src/MiniRustLean/Library/Bundles/Step.lean`: `(a..b).step_by(k).collect()` and
//! `(a..=b).rev().step_by(k).collect()` over `i64`. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn up(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..b).step_by(k).collect()
}

fn down(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..=b).rev().step_by(k).collect()
}

fn main() {
    let n = up(1, 9, 3).len() + down(1, 9, 3).len();
    print(n as i64);
}
