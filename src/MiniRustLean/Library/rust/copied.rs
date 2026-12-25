//! `s.iter().copied().filter(f).collect::<Vec<i64>>()`, for closures that capture nothing, one reference and three; for the
//! bundles of `src/MiniRustLean/Library/Bundles/Filter.lean`. `main` only has to reach every function; what it computes does
//! not matter.
extern crate intrinsics;
use intrinsics::*;

fn none(s: &[i64]) -> Vec<i64> {
    s.iter().copied().filter(|&x| x != 0).collect()
}

fn one(s: &[i64], c: i64) -> Vec<i64> {
    s.iter().copied().filter(|x| *x > c).collect()
}

fn three(s: &[i64], a: i64, b: i64, c: i64) -> Vec<i64> {
    s.iter().copied().filter(|&x| x == a || x == b || x == c).collect()
}

fn main() {
    let n = none(&[0, 1, 2]).len() + one(&[1, -2, 3], 0).len() + three(&[1, 2, 3], 1, 2, 4).len();
    print(n as i64);
}
