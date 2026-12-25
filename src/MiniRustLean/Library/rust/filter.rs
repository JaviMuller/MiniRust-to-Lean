//! `s.iter().copied().filter(f)` and `s.contains(&x)` for `i64`, for the bundles of `src/MiniRustLean/Library/Bundles/Contains.lean`.
//! `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn above(s: &[i64], c: i64) -> Vec<i64> {
    s.iter().copied().filter(|x| *x > c).collect()
}

fn nonzero(s: &[i64]) -> Vec<i64> {
    s.iter().copied().filter(|&x| x != 0).collect()
}

fn contains(s: &[i64], x: i64) -> bool {
    s.contains(&x)
}

fn contains_usize(s: &[usize], x: usize) -> bool {
    s.contains(&x)
}

fn main() {
    let n = above(&[1, -2, 3], 0).len() + nonzero(&[0, 1, 2]).len();
    print(n as i64 + contains(&[1, 2], 2) as i64 + contains_usize(&[1, 2], 2) as i64);
}
