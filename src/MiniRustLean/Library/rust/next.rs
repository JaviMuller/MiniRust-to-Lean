//! Iterators without an exact length (`TrustedLen`) that are collected into a `Vec` (`next` in a loop), for the bundles of
//! `src/MiniRustLean/Library/Bundles/Next.lean`. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn down(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..=b).rev().step_by(k).collect()
}

fn positive(s: &[i64], c: i64) -> Vec<i64> {
    s.iter().copied().filter(|x| *x > c).collect()
}

fn nonzero(s: &[u8]) -> Vec<u8> {
    s.iter().copied().filter(|x| *x != 0).collect()
}

fn chars(s: &str) -> Vec<char> {
    s.chars().collect()
}

fn main() {
    let n = down(1, 9, 3).len() + positive(&[1, -2, 3], 0).len() + nonzero(&[0, 1, 2]).len() + chars("ab").len();
    print(n as i64);
}
