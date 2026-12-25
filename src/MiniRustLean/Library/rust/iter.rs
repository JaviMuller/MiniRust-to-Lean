//! Iterator adaptors that collect into a `Vec`, for the bundles of `src/MiniRustLean/Library/Bundles/Iter.lean`:
//! `map(closure).collect::<Vec<U>>()` over ranges and slices, for closures that capture nothing, one reference
//! and three, and elements of different kinds, sizes and alignments. `main` only has to reach every function;
//! what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn range_three(v: &Vec<i64>, head: usize, cap: usize) -> Vec<i64> {
    (0..cap).map(|k| v[(head + k) % cap].clone()).collect()
}

fn range_none(n: usize) -> Vec<u16> {
    (0..n).map(|k| k as u16).collect()
}

fn range_one(n: usize) -> Vec<Option<i64>> {
    (0..n).map(|k| if k == n { None } else { Some(k as i64) }).collect()
}

fn slice_none(s: &[i64]) -> Vec<Option<i64>> {
    s.iter().map(|&d| if d == 7 { None } else { Some(d) }).collect()
}


fn slice_one_plain(s: &[u16], c: i64) -> Vec<i64> {
    s.iter().map(|&d| if d == 0 { c } else { 1 }).collect()
}

fn slice_three(s: &[Option<usize>], a: usize, b: usize, c: usize) -> Vec<u16> {
    s.iter().map(|&d| if d == Some(a) { b as u16 } else { c as u16 }).collect()
}

fn main() {
    let v = vec![1i64, 2, 3];
    let mut n = range_three(&v, 1, 3).len();
    n += range_none(3).len();
    n += range_one(3).len();
    n += slice_none(&v).len();
    n += slice_one_plain(&[1, 2], 5).len();
    n += slice_three(&[None, Some(3)], 3, 4, 5).len();
    print(n as i64);
}
