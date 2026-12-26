//! Generic functions at both 64-bit integer types: `collect` of an iterator without an exact length and `max` over mapped elements, so that the
//! bundles take the sign as a parameter. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn down(a: i64, b: i64, k: usize) -> Vec<i64> {
    (a..=b).rev().step_by(k).collect()
}

fn above_i64(s: &[i64], c: i64) -> Vec<i64> {
    s.iter().copied().filter(|x| *x > c).collect()
}

fn above_u64(s: &[u64], c: u64) -> Vec<u64> {
    s.iter().copied().filter(|x| *x > c).collect()
}

fn map_max_i64(s: &[i64]) -> i64 {
    s.iter().map(|&i| i / 2).max().unwrap()
}

fn map_max_u64(s: &[u64]) -> u64 {
    s.iter().map(|&i| i / 2).max().unwrap()
}

fn map_max_capture(s: &[i64], c: i64) -> i64 {
    s.iter().map(|&i| if i == 3 { c } else { 1 }).max().unwrap()
}

fn main() {
    let n = down(1, 9, 3).len() + above_i64(&[1, -2, 3], 0).len() + above_u64(&[1, 2, 3], 1).len();
    print(n as i64 + map_max_i64(&[1, 2]) + map_max_u64(&[1, 2]) as i64 + map_max_capture(&[1, 2], 4));
}
