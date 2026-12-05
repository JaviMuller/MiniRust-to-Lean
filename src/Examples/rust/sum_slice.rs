extern crate intrinsics;
use intrinsics::*;

/// The input: a slice whose elements and length are abstracted in the proof (`sumSliceProg xs`).
static INPUT: &[i64] = &[1001, 1002, 1003];

/// The wrapping sum of a slice, with an index loop.
fn sum(v: &[i64]) -> i64 {
    let mut s: i64 = 0;
    let mut i = 0;
    while i < v.len() {
        s = s.wrapping_add(v[i]);
        i += 1;
    }
    s
}

fn main() {
    print(sum(INPUT));
}
