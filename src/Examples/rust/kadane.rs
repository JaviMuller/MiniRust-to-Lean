extern crate intrinsics;
use intrinsics::*;
use std::cmp::max;

/// The input: a slice whose elements and length are abstracted in the proof (`kadaneProg xs`).
static INPUT: &[i64] = &[-2, 1, -3, 4, -1, 2, 1, -5, 4];

/// AV-0046 `maximum_subarray_sum`, as its algorithm (Kadane): `cur` is the best sum of a
/// subarray ending at `i`, `best` the best so far.
fn max_subarray_sum(a: &[i64]) -> i64 {
    let n = a.len();
    let mut cur = a[0];
    let mut best = a[0];
    for i in 1..n {
        cur = max(a[i], cur + a[i]);
        best = max(best, cur);
    }
    best
}

fn main() {
    print(max_subarray_sum(INPUT));
}
