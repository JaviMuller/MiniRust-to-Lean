//! `for` loops over `(a..b).rev()` and `(a..b).step_by(k)`, for the bundles of `src/MiniRustLean/Library/Bundles/Loops.lean`.
//! `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn rev_u64(n: u64) {
    for i in (0..n).rev() {
        print(i);
    }
}

fn rev_usize(n: usize) {
    for i in (0..n).rev() {
        print(i);
    }
}

fn rev_i64(n: i64) {
    for i in (0..n).rev() {
        print(i);
    }
}

fn step_usize(n: usize) {
    for i in (0..n).step_by(2) {
        print(i);
    }
}

fn step_u64(n: u64) {
    for i in (0..n).step_by(3) {
        print(i);
    }
}

fn main() {
    rev_u64(3);
    rev_usize(3);
    rev_i64(3);
    step_usize(5);
    step_u64(5);
}
