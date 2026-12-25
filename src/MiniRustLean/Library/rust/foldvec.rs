//! `s.iter().fold(Vec::new(), f)`: folds of a slice whose accumulator owns memory, for closures that capture nothing, one
//! reference and three, and elements and accumulators of different kinds; for the bundles of
//! `src/MiniRustLean/Library/Bundles/FoldVec.lean`. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn none(s: &[i64]) -> Vec<i64> {
    s.iter().fold(Vec::new(), |mut acc, &x| {
        if x != 0 {
            acc.push(x);
        }
        acc
    })
}

fn one(s: &[u16], c: usize) -> Vec<usize> {
    s.iter().fold(Vec::new(), |mut acc, &x| {
        acc.push(if x == 3 { c } else { 1 });
        acc
    })
}

fn three(s: &[Option<i64>], a: u16, b: u16, c: u16) -> Vec<u16> {
    s.iter().fold(Vec::new(), |mut acc, &x| {
        acc.push(if x == None { a } else if x == Some(1) { b } else { c });
        acc
    })
}

fn main() {
    let n = none(&[0, 1, 2]).len() + one(&[1, 3], 4).len() + three(&[None, Some(1), Some(2)], 1, 2, 4).len();
    print(n as i64);
}
