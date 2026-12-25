//! `s.iter().fold(Vec::new(), f)` with the closure that appends an element the accumulator does not hold yet; for the bundle
//! `PushNew` of `src/MiniRustLean/Library/Iter/PushNewDefs.lean`. `main` only has to reach every function.
extern crate intrinsics;
use intrinsics::*;

fn distinct(s: &[i64]) -> Vec<i64> {
    s.iter().fold(Vec::new(), |mut acc, &x| {
        if acc.contains(&x) {
            acc
        } else {
            acc.push(x);
            acc
        }
    })
}

fn main() {
    print(distinct(&[1, 2, 1]).len() as i64);
}
