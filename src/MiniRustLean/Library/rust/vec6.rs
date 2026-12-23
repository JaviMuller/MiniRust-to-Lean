//! `vec![x; n]` for scalar elements and `Option<usize>`, for the bundles of
//! `src/MiniRustLean/Library/BundlesFromElem.lean`: the functions of the element type that `from_elem` calls,
//! `<T as IsZero>::is_zero` and `<T as Clone>::clone`. `main` only has to reach every function.
extern crate intrinsics;
use intrinsics::*;

fn filled<T: Clone>(x: T) -> usize {
    vec![x; 3].len()
}

fn main() {
    let n = filled(1i64) + filled(2u64) + filled(3usize) + filled(4i32) + filled(5u32) + filled(6u16)
        + filled(true) + filled('a') + filled(Some(7usize)) + filled(Some(8i64));
    print(n as i64);
}
