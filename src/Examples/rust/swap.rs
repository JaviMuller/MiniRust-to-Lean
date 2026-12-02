extern crate intrinsics;
use intrinsics::*;

/// Swaps two integers through mutable references.
fn swap(x: &mut i32, y: &mut i32) {
    let t = *x;
    *x = *y;
    *y = t;
}

fn main() {
    let mut a = 1001;
    let mut b = 1002;
    swap(&mut a, &mut b);
    print(a);
    print(b);
}
