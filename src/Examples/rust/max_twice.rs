extern crate intrinsics;
use intrinsics::*;

/// The larger of two numbers.
#[inline(never)]
fn max(a: i32, b: i32) -> i32 {
    if a >= b { a } else { b }
}

fn main() {
    print(max(max(1001, 1002), 1003));
}
