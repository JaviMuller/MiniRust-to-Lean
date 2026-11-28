extern crate intrinsics;
use intrinsics::*;

fn max(a: i32, b: i32) -> i32 {
    if a > b { a } else { b }
}

fn main() {
    print(max(3, 7));
}
