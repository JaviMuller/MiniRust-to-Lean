extern crate intrinsics;
use intrinsics::*;

/// The largest of three numbers, with `if` statements.
fn max_3(a: i32, b: i32, c: i32) -> i32 {
    if a >= b {
        if a >= c { a } else { c }
    } else if b >= c {
        b
    } else {
        c
    }
}

fn main() {
    print(max_3(1001, 1002, 1003));
}
