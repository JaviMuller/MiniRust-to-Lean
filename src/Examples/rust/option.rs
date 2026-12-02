extern crate intrinsics;
use intrinsics::*;

/// The value in `o`, or `d` if there is none: a `match` on an enum.
fn unwrap_or(o: Option<i32>, d: i32) -> i32 {
    match o {
        Some(x) => x,
        None => d,
    }
}

fn main() {
    print(unwrap_or(Some(1001), 1002));
    print(unwrap_or(None, 1003));
}
