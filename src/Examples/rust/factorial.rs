extern crate intrinsics;
use intrinsics::*;

/// `n!`, iteratively. `20!` is the largest factorial that fits in a `u64`.
fn factorial(n: u64) -> u64 {
    let mut r: u64 = 1;
    let mut i: u64 = 1;
    while i <= n {
        r *= i;
        i += 1;
    }
    r
}

fn main() {
    print(factorial(20));
}
