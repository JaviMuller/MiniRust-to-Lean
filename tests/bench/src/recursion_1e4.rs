extern crate intrinsics;
use intrinsics::*;

// Recursion 10^4 deep (frames, locals, returns).
fn sum(n: u64) -> u64 {
    if n == 0 { 0 } else { n + sum(n - 1) }
}

fn main() {
    print(sum(10_000));
}
