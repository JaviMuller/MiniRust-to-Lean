extern crate intrinsics;
use intrinsics::*;

/// `0 + 1 + ... + n`, recursively. No overflow while the result fits in a `u64`.
fn sum_to(n: u64) -> u64 {
    if n == 0 { 0 } else { n + sum_to(n - 1) }
}

fn main() {
    print(sum_to(100));
}
