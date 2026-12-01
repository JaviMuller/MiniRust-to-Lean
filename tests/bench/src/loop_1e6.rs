extern crate intrinsics;
use intrinsics::*;

// A counting loop of 10^6 iterations with overflow-checked arithmetic.
fn main() {
    let mut i: u64 = 0;
    let mut s: u64 = 0;
    while i < 1_000_000 {
        s = s.wrapping_add(i * 3);
        i += 1;
    }
    print(s);
}
