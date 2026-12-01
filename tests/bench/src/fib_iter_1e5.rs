extern crate intrinsics;
use intrinsics::*;

// 10^5 iterations of wrapping Fibonacci (integer arithmetic dominated).
fn main() {
    let mut a: u64 = 0;
    let mut b: u64 = 1;
    let mut i: u32 = 0;
    while i < 100_000 {
        let t = a.wrapping_add(b);
        a = b;
        b = t;
        i += 1;
    }
    print(a);
}
