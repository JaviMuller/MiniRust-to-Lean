extern crate intrinsics;
use intrinsics::*;

// 10^4 short-lived heap allocations (MiniRust's allocate/deallocate intrinsics; minimize does not
// translate Box, whose deallocation is a foreign call), each written and read once.
fn main() {
    let mut i: u64 = 0;
    let mut s: u64 = 0;
    while i < 10_000 {
        unsafe {
            let p = allocate(8, 8) as *mut u64;
            *p = i;
            s += *p;
            deallocate(p as *mut u8, 8, 8);
        }
        i += 1;
    }
    print(s);
}
