extern crate intrinsics;
use intrinsics::*;

// A 1024-element array updated 10^4 times with bounds-checked indexing.
fn main() {
    let mut a = [0u64; 1024];
    let mut i: usize = 0;
    while i < 10_000 {
        a[i % 1024] += i as u64;
        i += 1;
    }
    let mut s: u64 = 0;
    let mut j: usize = 0;
    while j < 1024 {
        s += a[j];
        j += 1;
    }
    print(s);
}
