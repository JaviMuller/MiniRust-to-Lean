extern crate intrinsics;
use intrinsics::*;

fn main() {
    let mut i: u32 = 0;
    while i < 10 {
        i += 1;
    }
    print(i);
}
