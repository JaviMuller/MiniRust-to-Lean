extern crate intrinsics;
use intrinsics::*;

#[inline(never)]
fn add(x: u8, y: u8) -> u8 {
    x + y
}

fn main() {
    print(add(200, 100));
}
