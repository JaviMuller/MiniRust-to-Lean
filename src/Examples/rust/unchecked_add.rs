#![feature(core_intrinsics)]
#![allow(internal_features)]
extern crate intrinsics;
use intrinsics::*;

#[inline(never)]
fn add(x: u8, y: u8) -> u8 {
    unsafe { core::intrinsics::unchecked_add(x, y) }
}

fn main() {
    print(add(200, 100));
}
