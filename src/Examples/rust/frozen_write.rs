//@ compile-flags: --minirust-tree-borrows

// Tree Borrows: writing through a raw pointer derived from a shared reference is UB
// (the shared reference's node is `Frozen`, and a write through it is a local write).
#![allow(invalid_reference_casting)]

fn main() {
    let x = 0u8;
    let p = &x as *const u8 as *mut u8;
    unsafe { *p = 1 };
}
