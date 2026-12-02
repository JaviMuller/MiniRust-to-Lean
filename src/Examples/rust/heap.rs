extern crate intrinsics;
use intrinsics::*;

/// Stores `v` in a fresh heap allocation, reads it back and frees the allocation.
fn heap_roundtrip(v: i32) -> i32 {
    unsafe {
        let p = allocate(4, 4) as *mut i32;
        *p = v;
        let r = *p;
        deallocate(p as *mut u8, 4, 4);
        r
    }
}

fn main() {
    print(heap_roundtrip(1001));
}
