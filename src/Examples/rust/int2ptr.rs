extern crate intrinsics;
use intrinsics::*;

/// Round trip through an integer: expose the address of `x`, cast it back to a pointer
/// (`int2ptr`), and read `x` through it.
fn main() {
    let x: i32 = 1001;
    let addr = (&x as *const i32).expose_provenance();
    let p = std::ptr::with_exposed_provenance::<i32>(addr);
    print(unsafe { *p });
}
