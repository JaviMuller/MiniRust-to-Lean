//! `Vec::insert`, `Vec::remove` and `ptr::copy` for element types of alignment 1, for which `minimize`'s copy shims have no alignment
//! checks (`vec7.rs` has the other alignments). The `Option<T>` of `Vec::try_remove` has a tag of its own (`u8`, `(u8, u8, u8)`), the
//! element's tag (`Dir`, a field-less enum) or the value 0 (`NonZeroU8`).

extern crate intrinsics;
use intrinsics::*;
use std::num::NonZeroU8;

#[derive(Clone, Copy)]
enum Dir {
    L,
    R,
}

fn taken<T: Copy>(x: T, y: T) -> usize {
    let mut v = Vec::new();
    v.push(x);
    v.insert(0, y);
    v.remove(0);
    v.len()
}

fn main() {
    let n = taken(5u8, 6)
        + taken((7u8, 8u8, 9u8), (1u8, 2u8, 3u8))
        + taken(Dir::L, Dir::R)
        + taken(NonZeroU8::MIN, NonZeroU8::MAX);
    print(n as i64);
}
