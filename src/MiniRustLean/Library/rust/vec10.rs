//! `<[T]>::to_vec` and `Vec::<T>::clone` for `T: Copy` of alignment 1, for which `minimize`'s copy shim has no alignment checks
//! (`vec3.rs` has the other alignments).

extern crate intrinsics;
use intrinsics::*;

#[derive(Clone, Copy)]
enum Dir {
    L,
    R,
}

fn copies<T: Copy>(x: T, y: T) -> usize {
    let mut v = Vec::new();
    v.push(x);
    v.push(y);
    let a = v[..].to_vec();
    let b = v.clone();
    a.len() + b.len()
}

fn main() {
    let n = copies(5u8, 6) + copies((7u8, 8u8, 9u8), (1u8, 2u8, 3u8)) + copies(Dir::L, Dir::R) + copies(true, false);
    print(n as i64);
}
