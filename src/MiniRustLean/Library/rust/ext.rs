//! `v.extend(w)` for a `Vec` and `v.extend_from_slice(s)`, for elements that own nothing, of different kinds, sizes and
//! alignments; for the bundles of `src/MiniRustLean/Library/Bundles/Extend.lean`. `main` only has to reach every function; what
//! it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn ext_i64(mut v: Vec<i64>, w: Vec<i64>) -> Vec<i64> {
    v.extend(w);
    v
}

fn ext_u16(mut v: Vec<u16>, w: Vec<u16>) -> Vec<u16> {
    v.extend(w);
    v
}

fn ext_opt(mut v: Vec<Option<usize>>, w: Vec<Option<usize>>) -> Vec<Option<usize>> {
    v.extend(w);
    v
}

fn from_i64(v: &mut Vec<i64>, w: &[i64]) {
    v.extend_from_slice(w);
}

fn from_u16(v: &mut Vec<u16>, w: &[u16]) {
    v.extend_from_slice(w);
}

fn from_opt(v: &mut Vec<Option<usize>>, w: &[Option<usize>]) {
    v.extend_from_slice(w);
}

fn main() {
    let mut a = ext_i64(vec![1, 2], vec![3]);
    let mut b = ext_u16(vec![1, 2], vec![3]);
    let mut c = ext_opt(vec![None, Some(2)], vec![Some(3)]);
    from_i64(&mut a, &[4]);
    from_u16(&mut b, &[4]);
    from_opt(&mut c, &[None]);
    print((a.len() + b.len() + c.len()) as i64);
}
