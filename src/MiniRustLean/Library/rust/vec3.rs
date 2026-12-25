//! `Vec<T>` generic in the element, for the bundles of `src/MiniRustLean/Library/Bundles/Vec.lean`:
//! the methods VerificationGym's translations call, each for elements of different kinds, sizes and
//! alignments (`i64`, `u16`, `Option<usize>`), so that what depends on `T` becomes a parameter of
//! the bundle. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn methods<T: Copy>(x: T) -> usize {
    let mut v: Vec<T> = Vec::new();
    v.push(x);
    v.push(v[0]);
    v[1] = x;
    v.insert(0, x);
    v.resize(5, x);
    v.truncate(4);
    v.remove(0);
    v.pop();
    let w: Vec<T> = Vec::with_capacity(3);
    let mut n = w.len();
    for _y in &v {
        n += 1;
    }
    if v.is_empty() {
        n += 1;
    }
    let s: &[T] = &v;
    n += s.len();
    let s: &mut [T] = &mut v;
    s[0] = x;
    n += v[0..1].len();
    v[0..1][0] = x;
    n
}

fn literals<T: Copy>(x: T) -> usize {
    let a = vec![x];
    let b = vec![x, x];
    let c = vec![x, x, x];
    let d = a[..].to_vec();
    let e = b.clone();
    a.len() + b.len() + c.len() + d.len() + e.len()
}

fn main() {
    let n = methods(1i64) + methods(2u16) + methods(Some(3usize));
    let m = literals(1i64) + literals(2u16) + literals(Some(3usize));
    print((n + m) as i64);
}
