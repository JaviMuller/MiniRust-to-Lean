//! Slices, their iterators and the ranges of `for` loops, for the bundles of
//! `src/MiniRustLean/Library/Bundles/Slice.lean`: the functions VerificationGym's translations call on
//! `&[T]`, `&mut [T]` and `Vec<T>` besides those of `vec3.rs`, each for elements of different kinds,
//! sizes and alignments (`i64`, `u16`, `Option<usize>`), and `for` loops over ranges of several integer
//! types. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn slices<T: Copy>(x: T) -> usize {
    let mut a = [x, x, x, x];
    let s: &mut [T] = &mut a;
    let mut n = s.len();
    if s.is_empty() {
        n += 1;
    }
    for _y in s.iter() {
        n += 1;
    }
    for _y in &*s {
        n += 1;
    }
    s.swap(0, 1);
    s.reverse();
    n += s[1..3].len() + s[..2].len() + s[1..].len();
    s[1..3][0] = x;
    s[..2][0] = x;
    s[1..][0] = x;
    let b = [x, x];
    s[..2].copy_from_slice(&b);
    let mut v: Vec<T> = vec![x; 3];
    n += v[1..3].len() + v[..2].len() + v[1..].len();
    v[1..3][0] = x;
    v[..2][0] = x;
    v[1..][0] = x;
    if s.get(1).is_some() {
        n += 1;
    }
    n
}

macro_rules! ranges {
    ($t:ty) => {{
        let mut n: $t = 0;
        for i in 0..3 as $t {
            n += i;
        }
        for i in 1..=3 as $t {
            n += i;
        }
        for i in (0..3 as $t).rev() {
            n += i;
        }
        n
    }};
}

fn main() {
    let n = slices(1i64) + slices(2u16) + slices(Some(3usize));
    let m = ranges!(usize) as i64 + ranges!(i64) + ranges!(u64) as i64 + ranges!(i32) as i64;
    print(n as i64 + m);
}
