//! The `Vec` paths of VerificationGym's translations beyond `lib.rs`'s `Vec<i64>` growth, for the
//! bundles of `src/MiniRustLean/Library/Bundles/Vec.lean`, as `lib.rs` for `Box` and `Vec`:
//! `vec![x; n]` for the element types the translations fill with a non-zero element (`usize`,
//! `u16`, `char`, `Option<usize>`), `Vec::<i64>::resize`, `<[T]>::to_vec` (`i64`, `char`) and
//! `Vec::clone` (`i64`, `u8`). Each instantiation has its own body (`minimize` monomorphises).
//! `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

fn from_elem() {
    let a = vec![7usize; 3];
    let b = vec![7u16; 3];
    let c = vec!['x'; 3];
    let d: Vec<Option<usize>> = vec![None; 3];
    print((a[0] + b[0] as usize + c.len() + d.len()) as i64);
}

fn resize() {
    let mut v: Vec<i64> = Vec::new();
    v.resize(3, 7);
    print(v[0]);
}

fn clones() {
    let v: Vec<i64> = vec![1, 2, 3];
    let w = v.clone();
    let s = v[..2].to_vec();
    let c = ['a', 'b'][..].to_vec();
    let u: Vec<u8> = vec![1u8, 2];
    let u2 = u.clone();
    print(w[0] + s[1] + c.len() as i64 + u2[1] as i64);
}

fn main() {
    from_elem();
    resize();
    clones();
}
