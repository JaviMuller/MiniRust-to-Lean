//! More functions on slices that VerificationGym's translations call, for the bundles of
//! `src/MiniRustLean/Library/` that name `rust/slice2.json` (`Slice/SplitFirst.lean`, `Slice/CompareBytes.lean`, `Slice/Eq.lean`): `split_first` and
//! the `unwrap` of its result, `iter().position(..)`, `==` of slices, `concat` of slices of slices and of `Vec`s. Each is called for elements of different
//! sizes, alignments and kinds, so that a bundle can abstract the type (`minirust_generic_library`). `main` only has to
//! reach every function; what it computes does not matter.
use std::hint::black_box;

fn slices<T: Copy>(a: &[T], f: impl Fn(&T) -> bool) {
    let (x, t) = a.split_first().unwrap();
    black_box(x);
    black_box(t);
    black_box(a.iter().position(|x| f(x)));
}

fn eqs<T: Copy + PartialEq>(a: &[T], b: &[T]) {
    black_box(a == b);
}

fn concats<T: Copy>(a: &[T]) {
    black_box([a, a].concat());
    black_box([a.to_vec(), a.to_vec()].concat());
}

fn main() {
    slices(&[1i64, 2], |x| *x == 2);
    slices(&[1u16, 2], |x| *x == 2);
    slices(&[Some(1usize), None], |x| x.is_none());
    eqs(&[1i64, 2], &[1, 3]);
    eqs(&['a', 'b'], &['a', 'c']);
    eqs(&[1u16, 2], &[1, 3]);
    concats(&[1i64, 2]);
    concats(&['a', 'b']);
    concats(&[1u16, 2]);
}
