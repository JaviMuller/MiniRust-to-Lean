//! `slice.iter().position(..)`, for the bundle of `src/MiniRustLean/Library/Slice/Position.lean`: elements of different sizes, alignments
//! and kinds, and closures whose environments differ in size and kind (nothing, a reference, two references, a value), so that the
//! bundle can abstract both (`minirust_generic_library`). `main` only has to reach every function; what it computes does not matter.
use std::hint::black_box;

fn main() {
    let (m, a, b) = (black_box(2i64), black_box(1usize), black_box(2usize));
    let s = black_box(7u16);
    black_box([1i64, 2].iter().position(|x| *x == m));
    black_box([1u16, 2].iter().position(|x| *x == 2));
    black_box([Some(1usize), None].iter().position(|x| *x == Some(a) || *x == Some(b)));
    black_box([1u32, 2].iter().position(move |x| *x == s as u32));
}
