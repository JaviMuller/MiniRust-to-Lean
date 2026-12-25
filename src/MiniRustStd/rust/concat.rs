//! `[V]::concat::<T>()`, for the bundle of `src/MiniRustStd/Bundles/Concat.lean`: element types `T` of different sizes, alignments and
//! kinds, and inner sequences `V` of both kinds (`&[T]`, `Vec<T>`), so that the bundle can abstract both (`minirust_generic_library`).
//! `main` only has to reach every function; what it computes does not matter.
use std::hint::black_box;

fn main() {
    black_box([&[1i64, 2][..], &[3][..]].concat());
    black_box([&['a', 'b'][..], &['c'][..]].concat());
    black_box([&[1u16, 2][..], &[3][..]].concat());
    black_box([&[Some(1usize), None][..], &[None][..]].concat());
    black_box([vec![1i64, 2], vec![3]].concat());
    black_box([vec![Some(1usize), None], vec![None]].concat());
    black_box([vec![1u16, 2], vec![3]].concat());
}
