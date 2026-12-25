//! `std::mem::swap` for the bundle of `src/MiniRustLean/Library/Memory/MemSwap.lean`, at types of several sizes,
//! alignments and kinds. `main` only has to reach every function; what it computes does not matter.
use std::hint::black_box;
use std::mem::swap;

pub struct Node {
    pub key: i64,
    pub next: Option<Box<Node>>,
}

#[derive(Clone, Copy)]
pub enum Color {
    Red,
    Black,
}

fn main() {
    let mut a: i64 = black_box(1);
    let mut b: i64 = black_box(2);
    swap(&mut a, &mut b);
    let mut l: Option<Box<Node>> = black_box(None);
    let mut m: Option<Box<Node>> = black_box(None);
    swap(&mut l, &mut m);
    let mut x = Node { key: a, next: l };
    let mut y = Node { key: b, next: m };
    swap(&mut x, &mut y);
    let mut c = black_box(Color::Red);
    let mut d = black_box(Color::Black);
    swap(&mut c, &mut d);
    let mut e: i32 = black_box(1);
    let mut f: i32 = black_box(2);
    swap(&mut e, &mut f);
    black_box((x.key, y.key, c, d, e, f));
}
