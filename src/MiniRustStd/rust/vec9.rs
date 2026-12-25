//! `Vec::insert` and `Vec::remove` for element types that own memory: their functions have one more cleanup block, the drop of the
//! element on unwinding (`vec7.rs`, `vec8.rs` have the types without it). `Option<T>` has its niche in the capacity of a `Vec`
//! (`Node`, `Vec<i64>`, `(Vec<i64>, u64, u64)`) or in a pointer (`Box<i64>`); a `RefCell` hides the niche, so there is a tag in front.

extern crate intrinsics;
use intrinsics::*;
use std::cell::RefCell;

struct Node {
    v: i64,
    c: Vec<Node>,
}

fn taken<T>(x: T, y: T) -> usize {
    let mut v = Vec::new();
    v.push(x);
    v.insert(0, y);
    v.remove(0);
    v.len()
}

fn main() {
    let a = Node { v: 1, c: Vec::new() };
    let b = Node { v: 2, c: Vec::new() };
    let s = a.v + b.v;
    let n = taken(a, b)
        + taken(Box::new(s), Box::new(2i64))
        + taken(Vec::<i64>::new(), Vec::new())
        + taken((Vec::<i64>::new(), 1u64, 2u64), (Vec::new(), 3, 4))
        + taken(RefCell::new(Vec::<i64>::new()), RefCell::new(Vec::new()));
    print(n as i64);
}
