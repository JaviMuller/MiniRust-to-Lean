// `mem::drop::<T>` of a value by its type `T`, for the generic bundle of `MiniRustStd/Drop/MemDrop.lean`: two payloads of
// different shapes (a struct as in SV-0037, and an `Option<Box<_>>`), so that the whole type is a parameter.
// `main` only has to reach every function.
extern crate intrinsics;
use intrinsics::*;

pub struct Node {
    pub next: Option<Box<Node>>,
    pub value: i64,
}
pub struct Pair {
    pub first: Option<Box<Node>>,
    pub last: Option<Box<Node>>,
}

fn main() {
    let p = Pair { first: None, last: Some(Box::new(Node { next: None, value: 1 })) };
    print(p.first.is_none());
    drop(p);
    let q = Some(Box::new(Node { next: None, value: 2 }));
    drop(q);
}
