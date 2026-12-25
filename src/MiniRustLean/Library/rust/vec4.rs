//! `Vec`s whose elements need a drop, for `src/MiniRustLean/Library/Bundles/Vec.lean` (as `vec3.rs`):
//! the drops of `Vec<Option<Box<_>>>` and `Vec<Vec<_>>` and of nodes with a `Vec` field, and `collect`
//! from a range. `main` only has to reach every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

struct Node {
    val: i64,
    children: Vec<Option<Box<Node>>>,
}

struct Key {
    key: Vec<u16>,
    next: Option<Box<Key>>,
}

fn drops() -> usize {
    let mut v: Vec<Option<Box<Node>>> = Vec::new();
    v.push(None);
    v.push(Some(Box::new(Node { val: 1, children: Vec::new() })));
    let w: Vec<Vec<usize>> = vec![vec![1usize], Vec::new()];
    let k = Key { key: vec![1u16, 2], next: None };
    let b = v[1].as_ref().unwrap().val;
    v.len() + w.len() + w[0][0] + k.key.len() + b as usize + k.next.is_none() as usize
}

fn collects(n: usize) -> usize {
    let a: Vec<usize> = (0..n).collect();
    let b: Vec<i64> = (0..n).map(|i| i as i64).collect();
    a.len() + b.len()
}

fn main() {
    print((drops() + collects(3)) as i64);
}
