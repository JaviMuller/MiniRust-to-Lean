//! `Vec::remove` and `Vec::pop` for the bundles of `src/MiniRustLean/Library/Vec/TryRemove.lean`, `Vec/Remove.lean` and
//! `Vec/Pop.lean`: element types whose `Option` differs in its layout. A tag in front (`i64`, `u16`), a niche in the
//! element's own tag (`Option<usize>`, `Dir`), in a reference (`(&i64, &i64)`) and in the capacity of a `Vec` (`Node`).
//! `u8`, `(u8, u8, u8)` and `Dir` have alignment 1, for which `minimize`'s copy shims have no alignment checks.
extern crate intrinsics;
use intrinsics::*;

#[derive(Clone, Copy)]
enum Dir {
    L,
    R,
}

struct Node {
    v: i64,
    c: Vec<Node>,
}

fn taken<T>(x: T, y: T) -> usize {
    let mut v: Vec<T> = Vec::new();
    v.push(x);
    v.insert(0, y);
    v.remove(0);
    v.pop();
    v.len()
}

fn main() {
    let k = 5i64;
    let d = Dir::L;
    let e = match d {
        Dir::L => Dir::R,
        Dir::R => Dir::L,
    };
    let a = Node { v: 1, c: Vec::new() };
    let b = Node { v: a.v, c: Vec::new() };
    let n = b.c.len()
        + taken(1i64, 2)
        + taken(3u16, 4)
        + taken(5u8, 6)
        + taken((7u8, 8u8, 9u8), (1u8, 2u8, 3u8))
        + taken(Some(3usize), None)
        + taken(d, e)
        + taken((&k, &k), (&k, &k))
        + taken(a, b);
    print(n as i64);
}
