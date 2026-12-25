// `Box<T>` and `Option<Box<T>>` at payloads that `lib.rs` lacks, for the generic bundles of
// `MiniRustStd/Bundles/Box.lean`: every function that VerificationGym's translations call on them, for a
// 32-byte node with two children (HS-0015), a 40-byte one with three (AV-0067) and an enum (SB-0006),
// so that the payload's type is a parameter of the bundles as a whole; and the drop glue of structs
// with one, two and three fields that need a drop, of different types, so that each field's drop
// function is a name of its own in the bundle. `main` only has to reach every function.
extern crate intrinsics;
use intrinsics::*;

// HS-0015 to HS-0018, HS-0156, HS-0159, LS-0016: `{ val, height, left, right }`.
pub struct HNode {
    pub val: i64,
    pub height: i64,
    pub left: Option<Box<HNode>>,
    pub right: Option<Box<HNode>>,
}

// AV-0067, AV-0068: three children and a flag.
pub struct TNode {
    pub key: i64,
    pub left: Option<Box<TNode>>,
    pub middle: Option<Box<TNode>>,
    pub right: Option<Box<TNode>>,
    pub end: bool,
}

// SB-0006: a tree whose nodes are the variants of an enum, with `Box` children.
pub enum ENode {
    Empty,
    Node(bool, Box<ENode>, i64, Box<ENode>),
}

// One field with a drop.
pub struct OneA {
    pub a: bool,
    pub b: Vec<i64>,
}
pub struct OneB {
    pub a: Option<Box<HNode>>,
    pub b: i64,
}

// Two, of different types.
pub struct TwoA {
    pub a: Option<Box<HNode>>,
    pub b: Vec<i64>,
}
pub struct TwoB {
    pub n: i64,
    pub a: Vec<i64>,
    pub m: i64,
    pub b: Option<Box<TNode>>,
}

// Three, of different types.
pub struct ThreeA {
    pub a: Option<Box<HNode>>,
    pub b: Option<Box<TNode>>,
    pub c: Vec<i64>,
}
pub struct ThreeB {
    pub n: i64,
    pub a: Vec<i64>,
    pub m: i64,
    pub b: Option<Box<TNode>>,
    pub c: Option<Box<HNode>>,
}

fn ops<T>(x: T, y: T, z: T) {
    let mut a = Some(Box::new(x));
    let b = Box::new(y);
    let mut n = 0;
    if a.is_some() && !a.is_none() {
        let _r: &Box<T> = a.as_ref().unwrap();
        let _s: &T = a.as_deref().unwrap();
        let _t: &mut Box<T> = a.as_mut().unwrap();
        let _u: &mut T = a.as_deref_mut().unwrap();
        n = 1;
    }
    let mut c = a.take().unwrap();
    let d = std::mem::replace(&mut c, b);
    let mut e = Some(d);
    let f = std::mem::take(&mut e);
    let g = std::mem::replace(&mut e, Some(Box::new(z)));
    drop(f);
    drop(g);
    drop(c);
    print(n);
}

fn hnode() -> HNode {
    HNode { val: 1, height: 2, left: None, right: None }
}

fn tnode() -> TNode {
    TNode { key: 1, left: None, middle: None, right: None, end: true }
}

fn main() {
    ops(hnode(), hnode(), hnode());
    ops(tnode(), tnode(), tnode());
    ops(ENode::Empty, ENode::Empty, ENode::Empty);
    let e = ENode::Node(true, Box::new(ENode::Empty), 1, Box::new(ENode::Empty));
    if let ENode::Node(_, _, n, _) = &e {
        print(*n);
    }
    let _o = OneA { a: true, b: Vec::new() };
    let _p = OneB { a: None, b: 1 };
    let _a = TwoA { a: None, b: Vec::new() };
    let _b = TwoB { n: 1, a: Vec::new(), m: 2, b: None };
    let _c = ThreeA { a: None, b: None, c: Vec::new() };
    let _d = ThreeB { n: 1, a: Vec::new(), m: 2, b: None, c: None };
}
