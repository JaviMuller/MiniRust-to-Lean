//! The library paths that VerificationGym's translations call, for the bundles of
//! `src/MiniRustLean/Library/Bundles/Basic.lean` (`minirust_library`): each library function's body is
//! the same in every program (`minimize` patch 19), so the bundles taken from this program hold
//! in every program that contains them. The two node types are the two most common layouts of
//! the translations (a list node and a binary tree node of `i64`s). `main` only has to reach
//! every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;

pub struct Node {
    pub val: i64,
    pub next: Option<Box<Node>>,
}

pub struct Tree {
    pub val: i64,
    pub left: Option<Box<Tree>>,
    pub right: Option<Box<Tree>>,
}

fn list() {
    let mut l: Option<Box<Node>> = Some(Box::new(Node { val: 1, next: None }));
    if l.is_some() && !l.is_none() {
        print(l.as_ref().unwrap().val);
        l.as_mut().unwrap().val = 2;
    }
    let t = l.take();
    print(t.unwrap().val);
}

fn tree() {
    let t: Option<Box<Tree>> = Some(Box::new(Tree { val: 1, left: None, right: None }));
    if let Some(n) = t.as_deref() {
        print(n.val);
    }
}

fn range_and_vec() {
    let mut v: Vec<i64> = Vec::new();
    for i in 0..3usize {
        v.push(i as i64);
    }
    v[0] = v[1] + v.len() as i64;
    let w = vec![0i64; 3];
    let s: &[i64] = &w;
    print(v[0] + s.len() as i64);
}

fn main() {
    list();
    tree();
    range_and_vec();
}
