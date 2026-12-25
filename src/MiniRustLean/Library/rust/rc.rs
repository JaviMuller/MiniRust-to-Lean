//! The `Rc<RefCell<_>>` library paths that VerificationGym's translations of shared chains call,
//! for the bundles of `src/MiniRustLean/Library/Bundles/Rc.lean`, as `lib.rs` for `Box` and `Vec`.
//! A body depends on its node type's layout, so there is one node type per layout the
//! translations use: `Node` (an `i64` and `next`), `DNode` (an `i64`, `next` and a `Weak` back
//! link `prev`), `INode` (an `i32` and `next`; rustc puts `next` first). `main` only has to reach
//! every function; what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;
use std::cell::RefCell;
use std::rc::{Rc, Weak};

pub struct Node {
    pub val: i64,
    pub next: Option<Rc<RefCell<Node>>>,
}

pub struct DNode {
    pub val: i64,
    pub next: Option<Rc<RefCell<DNode>>>,
    pub prev: Option<Weak<RefCell<DNode>>>,
}

pub struct INode {
    pub val: i32,
    pub next: Option<Rc<RefCell<INode>>>,
}

fn node(x: &Option<Rc<RefCell<Node>>>) {
    let h = x.as_ref().unwrap();
    let n = Rc::new(RefCell::new(Node { val: h.borrow().val, next: h.borrow().next.clone() }));
    h.borrow_mut().next = Some(n.clone());
    let c = x.clone();
    if Rc::ptr_eq(&n, h) || c.is_none() || !c.is_some() {
        print(0);
    }
    let mut t = c;
    let u = t.take().unwrap();
    print(u.borrow().val);
}

fn dnode(x: &mut Option<Rc<RefCell<DNode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(DNode { val: 1, next: Some(h.clone()), prev: None }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().val);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn inode(x: &Option<Rc<RefCell<INode>>>) {
    let h = x.as_ref().unwrap();
    let n = Rc::new(RefCell::new(INode { val: 1, next: h.borrow().next.clone() }));
    h.borrow_mut().next = Some(n.clone());
    if Rc::ptr_eq(&n, h) {
        print(n.borrow().val as i64);
    }
    let mut t = x.clone();
    let u = t.take().unwrap();
    print(u.borrow().val as i64);
}

fn main() {
    let a = Some(Rc::new(RefCell::new(Node { val: 1, next: None })));
    node(&a);
    let mut b = Some(Rc::new(RefCell::new(DNode { val: 1, next: None, prev: None })));
    dnode(&mut b);
    let c = Some(Rc::new(RefCell::new(INode { val: 1, next: None })));
    inode(&c);
}
