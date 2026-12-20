// More `Rc<RefCell<_>>` payload layouts of VerificationGym's translations (plan C4.3), next to
// `rc.rs`'s `Node`/`DNode`/`INode`. A file of its own so that `rc.json`'s function numbers, which
// the bundles of `Library/BundlesRc.lean` name, stay as they are.
extern crate intrinsics;
use intrinsics::*;
use std::cell::RefCell;
use std::rc::{Rc, Weak};

// Singly linked, `next` declared first (SV-0036/0037: `{ next, value: i32 }`).
pub struct NNode {
    pub next: Option<Rc<RefCell<NNode>>>,
    pub value: i32,
}

// Singly linked, a `usize` payload (SV-0033: `{ addr: usize, next }`).
pub struct UNode {
    pub addr: usize,
    pub next: Option<Rc<RefCell<UNode>>>,
}

// Singly linked, a 24-byte payload (two `i64` before `next`): with the 16-byte ones, it makes the
// payload's sizes parameters of the generic bundles instead of constants.
pub struct KNode {
    pub key: i64,
    pub val: i64,
    pub next: Option<Rc<RefCell<KNode>>>,
}

// Doubly linked, `prev` before `next` (HS-0070/0075/0077, SB-0037: `{ val, prev, next }`).
pub struct PNode {
    pub val: i64,
    pub prev: Option<Weak<RefCell<PNode>>>,
    pub next: Option<Rc<RefCell<PNode>>>,
}

fn nnode(x: &Option<Rc<RefCell<NNode>>>) {
    let h = x.as_ref().unwrap();
    let n = Rc::new(RefCell::new(NNode { next: h.borrow().next.clone(), value: 1 }));
    h.borrow_mut().next = Some(n.clone());
    let mut t = x.clone();
    let u = t.take().unwrap();
    print(u.borrow().value as i64);
}

fn unode(x: &Option<Rc<RefCell<UNode>>>) {
    let h = x.as_ref().unwrap();
    let n = Rc::new(RefCell::new(UNode { addr: 1, next: h.borrow().next.clone() }));
    h.borrow_mut().next = Some(n.clone());
    let mut t = x.clone();
    let u = t.take().unwrap();
    print(u.borrow().addr as i64);
}

fn knode(x: &Option<Rc<RefCell<KNode>>>) {
    let h = x.as_ref().unwrap();
    let n = Rc::new(RefCell::new(KNode { key: 1, val: 2, next: h.borrow().next.clone() }));
    h.borrow_mut().next = Some(n.clone());
    let mut t = x.clone();
    let u = t.take().unwrap();
    print(u.borrow().val + u.borrow().key);
}

fn pnode(x: &mut Option<Rc<RefCell<PNode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(PNode { val: 1, prev: None, next: Some(h.clone()) }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().val);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn main() {
    let a = Some(Rc::new(RefCell::new(NNode { next: None, value: 1 })));
    nnode(&a);
    let b = Some(Rc::new(RefCell::new(UNode { addr: 1, next: None })));
    unode(&b);
    let d = Some(Rc::new(RefCell::new(KNode { key: 1, val: 2, next: None })));
    knode(&d);
    let mut c = Some(Rc::new(RefCell::new(PNode { val: 1, prev: None, next: None })));
    pnode(&mut c);
}
