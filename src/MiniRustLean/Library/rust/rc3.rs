// Doubly linked `Rc<RefCell<_>>` payload layouts of VerificationGym's translations (plan C4.3),
// next to `rc.rs`'s `DNode` (`next` before `prev`) and `rc2.rs`'s `PNode` (`prev` before `next`).
// The drop glue drops the fields in declaration order, so the two orders are two drop shapes; each
// gets two more instances here, one with a 24-byte payload, so that the generic bundles take the
// payload's sizes as parameters. A file of its own so that `rc.json`'s and `rc2.json`'s function
// numbers stay as they are.
extern crate intrinsics;
use intrinsics::*;
use std::cell::RefCell;
use std::rc::{Rc, Weak};

// `next` before `prev`, the payload last (SV-0031: `{ next, prev, element }`).
pub struct ENode {
    pub next: Option<Rc<RefCell<ENode>>>,
    pub prev: Option<Weak<RefCell<ENode>>>,
    pub element: i64,
}

// `next` before `prev`, a 24-byte payload.
pub struct FNode {
    pub key: i64,
    pub val: i64,
    pub next: Option<Rc<RefCell<FNode>>>,
    pub prev: Option<Weak<RefCell<FNode>>>,
}

// `prev` before `next`, the payload last (SV-0038: `{ prev, next, value }`).
pub struct QNode {
    pub prev: Option<Weak<RefCell<QNode>>>,
    pub next: Option<Rc<RefCell<QNode>>>,
    pub value: i64,
}

// `prev` before `next`, a 24-byte payload.
pub struct RNode {
    pub key: i64,
    pub val: i64,
    pub prev: Option<Weak<RefCell<RNode>>>,
    pub next: Option<Rc<RefCell<RNode>>>,
}

fn enode(x: &mut Option<Rc<RefCell<ENode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(ENode { next: Some(h.clone()), prev: None, element: 1 }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().element);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn fnode(x: &mut Option<Rc<RefCell<FNode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(FNode { key: 1, val: 2, next: Some(h.clone()), prev: None }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().val + q.borrow().key);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn qnode(x: &mut Option<Rc<RefCell<QNode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(QNode { prev: None, next: Some(h.clone()), value: 1 }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().value);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn rnode(x: &mut Option<Rc<RefCell<RNode>>>) {
    let h = x.as_ref().unwrap().clone();
    let n = Rc::new(RefCell::new(RNode { key: 1, val: 2, prev: None, next: Some(h.clone()) }));
    h.borrow_mut().prev = Some(Rc::downgrade(&n));
    let p = h.borrow().prev.clone();
    let q = p.unwrap().upgrade().unwrap();
    if Rc::ptr_eq(&q, &n) || x.is_none() {
        print(q.borrow().val + q.borrow().key);
    }
    let w = h.borrow().prev.as_ref().unwrap().upgrade();
    *x = w;
}

fn main() {
    let mut e = Some(Rc::new(RefCell::new(ENode { next: None, prev: None, element: 1 })));
    enode(&mut e);
    let mut f = Some(Rc::new(RefCell::new(FNode { key: 1, val: 2, next: None, prev: None })));
    fnode(&mut f);
    let mut q = Some(Rc::new(RefCell::new(QNode { prev: None, next: None, value: 1 })));
    qnode(&mut q);
    let mut r = Some(Rc::new(RefCell::new(RNode { key: 1, val: 2, prev: None, next: None })));
    rnode(&mut r);
}
