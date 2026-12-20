// The small `Rc`/`RefCell` functions of VerificationGym's translations that `rc.rs`, `rc2.rs` and
// `rc3.rs` do not call (plan C4.3): `Option::map` over `Rc::downgrade` and `Option::and_then` over
// `Weak::upgrade` (a function name as the argument, SV-0024, SV-0031, SV-0038), `RefMut`'s shared
// `deref` and `mem::drop` of a `RefMut` (LS-0023) and of an `Rc` (SV-0034, SV-0037). Three payload
// layouts, two doubly linked and one tree, so that the generic bundles take the payload's fields
// and sizes as parameters.
extern crate intrinsics;
use intrinsics::*;
use std::cell::RefCell;
use std::rc::{Rc, Weak};

// SV-0024: `{ val, next, prev }`.
pub struct SNode {
    pub val: i64,
    pub next: Option<Rc<RefCell<SNode>>>,
    pub prev: Option<Weak<RefCell<SNode>>>,
}

// A 32-byte doubly linked payload, `prev` before `next`.
pub struct WNode {
    pub key: i64,
    pub prev: Option<Weak<RefCell<WNode>>>,
    pub next: Option<Rc<RefCell<WNode>>>,
    pub val: i64,
}

// LS-0023: `{ left, right, parent, mark }`.
pub struct TNode {
    pub left: Option<Rc<RefCell<TNode>>>,
    pub right: Option<Rc<RefCell<TNode>>>,
    pub parent: Option<Rc<RefCell<TNode>>>,
    pub mark: bool,
}

fn snode(h: Rc<RefCell<SNode>>) {
    let q = Some(h.clone());
    let w = q.as_ref().map(Rc::downgrade);
    let u = w.as_ref().and_then(Weak::upgrade);
    if u.is_some() {
        let n = h.borrow_mut();
        print(n.val);
        drop(n);
    }
    drop(h);
}

fn wnode(h: Rc<RefCell<WNode>>) {
    let q = Some(h.clone());
    let w = q.as_ref().map(Rc::downgrade);
    let u = w.as_ref().and_then(Weak::upgrade);
    if u.is_some() {
        let n = h.borrow_mut();
        print(n.val);
        drop(n);
    }
    drop(h);
}

fn tnode(h: Rc<RefCell<TNode>>) {
    let n = h.borrow_mut();
    if n.mark && n.left.is_none() {
        print(1);
    }
    drop(n);
    drop(h);
}

fn main() {
    snode(Rc::new(RefCell::new(SNode { val: 1, next: None, prev: None })));
    wnode(Rc::new(RefCell::new(WNode { key: 1, prev: None, next: None, val: 2 })));
    tnode(Rc::new(RefCell::new(TNode { left: None, right: None, parent: None, mark: true })));
}
