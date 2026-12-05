#![allow(unused)]
fn main() {
use std::rc::{Rc,Weak}; use std::cell::RefCell; struct N{p:RefCell<Weak<N>>,v:i64} let a=Rc::new(N{p:RefCell::new(Weak::new()),v:1}); let b=Rc::new(N{p:RefCell::new(Weak::new()),v:2}); *b.p.borrow_mut()=Rc::downgrade(&a); assert!(b.p.borrow().upgrade().unwrap().v==1);
}
