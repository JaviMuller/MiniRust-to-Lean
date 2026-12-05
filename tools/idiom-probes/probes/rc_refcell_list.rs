#![allow(unused)]
fn main() {
use std::rc::Rc; use std::cell::RefCell; struct N{v:i64,next:Option<Rc<RefCell<N>>>} let a=Rc::new(RefCell::new(N{v:1,next:None})); let b=Rc::new(RefCell::new(N{v:2,next:Some(a.clone())})); a.borrow_mut().v=5; assert!(b.borrow().next.as_ref().unwrap().borrow().v==5);
}
