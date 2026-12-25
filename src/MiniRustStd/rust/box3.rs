// The `?` operator on `Option<Box<T>>` (AV-0007, AV-0067) and `Option::<&Box<T>>::is_some_and` with a
// closure (SB-0021), for the generic bundles of `MiniRustStd/Option/BoxTry.lean`: two payloads of different
// sizes. `main` only has to reach every function.
extern crate intrinsics;
use intrinsics::*;

// AV-0007, SB-0021: 24 bytes.
pub struct A {
    pub val: i64,
    pub left: Option<Box<A>>,
    pub right: Option<Box<A>>,
}
// AV-0067: 40 bytes.
pub struct B {
    pub key: i64,
    pub left: Option<Box<B>>,
    pub middle: Option<Box<B>>,
    pub right: Option<Box<B>>,
    pub end: bool,
}

fn fa(t: Option<Box<A>>) -> Option<Box<A>> {
    let mut n = t?;
    n.val += 1;
    Some(n)
}
fn fb(t: Option<Box<B>>) -> Option<Box<B>> {
    let mut n = t?;
    n.key += 1;
    Some(n)
}

fn main() {
    let a = fa(Some(Box::new(A { val: 1, left: None, right: None })));
    print(a.as_ref().is_some_and(|x| x.left.is_some()));
    print(a.as_ref().is_some_and(|x| x.val == 2));
    let b = fb(Some(Box::new(B { key: 1, left: None, middle: None, right: None, end: true })));
    print(b.as_ref().is_some_and(|x| x.end));
}
