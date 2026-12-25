//! Enums whose variants own memory, for `src/MiniRustLean/Library/Bundles/Enum.lean`: the drop glue of an
//! enum by the number of fields that need a drop in each variant (`drop_in_place` switches on the
//! discriminant, then drops the variant's fields in a row). Several enums per shape, so that the enum's
//! layout is a parameter of the bundle: one with a tag of its own, one whose tag is in the niche of a field with one
//! value to spare (`BorrowedFd`), ones with many values to spare (`Tag`, `Byte`) in each of the
//! variants, at other offsets and with other numbers of cases. In each enum every field that needs a drop has a type of its own (the drop glues are
//! parameters of the bundle too), and these types have no niche. `main` only has to reach every function;
//! what it computes does not matter.
extern crate intrinsics;
use intrinsics::*;
use std::os::fd::BorrowedFd;

pub struct Node {
    pub val: i64,
    pub next: Option<Box<Node>>,
}
type Link = Option<Box<Node>>;
type Fd = BorrowedFd<'static>;

pub struct W1(Link);
pub struct W2(W1);
pub struct W3(W2);
pub struct W4(W3);

#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Byte {
    Min = 0,
    Max = 253,
}
type Pad = [u8; 7];

/// Its tag has eight bytes.
#[derive(Clone, Copy)]
pub enum Tag {
    A(i64),
    B(i64),
}

// Nothing or one.
pub enum None1A {
    A,
    B(i64, Link),
}
pub enum None1B {
    A(i64),
    B(Link, Fd, u32, i64, i64),
}
pub enum None1C {
    A(i64),
    B(i64, i64, W1, Tag),
}
pub enum None1D {
    A(i64, i64, i64, i64, Tag),
    B(i64, i64, i64, W1),
}

// Nothing or two (SB-0006).
pub enum None2A {
    A(bool),
    B(bool, Link, i64, W1),
}
pub enum None2B {
    A,
    B(Link, Fd, u32, i64, W2),
}
pub enum None2C {
    A(i64),
    B(i64, i64, W2, Tag, i64, Link),
}
pub enum None2D {
    A([i64; 7], Tag),
    B(i64, i64, i64, W2, W3),
}

// Nothing, two or three (SB-0026).
pub enum None23A {
    A,
    B(Link, i64, W1),
    C(W2, i64, W3, i64, W4),
}
pub enum None23B {
    A(i64),
    B(i64, i64, Link, Byte, Pad, W1, i64, i64),
    C(i64, W2, i64, W3, i64, W4),
}
pub enum None23C {
    A([i64; 7], Byte, Pad),
    B(i64, Link, W1),
    C(W2, W3, i64, W4),
}
pub enum None23D {
    A(i64),
    B(i64, i64, i64, Link, W1),
    C(i64, i64, W2, i64, W3, i64, Byte, Pad, W4),
}

// One or one (SB-0026's `UpD`).
pub enum One1A {
    A(bool, Link),
    B(W1, i64),
}
pub enum One1B {
    A(Link),
    B(i64, Fd, u32, W2),
}
pub enum One1C {
    A(i64, i64, W2, Tag),
    B(Link),
}

fn node() -> Link {
    Some(Box::new(Node { val: 1, next: None }))
}
fn w1() -> W1 {
    W1(node())
}
fn w2() -> W2 {
    W2(w1())
}
fn w3() -> W3 {
    W3(w2())
}
fn w4() -> W4 {
    W4(w3())
}

fn main() {
    let a1 = [None1A::A, None1A::B(1, node())];
    let a2 = [None1B::A(1)];
    let byte = if a1.len() == 2 { Byte::Min } else { Byte::Max };
    let p = [1; 7];
    let p2 = [1; 7];
    let t = if a1.len() == 2 { Tag::A(1) } else { Tag::B(1) };
    let a3 = [None1C::A(1), None1C::B(1, 2, w1(), t)];
    let a4 = [None1D::A(1, 2, 3, 4, t), None1D::B(1, 2, 3, w1())];
    let b1 = [None2A::A(true), None2A::B(true, node(), 1, w1())];
    let b2 = [None2B::A];
    let b3 = [None2C::A(1), None2C::B(1, 2, w2(), t, 3, node())];
    let b4 = [None2D::A(p2, t), None2D::B(1, 2, 3, w2(), w3())];
    let c1 = [None23A::A, None23A::B(node(), 1, w1()), None23A::C(w2(), 1, w3(), 2, w4())];
    let c2 = [None23B::B(1, 2, node(), byte, p, w1(), 3, 4), None23B::C(1, w2(), 2, w3(), 3, w4())];
    let c3 = [None23C::A([1; 7], byte, p), None23C::B(1, node(), w1()), None23C::C(w2(), w3(), 1, w4())];
    let c4 = [None23D::B(1, 2, 3, node(), w1()), None23D::C(1, 2, w2(), 3, w3(), 4, byte, p, w4())];
    let d1 = [One1A::A(true, node()), One1A::B(w1(), 1)];
    let d2 = [One1B::A(node())];
    let d3 = [One1C::A(1, 2, w2(), t), One1C::B(node())];
    print((a1.len() + a2.len() + a3.len() + b1.len() + b2.len() + b3.len()) as i64);
    print((a4.len() + b4.len() + c4.len()) as i64);
    print((c1.len() + c2.len() + c3.len() + d1.len() + d2.len() + d3.len()) as i64);
}
