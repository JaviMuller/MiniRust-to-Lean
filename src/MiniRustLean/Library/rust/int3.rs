//! The integer methods, comparisons, conversions and `Option`s of integers that VerificationGym's
//! translations call, for the bundles of `src/MiniRustLean/Library/` (`Bundles/Int.lean`), as `int2.rs`. `main` only has to
//! reach every function; what it computes does not matter. The generic functions are called at two or
//! three types, so that a bundle can abstract the type (`minirust_generic_library`).
use std::hint::black_box;

fn opts<T: Copy + PartialEq + Default>(x: Option<T>, d: T) {
    black_box(x.unwrap());
    black_box(x.unwrap_or(d));
    black_box(x.is_some());
    black_box(x.is_none());
    black_box(x == Some(d));
    black_box(x != None);
    black_box(Some(&d).unwrap());
    black_box(d.clone());
    black_box(T::default());
}

fn ords<T: Copy + Ord>(a: T, b: T) {
    black_box(a.max(b));
    black_box(a.min(b));
    black_box(a.cmp(&b));
    black_box(a == b);
    black_box(&a == &b);
    black_box(&a != &b);
    black_box(&a < &b);
    black_box(&a <= &b);
    black_box(&a > &b);
    black_box(&a >= &b);
    black_box(PartialEq::eq(&a, &b));
}

fn main() {
    let a: i64 = black_box(7);
    let b: i64 = black_box(3);
    let c: u64 = black_box(7);
    let d: u64 = black_box(3);
    let e: i32 = black_box(7);
    let f: i32 = black_box(3);
    opts(Some(a), b);
    opts(Some(c), d);
    opts(Some(e), f);
    ords(a, b);
    ords(c, d);
    ords(e, f);
    // arithmetic
    black_box(a.pow(2));
    black_box(c.pow(2));
    black_box(a.div_euclid(b));
    black_box(c.div_ceil(d));
    black_box(a + &b);
    black_box(&c % d);
    let mut g = a;
    g += &b;
    black_box(g);
    let x: u8 = black_box(7);
    let y: u8 = black_box(3);
    black_box(&x + y);
    black_box(&x + &y);
    // conversions
    black_box(u16::from(x));
    black_box(char::from(x));
    black_box(u8::try_from(a).unwrap());
    black_box(u32::try_from(c).unwrap());
}
