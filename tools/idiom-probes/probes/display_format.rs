#![allow(unused)]
fn main() {
let x = std::hint::black_box(7i64); let s = format!("{}", x); assert!(s == "7");
}
