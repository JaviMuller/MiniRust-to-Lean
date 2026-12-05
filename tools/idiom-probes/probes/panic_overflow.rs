#![allow(unused)]
fn main() {
let a:i64=std::hint::black_box(i64::MAX); let r=std::panic::catch_unwind(|| a+1); assert!(r.is_err());
}
