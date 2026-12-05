#![allow(unused)]
fn main() {
let f: Box<dyn Fn(i64)->i64> = Box::new(|x| x+1); let g: &dyn Fn(i64)->i64 = &|x| x*2; fn ap(h: fn(i64)->i64, x:i64)->i64{h(x)} fn inc(x:i64)->i64{x+1} assert!(f(1)==2&&g(2)==4&&ap(inc,1)==2);
}
