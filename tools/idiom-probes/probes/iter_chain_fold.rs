#![allow(unused)]
fn main() {
let s=(1..=10i64).step_by(2).fold(0,|a,x|a+x); assert!(s==25); let v:Vec<i64>=(0..5).chain(5..7).skip(1).take(3).collect(); assert!(v==vec![1,2,3]);
}
