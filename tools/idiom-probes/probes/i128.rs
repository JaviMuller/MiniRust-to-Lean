#![allow(unused)]
fn main() {
let a:i128=1<<100; assert!(a/3>0); let b:u128=(a as u128)*3; assert!(b%7<7);
}
