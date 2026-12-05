#![allow(unused)]
fn main() {
let s=" a b "; let p:Vec<&str>=s.trim().split(' ').collect(); assert!(p==vec!["a","b"]); assert!("abc".starts_with("ab") && "abc".contains("bc"));
}
