#![allow(unused)]
fn main() {
// rustc inlines a literal argument into the format string: no formatter is called.
let s = format!("{}", 7i64); assert!(s == "7");
}
