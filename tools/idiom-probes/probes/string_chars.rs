#![allow(unused)]
fn main() {
let s=String::from("abca"); assert!(s.chars().filter(|c|*c=='a').count()==2); let r:String=s.chars().rev().collect(); assert!(r=="acba");
}
