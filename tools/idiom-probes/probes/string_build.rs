#![allow(unused)]
fn main() {
let mut s=String::new(); s.push_str("ab"); s.push('c'); assert!(s.len()==3); assert!(s.as_bytes()[0]==b'a'); assert!(&s[1..]=="bc");
}
