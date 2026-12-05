#![allow(unused)]
fn main() {
let c='7'; assert!(c.is_ascii_digit()); assert!(c.to_digit(10)==Some(7)); assert!('a'.to_ascii_uppercase()=='A'); assert!(('a' as u8 + 1) as char=='b');
}
