// The source of `optmap.json`: `Option::<T>::map` with closures, for payloads, results and environments of several layouts
// (the bundle `OptionMap`).
use std::cell::RefCell;
use std::rc::Rc;

pub struct DNode {
    pub data: i64,
    pub next: Option<Rc<RefCell<DNode>>>,
}

pub struct Node {
    pub data: i64,
    pub next: Option<Box<Node>>,
}

#[derive(Clone, Copy, PartialEq)]
pub struct Wide {
    pub data: i64,
    pub flag: bool,
}

pub fn rc_to_box(x: Option<Rc<RefCell<DNode>>>) -> Option<Box<Node>> {
    x.map(|h| {
        let h = h.borrow();
        Box::new(Node { data: h.data, next: rc_to_box(h.next.clone()) })
    })
}

pub fn int_ref_env(x: Option<i64>, d: i64) -> Option<i64> {
    x.map(|a| a.wrapping_add(d))
}

pub fn int_move_env(x: Option<u32>, d: u32) -> Option<u64> {
    x.map(move |a| a.wrapping_add(d) as u64)
}

pub fn ref_to_int(x: Option<&i64>) -> Option<i64> {
    x.map(|a| *a)
}

pub fn int_to_bool(x: Option<i64>, d: i64, e: i64) -> Option<bool> {
    x.map(|a| d <= a && a <= e)
}

pub fn pair_to_u8(x: Option<(i64, i64)>) -> Option<u8> {
    x.map(|p| if p.0 < p.1 { 1 } else { 0 })
}

pub fn bool_to_wide(x: Option<bool>, d: i64) -> Option<Wide> {
    x.map(|a| Wide { data: d, flag: a })
}

pub fn wide_to_int(x: Option<Wide>) -> Option<i64> {
    x.map(|p| p.data)
}

pub fn main() {
    let l = Some(Rc::new(RefCell::new(DNode { data: 1, next: None })));
    assert!(rc_to_box(l).is_some());
    assert!(int_ref_env(Some(1), 2) == Some(3));
    assert!(int_move_env(Some(1), 2) == Some(3));
    assert!(ref_to_int(Some(&5)) == Some(5));
    assert!(int_to_bool(Some(1), 0, 2) == Some(true));
    assert!(pair_to_u8(Some((1, 2))) == Some(1));
    assert!(bool_to_wide(Some(true), 4) == Some(Wide { data: 4, flag: true }));
    assert!(wide_to_int(Some(Wide { data: 4, flag: true })) == Some(4));
}
