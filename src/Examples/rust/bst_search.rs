extern crate intrinsics;
use intrinsics::*;

/// A node of a binary search tree (AV-0009).
pub struct Node {
    pub val: i64,
    pub left: Option<Box<Node>>,
    pub right: Option<Box<Node>>,
}

/// AV-0009: is `x` in the binary search tree `t`?
pub fn search(t: Option<&Node>, x: i64) -> bool {
    match t {
        None => false,
        Some(node) => {
            if x == node.val {
                true
            } else if x < node.val {
                search(node.left.as_deref(), x)
            } else {
                search(node.right.as_deref(), x)
            }
        }
    }
}

fn leaf(v: i64) -> Option<Box<Node>> {
    Some(Box::new(Node { val: v, left: None, right: None }))
}

fn node(v: i64, l: Option<Box<Node>>, r: Option<Box<Node>>) -> Option<Box<Node>> {
    Some(Box::new(Node { val: v, left: l, right: r }))
}

fn main() {
    let t = node(5, node(3, leaf(1), leaf(4)), node(8, leaf(7), leaf(9)));
    let mut x = -1;
    while x <= 10 {
        print(search(t.as_deref(), x) as i64);
        x += 1;
    }
    print(search(None, 0) as i64);
}
