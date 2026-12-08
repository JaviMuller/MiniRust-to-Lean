extern crate intrinsics;
use intrinsics::*;

/// A node of a singly linked list (HS-0108).
pub struct Node {
    pub val: i64,
    pub next: Option<Box<Node>>,
}

/// HS-0108 `get_next`: detach and return the tail of the list that starts at `x`.
pub fn get_next(x: &mut Node) -> Option<Box<Node>> {
    x.next.take()
}

/// The input list, non-empty (HS-0108's precondition).
static INPUT: &[i64] = &[1, 2, 3];

/// Prints the values of a list, then -1.
fn print_list(mut p: &Option<Box<Node>>) {
    while let Some(b) = p {
        print(b.val);
        p = &b.next;
    }
    print(-1);
}

fn main() {
    // Build the list `INPUT` on the heap (all but the first node), the first node `x` on the stack.
    let mut rest: Option<Box<Node>> = None;
    let mut i = INPUT.len();
    while i > 1 {
        i -= 1;
        rest = Some(Box::new(Node { val: INPUT[i], next: rest }));
    }
    let mut x = Node { val: INPUT[0], next: rest };
    let r = get_next(&mut x);
    print(x.val);
    print_list(&x.next);
    print_list(&r);
}
