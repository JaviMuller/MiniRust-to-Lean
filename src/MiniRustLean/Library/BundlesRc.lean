import MiniRustLean.Library.Bundles

/-!
# The `Rc<RefCell<_>>` library bundles (plan C4)

The bundles of the `Rc`/`RefCell` methods that VerificationGym's translations of shared chains
call (`Proof/LayoutRc.lean`), from `rust/rc.rs` (`rust/rc.json`, `rust/rc.names`), as
`Library/Bundles.lean` does for `Box` and `Vec`. The allocation and deallocation paths are
`Bundles.lean`'s (`BoxNewUninit`, `GlobalDeallocate`, bundles of `rust/lib.json`): a bundle of
another dump is used through the function with the same Rust name here, its bodies checked
equal (`minirust_library`).

`Node` is `struct Node { val: i64, next: Option<Rc<RefCell<Node>>> }` (`RcInner<RefCell<Node>>`:
40 bytes, the strong count at 0, the weak count at 8, the borrow flag at 16, `val` at 24, `next`
at 32). **Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- The panics of a failed borrow (`RefCell`'s `borrow` and `borrow_mut`): with the formatting
-- machinery behind them, about 240 functions that a summary never executes. As bundles of their
-- own, a summary's `Body` hypothesis holds them as one field each instead of one per function.
-- `std::cell::panic_already_mutably_borrowed`.
minirust_library PanicAlreadyMutablyBorrowed from "rust/rc.json" fn 102
-- `std::cell::panic_already_borrowed`.
minirust_library PanicAlreadyBorrowed from "rust/rc.json" fn 108

-- `<Rc<RefCell<Node>> as Deref>::deref(&self)`: the `RefCell` inside the node.
minirust_library RcDerefNode from "rust/rc.json" fn 24
-- `<Rc<RefCell<Node>> as Clone>::clone(&self)`: the strong count plus one.
minirust_library RcCloneNode from "rust/rc.json" fn 29
-- `<Option<Rc<RefCell<Node>>> as Clone>::clone(&self)`.
minirust_library OptRcCloneNode from "rust/rc.json" fn 27 uses RcCloneNode
-- `RefCell::<Node>::borrow(&self)`: a shared borrow (the flag plus one).
minirust_library RefCellBorrowNode from "rust/rc.json" fn 25 uses PanicAlreadyMutablyBorrowed
-- `<Ref<'_, Node> as Deref>::deref(&self)`.
minirust_library RefDerefNode from "rust/rc.json" fn 26
-- `drop_in_place::<Ref<'_, Node>>`: the end of a shared borrow (the flag minus one).
minirust_library RefDropNode from "rust/rc.json" fn 28
-- `RefCell::<Node>::borrow_mut(&self)`: a mutable borrow (the flag from `0` to `-1`).
minirust_library RefCellBorrowMutNode from "rust/rc.json" fn 30 uses PanicAlreadyBorrowed
-- `<RefMut<'_, Node> as DerefMut>::deref_mut(&mut self)`.
minirust_library RefMutDerefNode from "rust/rc.json" fn 31
-- `drop_in_place::<RefMut<'_, Node>>`: the end of a mutable borrow (the flag back to `0`).
minirust_library RefMutDropNode from "rust/rc.json" fn 32
-- `Rc::<RefCell<Node>>::ptr_eq(&a, &b)`.
minirust_library RcPtrEqNode from "rust/rc.json" fn 33
-- `Option::<Rc<RefCell<Node>>>::as_ref(&self)`.
minirust_library OptRcAsRefNode from "rust/rc.json" fn 22
-- `Option::<&Rc<RefCell<Node>>>::unwrap(self)`.
minirust_library OptRcUnwrapRefNode from "rust/rc.json" fn 23
-- `Option::<Rc<RefCell<Node>>>::is_none(&self)`.
minirust_library OptRcIsNoneNode from "rust/rc.json" fn 34
-- `Option::<Rc<RefCell<Node>>>::is_some(&self)`.
minirust_library OptRcIsSomeNode from "rust/rc.json" fn 35
-- `Option::<Rc<RefCell<Node>>>::take(&mut self)`.
minirust_library OptRcTakeNode from "rust/rc.json" fn 36
-- `Option::<Rc<RefCell<Node>>>::unwrap(self)`.
minirust_library OptRcUnwrapNode from "rust/rc.json" fn 37
-- `Rc::<RefCell<Node>>::new(value)`: a new node (`Box::<RcInner<…>>::new`, counts `1`).
minirust_library RcNewNode from "rust/rc.json" fn 2 uses BoxNewUninit
-- `drop_in_place::<Rc<RefCell<Node>>>`: the strong count minus one; at zero, the node's drop
-- (its `next`, recursively) and, with the weak count at zero, its deallocation.
minirust_library RcDropNode from "rust/rc.json" fn 38 uses GlobalDeallocate
-- `drop_in_place::<Option<Rc<RefCell<Node>>>>`.
minirust_library OptRcDropNode from "rust/rc.json" fn 12 uses RcDropNode

end MiniRust.Library
