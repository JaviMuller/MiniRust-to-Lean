import MiniRustLean.Library.Bundles

/-!
# The `Rc<RefCell<_>>` library bundles (plan C4)

The bundles of the `Rc`/`RefCell` methods that VerificationGym's translations of shared chains
call (`Proof/LayoutRc.lean`), from `rust/rc.rs` (`rust/rc.json`, `rust/rc.names`), as
`Library/Bundles.lean` does for `Box` and `Vec`. The allocation and deallocation paths are
`Bundles.lean`'s (`BoxNewUninit`, `GlobalDeallocate`, bundles of `rust/lib.json`): a bundle of
another dump is used through the function with the same Rust name here, its bodies checked
equal (`minirust_library`).

Three kinds of bundles:
- **Independent of the payload** (`minirust_library`): code that only moves pointers and counts
  (`Option<Rc<_>>`'s helpers, `ptr_eq`, `Weak`'s counters, the borrow panics); one body serves
  every `Rc<RefCell<T>>`.
- **Generic in the payload** (`minirust_generic_library`, instances `Node` and `DNode` of
  `rust/rc.rs`): code whose types mention `T`, a parameter of the bundle with its sizes (`pt`, the
  fields of `T`; `sT`, `sR`, `sI`: the sizes of `T`, `RefCell<T>`, `RcInner<RefCell<T>>`).
  Their summaries hold for every payload (`Library/RcParts.lean`, `RcRef.lean`, `RcClone.lean`,
  `RcWeakDrop.lean`, `RefCellNew.lean`, `RcNew.lean`).
- **The drop of a whole chain**, whose specification depends on the payload's shape
  (`Library/RcDrop.lean`). `Node` is `struct Node { val: i64, next: Option<Rc<RefCell<Node>>> }`
  (`RcInner<RefCell<Node>>`: 40 bytes, the strong count at 0, the weak count at 8, the borrow
  flag at 16, `val` at 24, `next` at 32).

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

/-! ## Independent of the payload -/

-- The panics of a failed borrow (`RefCell`'s `borrow` and `borrow_mut`): with the formatting
-- machinery behind them, about 240 functions that a summary never executes. As bundles of their
-- own, a summary's `Body` hypothesis holds them as one field each instead of one per function.
-- `std::cell::panic_already_mutably_borrowed`.
minirust_library PanicAlreadyMutablyBorrowed from "rust/rc.json" fn 102
-- `std::cell::panic_already_borrowed`.
minirust_library PanicAlreadyBorrowed from "rust/rc.json" fn 108
-- `Rc::ptr_eq(&a, &b)`.
minirust_library RcPtrEq from "rust/rc.json" fn 33
-- `Option::<Rc<_>>::as_ref(&self)`.
minirust_library OptRcAsRef from "rust/rc.json" fn 22
-- `Option::<&Rc<_>>::unwrap(self)`.
minirust_library OptRcUnwrapRef from "rust/rc.json" fn 23
-- `Option::<Rc<_>>::is_none(&self)`.
minirust_library OptRcIsNone from "rust/rc.json" fn 34
-- `Option::<Rc<_>>::is_some(&self)`.
minirust_library OptRcIsSome from "rust/rc.json" fn 35
-- `Option::<Rc<_>>::take(&mut self)`.
minirust_library OptRcTake from "rust/rc.json" fn 36
-- `Option::<Rc<_>>::unwrap(self)`.
minirust_library OptRcUnwrap from "rust/rc.json" fn 37
-- `<WeakInner<'_> as RcInnerPtr>::weak(&self)`: the weak count.
minirust_library WeakWeak from "rust/rc.json" fn 201
-- `<WeakInner<'_> as RcInnerPtr>::dec_weak(&self)`: the weak count minus one.
minirust_library WeakDecWeak from "rust/rc.json" fn 200 uses WeakWeak

/-! ## Generic in the payload (function of `Node`, then of `DNode`) -/

-- `<Rc<RefCell<T>> as Deref>::deref(&self)`: the `RefCell` inside the node.
minirust_generic_library RcDeref from "rust/rc.json" fn 24 also 50
-- `<Rc<RefCell<T>> as Clone>::clone(&self)`: the strong count plus one.
minirust_generic_library RcClone from "rust/rc.json" fn 29 also 48
-- `<Option<Rc<RefCell<T>>> as Clone>::clone(&self)`.
minirust_generic_library OptRcClone from "rust/rc.json" fn 27 also 80 uses RcClone
-- `RefCell::<T>::borrow(&self)`: a shared borrow (the flag plus one).
minirust_generic_library RefCellBorrow from "rust/rc.json" fn 25 also 55 uses PanicAlreadyMutablyBorrowed
-- `<Ref<'_, T> as Deref>::deref(&self)`.
minirust_generic_library RefDeref from "rust/rc.json" fn 26 also 56
-- `drop_in_place::<Ref<'_, T>>`: the end of a shared borrow (the flag minus one).
minirust_generic_library RefDrop from "rust/rc.json" fn 28 also 58
-- `RefCell::<T>::borrow_mut(&self)`: a mutable borrow (the flag from `0` to `-1`).
minirust_generic_library RefCellBorrowMut from "rust/rc.json" fn 30 also 51 uses PanicAlreadyBorrowed
-- `<RefMut<'_, T> as DerefMut>::deref_mut(&mut self)`.
minirust_generic_library RefMutDeref from "rust/rc.json" fn 31 also 52
-- `drop_in_place::<RefMut<'_, T>>`: the end of a mutable borrow (the flag back to `0`).
minirust_generic_library RefMutDrop from "rust/rc.json" fn 32 also 54

-- The parts of `Rc`'s and `Weak`'s drop (`Library/RcParts.lean`).
-- `Rc::<RefCell<T>>::inner(&self)`: the `&RcInner` an `Rc` holds.
minirust_generic_library RcInner from "rust/rc.json" fn 100 also 120
-- `<RcInner<RefCell<T>> as RcInnerPtr>::strong(&self)`: the strong count.
minirust_generic_library RcStrong from "rust/rc.json" fn 171 also 187
-- `<RcInner<RefCell<T>> as RcInnerPtr>::dec_strong(&self)`: the strong count minus one.
minirust_generic_library RcDecStrong from "rust/rc.json" fn 180 also 205 uses RcStrong
-- `Weak::<RefCell<T>, &Global>::inner(&self)`: `Some(WeakInner { weak, strong })` unless dangling.
minirust_generic_library WeakInner from "rust/rc.json" fn 298 also 305
-- `Layout::for_value_raw::<RcInner<RefCell<T>>>(ptr)`: the layout of the node, `(sI, 8)`.
minirust_generic_library LayoutForValueRc from "rust/rc.json" fn 300 also 203
-- `drop_in_place::<Weak<RefCell<T>, &Global>>`, with `Weak::drop` inline, entering the parts
-- and `Global::deallocate` through their summaries (`Library/RcWeakDrop.lean`).
minirust_generic_library WeakDrop from "rust/rc.json" fn 240 also 252 uses WeakInner, WeakDecWeak, WeakWeak, LayoutForValueRc, GlobalDeallocate

-- The constructors, for every payload layout of `rust/rc.rs` and `rust/rc2.rs` (and the first two of
-- `rust/rc3.rs`): they move the payload as a typed value, which their summaries take as a parameter
-- (`TypedBytes`, `Proof/TypedCopy.lean`). Each leaves the payload's drop glue, which only an
-- unwinding call would reach, outside the bundle.
-- `RefCell::<T>::new(value)`.
minirust_generic_library RefCellNew from "rust/rc.json" fn 1 also 4, 7,
  1 in "rust/rc2.json", 4 in "rust/rc2.json", 7 in "rust/rc2.json", 10 in "rust/rc2.json",
  1 in "rust/rc3.json", 4 in "rust/rc3.json" leaving 15
-- `Box::<RcInner<RefCell<T>>>::new(x)`.
minirust_generic_library BoxNewRcInner from "rust/rc.json" fn 17 also 41, 70,
  21 in "rust/rc2.json", 42 in "rust/rc2.json", 63 in "rust/rc2.json", 84 in "rust/rc2.json",
  21 in "rust/rc3.json", 50 in "rust/rc3.json" uses BoxNewUninit leaving 94
-- `Box::<RcInner<RefCell<T>>>::leak(b)`.
minirust_generic_library BoxLeakRcInner from "rust/rc.json" fn 18 also 42, 71,
  22 in "rust/rc2.json", 43 in "rust/rc2.json", 64 in "rust/rc2.json", 85 in "rust/rc2.json",
  22 in "rust/rc3.json", 51 in "rust/rc3.json"
-- `Rc::<RefCell<T>>::new(value)`, entering `Box::new` and `Box::leak` through their summaries.
minirust_generic_library RcNew from "rust/rc.json" fn 2 also 5, 8,
  2 in "rust/rc2.json", 5 in "rust/rc2.json", 8 in "rust/rc2.json", 11 in "rust/rc2.json",
  2 in "rust/rc3.json", 5 in "rust/rc3.json" uses BoxNewRcInner, BoxLeakRcInner leaving 21

/-! ## The whole chain -/

-- `drop_in_place::<Option<Rc<RefCell<Node>>>>` with the whole recursion in one bundle: `Rc`'s
-- drop (fn 38 → `Rc::drop` → `drop_slow` → the value's drop → fn 12 again on `next`), the parts
-- it calls through their summaries (`Library/RcDrop.lean`), for every singly linked payload layout.
minirust_generic_library OptRcDropNode from "rust/rc.json" fn 12 uses RcInner, RcStrong, RcDecStrong, WeakDrop

end MiniRust.Library
