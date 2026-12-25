import MiniRustLean.Library.Bundles.Basic

/-!
# The bundles of `Box<T>` and `Option<Box<T>>`, for every payload `T`

The methods of `Box<T>` and `Option<Box<T>>` that VerificationGym's translations call, generic in the
payload (`minirust_generic_library`; `Library/Bundles/Rc.lean` explains the kinds of bundles), from
`rust/lib.rs` (`Node`, `Tree`) and `rust/box2.rs` (larger nodes, an enum, structs with several fields
that need a drop). Most bodies only mention the size of `T` (the validity of a `Box<T>`); `Box::new`,
`deref` and the drop also its type, a parameter `Ty` (a struct or an enum).

The drop glue is split at every type, so that the proof of a whole structure's drop follows its type
(`Library/Drop/Box.lean`): `DropOptBox` (`drop_in_place::<Option<Box<T>>>`) leaves out
`drop_in_place::<Box<T>>`, `DropBox` leaves out `drop_in_place::<T>`, and `DropFields1`, `2`, `3`
(`drop_in_place` of a struct with that many fields that need a drop) leave out the fields' drops.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `Box::<T>::new(x)`: `box_new_uninit`, then the store of `x` (without the drop glue of `T`, which only
-- an unwinding call would reach).
minirust_generic_library BoxNew from "../rust/lib.json" fn 4
  also 15, 20 in "../rust/box2.json", 39 in "../rust/box2.json", 6 in "../rust/box2.json" uses BoxNewUninit
  leaving 30

/-! ## `Option<Box<T>>` -/

-- `Option::<Box<T>>::take(&mut self)`.
minirust_generic_library OptBoxTake from "../rust/lib.json" fn 11
  also 31 in "../rust/box2.json", 50 in "../rust/box2.json", 68 in "../rust/box2.json"
-- `mem::replace::<Option<Box<T>>>(dest, src)`.
minirust_generic_library OptBoxReplace from "../rust/lib.json" fn 32
  also 35 in "../rust/box2.json", 54 in "../rust/box2.json", 72 in "../rust/box2.json"
-- `mem::take::<Option<Box<T>>>(dest)`.
minirust_generic_library OptBoxMemTake from "../rust/box2.json" fn 34 also 53, 71
-- `mem::replace::<Box<T>>(dest, src)`.
minirust_generic_library BoxReplace from "../rust/box2.json" fn 33 also 52, 70
-- `Option::<Box<T>>::is_some(&self)`.
minirust_generic_library OptBoxIsSome from "../rust/lib.json" fn 5
  also 21 in "../rust/box2.json", 40 in "../rust/box2.json", 58 in "../rust/box2.json"
-- `Option::<Box<T>>::is_none(&self)`.
minirust_generic_library OptBoxIsNone from "../rust/lib.json" fn 6
  also 22 in "../rust/box2.json", 41 in "../rust/box2.json", 59 in "../rust/box2.json"
-- `Option::<Box<T>>::as_ref(&self)`.
minirust_generic_library OptBoxAsRef from "../rust/lib.json" fn 7
  also 35, 23 in "../rust/box2.json", 42 in "../rust/box2.json", 60 in "../rust/box2.json"
-- `Option::<Box<T>>::as_mut(&mut self)`.
minirust_generic_library OptBoxAsMut from "../rust/lib.json" fn 9
  also 27 in "../rust/box2.json", 46 in "../rust/box2.json", 64 in "../rust/box2.json"
-- `Option::<Box<T>>::as_deref(&self)`.
minirust_generic_library OptBoxAsDeref from "../rust/lib.json" fn 16
  also 25 in "../rust/box2.json", 44 in "../rust/box2.json", 62 in "../rust/box2.json"
-- `Option::<Box<T>>::as_deref_mut(&mut self)`.
minirust_generic_library OptBoxAsDerefMut from "../rust/box2.json" fn 29 also 48, 66
-- `Option::<Box<T>>::unwrap(self)`.
minirust_generic_library OptBoxUnwrap from "../rust/lib.json" fn 12
  also 32 in "../rust/box2.json", 51 in "../rust/box2.json", 69 in "../rust/box2.json"
-- `Option::<&U>::unwrap(self)`, `U` a `Box<T>` or a `T`.
minirust_generic_library OptRefUnwrap from "../rust/lib.json" fn 8
  also 24 in "../rust/box2.json", 43 in "../rust/box2.json", 61 in "../rust/box2.json",
    26 in "../rust/box2.json", 45 in "../rust/box2.json", 63 in "../rust/box2.json"
-- `Option::<&mut U>::unwrap(self)`, `U` a `Box<T>` or a `T`.
minirust_generic_library OptRefMutUnwrap from "../rust/lib.json" fn 10
  also 28 in "../rust/box2.json", 47 in "../rust/box2.json", 65 in "../rust/box2.json",
    30 in "../rust/box2.json", 49 in "../rust/box2.json", 67 in "../rust/box2.json"

/-! ## The drop -/

-- `<Box<T> as Drop>::drop(&mut self)`: the layout of `T`, then `Global::deallocate`.
minirust_generic_library BoxDrop from "../rust/lib.json" fn 33
  also 59, 84 in "../rust/box2.json", 88 in "../rust/box2.json", 79 in "../rust/box2.json"
  uses GlobalDeallocate
-- `drop_in_place::<Box<T>>`, without `drop_in_place::<T>`.
minirust_generic_library DropBox from "../rust/lib.json" fn 13
  also 37, 38 in "../rust/box2.json", 57 in "../rust/box2.json", 17 in "../rust/box2.json" uses BoxDrop
  leaving 30
-- `drop_in_place::<Option<Box<T>>>`, without `drop_in_place::<Box<T>>`.
minirust_generic_library DropOptBox from "../rust/lib.json" fn 14
  also 17, 16 in "../rust/box2.json", 15 in "../rust/box2.json", 75 in "../rust/box2.json" leaving 13
-- `mem::drop::<Box<T>>(x)`, without the drop glue.
minirust_generic_library BoxMemDrop from "../rust/box2.json" fn 37 also 56, 74 leaving 38
-- `mem::drop::<Option<Box<T>>>(x)`, without the drop glue.
minirust_generic_library OptBoxMemDrop from "../rust/box2.json" fn 36 also 55, 73 leaving 16
-- `drop_in_place` of a struct with one field that needs a drop, without the fields' drops.
minirust_generic_library DropFields1 from "../rust/box2.json" fn 12 also 13 leaving 16
-- `drop_in_place` of a struct with two fields that need a drop, without the fields' drops.
minirust_generic_library DropFields2 from "../rust/box2.json" fn 11 also 10 leaving 16, 78
-- `drop_in_place` of a struct with three fields that need a drop, without the fields' drops.
minirust_generic_library DropFields3 from "../rust/box2.json" fn 9 also 8 leaving 16, 15, 78

end MiniRust.Library
