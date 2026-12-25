import MiniRustLean.Library.Rc.WeakDropOwned
import MiniRustLean.Library.Bundles.Box

/-!
# The bundles of the drop of `Rc<RefCell<T>>`, for every payload `T`

The drop glue split at every type, as for `Box` (`Library/Bundles/Box.lean`), so that the proof of a whole
structure's drop follows its type (`Library/Rc/Drop.lean`): `DropOptRc` (`drop_in_place::<Option<Rc<_>>>`)
leaves out `drop_in_place::<Rc<_>>`, `DropRc` (with `Rc::drop`, `drop_slow` and the `RefCell` around the value)
leaves out `drop_in_place::<T>`, which is `DropFields1`, `2` or `3` for a node with that many links. The `Weak`
links' glue is `OptWeakDrop` (`Library/Rc/WeakDropOwned.lean`).

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `drop_in_place::<Option<Rc<RefCell<T>>>>`, without `drop_in_place::<Rc<RefCell<T>>>`.
minirust_generic_library DropOptRc from "../rust/rc.json" fn 12
  also 11, 10, 16 in "../rust/rc2.json", 16 in "../rust/rc3.json", 158 in "../rust/rc4.json" leaving 38
-- `drop_in_place::<Rc<RefCell<T>>>`, with `Rc::drop`, `Rc::drop_slow` and the drop of the
-- `RefCell<T>`, without `drop_in_place::<T>`.
minirust_generic_library DropRc from "../rust/rc.json" fn 38
  also 67, 89, 39 in "../rust/rc2.json", 60 in "../rust/rc2.json", 81 in "../rust/rc2.json", 47 in "../rust/rc3.json",
    70 in "../rust/rc4.json"
  uses RcInner, RcStrong, RcDecStrong, WeakDrop leaving 91

end MiniRust.Library
