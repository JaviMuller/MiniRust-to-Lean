import MiniRustStd.Bundles.Rc
import MiniRustStd.Bundles.Basic

/-!
# The bundles of `Weak`'s functions and the small `Rc<RefCell<_>>` ones

`Rc::downgrade`, `Weak::upgrade`, `Weak::clone`, `Option<Weak<_>>`'s helpers, `Option::map` over
`Rc::downgrade` and `Option::and_then` over `Weak::upgrade`, `RefMut`'s shared `deref` and
`mem::drop` of a `RefMut` or an `Rc`, as `MiniRustStd/Bundles/Rc.lean` (which explains the two kinds of
bundles: independent of the payload, generic in it). Sources: `rust/rc.rs`, `rc2.rs`, `rc3.rs`, and
`rust/rc4.rs` for what those do not call.

`Option::<&Weak<_>>::unwrap` has the body of `Option::<&Rc<_>>::unwrap`: the bundle
`OptRcUnwrapRef` and its summary (`MiniRustStd/Rc/Option.lean`) serve both.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

/-! ## Independent of the payload -/

minirust_generic_library WeakInnerO from "../rust/rc.json" fn 130
  also 175 in "../rust/rc2.json", 160 in "../rust/rc3.json", 184 in "../rust/rc3.json"

minirust_generic_library WeakDropOwned from "../rust/rc.json" fn 62
  also 105 in "../rust/rc2.json", 42 in "../rust/rc3.json", 71 in "../rust/rc3.json"
  uses WeakInnerO, WeakDecWeak, WeakWeak, LayoutForValueRc, GlobalDeallocate

minirust_generic_library OptWeakDrop from "../rust/rc.json" fn 53
  also 96 in "../rust/rc2.json", 33 in "../rust/rc3.json", 62 in "../rust/rc3.json", 91 in "../rust/rc3.json",
    120 in "../rust/rc3.json"
  uses WeakDropOwned

-- `<WeakInner<'_> as RcInnerPtr>::strong(&self)`: the strong count.
minirust_library WeakStrong from "../rust/rc.json" fn 132
-- `<WeakInner<'_> as RcInnerPtr>::inc_strong(&self)`: the strong count plus one.
minirust_library WeakIncStrong from "../rust/rc.json" fn 134 uses WeakStrong
-- `<WeakInner<'_> as RcInnerPtr>::inc_weak(&self)`: the weak count plus one.
minirust_library WeakIncWeak from "../rust/rc.json" fn 197 uses WeakWeak
-- `Option::<Weak<_>>::as_ref(&self)`.
minirust_library OptWeakAsRef from "../rust/rc.json" fn 65
-- `Option::<Weak<_>>::unwrap(self)`.
minirust_library OptWeakUnwrap from "../rust/rc.json" fn 59
-- `mem::drop::<Rc<_>>(x)`, without the drop glue it calls (`leaving`): its summaries
-- (`MiniRustStd/Rc/MemDrop.lean`) take the glue's bundle, which depends on the payload's shape.
minirust_generic_library RcMemDrop from "../rust/rc4.json" fn 29 leaving 33

/-! ## Generic in the payload -/

-- `<RcInner<RefCell<T>> as RcInnerPtr>::inc_weak(&self)`: the weak count plus one.
minirust_generic_library RcIncWeak from "../rust/rc.json" fn 122
  also 167 in "../rust/rc2.json", 148 in "../rust/rc3.json", 176 in "../rust/rc3.json"
-- `Rc::<RefCell<T>>::downgrade(&self)`.
minirust_generic_library RcDowngrade from "../rust/rc.json" fn 49
  also 92 in "../rust/rc2.json", 29 in "../rust/rc3.json", 58 in "../rust/rc3.json"
  uses RcInner, RcIncWeak
-- `Weak::<RefCell<T>>::upgrade(&self)`.
minirust_generic_library WeakUpgrade from "../rust/rc.json" fn 60
  also 103 in "../rust/rc2.json", 40 in "../rust/rc3.json", 69 in "../rust/rc3.json"
  uses WeakInnerO, WeakStrong, WeakIncStrong
-- `<Weak<RefCell<T>> as Clone>::clone(&self)`.
minirust_generic_library WeakClone from "../rust/rc.json" fn 129
  also 174 in "../rust/rc2.json", 158 in "../rust/rc3.json", 183 in "../rust/rc3.json"
  uses WeakInnerO, WeakIncWeak
-- `<Option<Weak<RefCell<T>>> as Clone>::clone(&self)`.
minirust_generic_library OptWeakClone from "../rust/rc.json" fn 57
  also 100 in "../rust/rc2.json", 37 in "../rust/rc3.json", 66 in "../rust/rc3.json"
  uses WeakClone
-- `Option::<&Rc<RefCell<T>>>::map(self, Rc::downgrade)`.
minirust_generic_library OptMapDowngrade from "../rust/rc4.json" fn 21 also 43 uses RcDowngrade
-- `Option::<&Weak<RefCell<T>>>::and_then(self, Weak::upgrade)`.
minirust_generic_library OptAndThenUpgrade from "../rust/rc4.json" fn 23 also 45 uses WeakUpgrade
-- `<RefMut<'_, T> as Deref>::deref(&self)`.
minirust_generic_library RefMutDerefShared from "../rust/rc4.json" fn 27 also 49, 65
-- `mem::drop::<RefMut<'_, T>>(x)`: the end of a mutable borrow, the guard moved in.
minirust_generic_library RefMutMemDrop from "../rust/rc4.json" fn 28 also 50, 67 uses RefMutDrop

end MiniRust.Library
