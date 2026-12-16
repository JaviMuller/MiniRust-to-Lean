import MiniRustLean.Frontend.Function
import MiniRustLean.Proof.Heap
import MiniRustLean.Proof.Field
import MiniRustLean.Proof.Lookup
import MiniRustLean.Proof.Drop

/-!
# The library bundles (plan C4)

Each bundle is a library function that VerificationGym's translations call, with everything it
calls (`minirust_library`, `Frontend/Function.lean`), taken from `rust/lib.rs`
(`rust/lib.json`, `rust/lib.names`: `scripts/minimize.sh --minimize-dump=json` with
`MINIMIZE_FN_NAMES`). A library function has the same body in every program, so these bundles,
and the summaries proved about them (`Library/*.lean`), hold in every program that contains
them (`minirust_library_in` proves it for a given program). Every summary module imports this
file, and through it the proof layer the summaries share: `Proof/Field.lean` (a field of a stored
value, its simp sets) and `Proof/Lookup.lean` (`minirust_lookup`).

`Node` is `struct Node { val: i64, next: Option<Box<Node>> }` and `Tree` is
`struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }`, the two most
common layouts of the translations (`ListAt`, `TreeAt`). **Lake does not track the `.json`
files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `std::alloc::alloc(layout)`: the heap allocation (`__rust_alloc`).
minirust_library AllocAlloc from "rust/lib.json" fn 139
-- `__rust_alloc_zeroed(size, align)`: the heap allocation, then a loop zeroing every byte.
minirust_library RustAllocZeroed from "rust/lib.json" fn 182
-- `std::alloc::alloc_zeroed(layout)`: `__rust_alloc_zeroed(layout.size(), layout.align())`.
minirust_library AllocZeroed from "rust/lib.json" fn 138 uses RustAllocZeroed
-- `NonNull::<u8>::new(ptr)`.
minirust_library NonNullNew from "rust/lib.json" fn 140
-- `NonNull::<[u8]>::slice_from_raw_parts(data, len)`.
minirust_library SliceFromRaw from "rust/lib.json" fn 137
-- `Global::alloc_impl_runtime(layout, zeroed)`: `alloc` (or `alloc_zeroed`), then the result as
-- `Result<NonNull<[u8]>, AllocError>`.
minirust_library AllocImplRuntime from "rust/lib.json" fn 111 uses AllocAlloc, AllocZeroed,
  NonNullNew, SliceFromRaw
-- `<Global as Allocator>::allocate(layout)`: the heap allocation of `Box` and `Vec`.
minirust_library GlobalAllocate from "rust/lib.json" fn 49 uses AllocImplRuntime
-- `<Global as Allocator>::allocate_zeroed(layout)`: `vec![0; n]`'s allocation.
minirust_library GlobalAllocateZ from "rust/lib.json" fn 170 uses AllocImplRuntime
-- `std::boxed::box_new_uninit(layout) -> *mut u8`: allocates through `Global::allocate`.
minirust_library BoxNewUninit from "rust/lib.json" fn 29 uses GlobalAllocate
-- `Box::<Node>::new(x)`: `box_new_uninit`, then the store of `x`.
minirust_library BoxNewNode from "rust/lib.json" fn 4 uses BoxNewUninit
-- `<Global as Allocator>::deallocate(ptr, layout)`.
minirust_library GlobalDeallocate from "rust/lib.json" fn 57
-- `<Range<usize> as Iterator>::next`.
minirust_library RangeNext from "rust/lib.json" fn 20
-- `Option::<Box<Node>>::take`.
minirust_library OptionTakeNode from "rust/lib.json" fn 11

-- `Option::<Box<Node>>::is_some(&self)`.
minirust_library OptionIsSomeNode from "rust/lib.json" fn 5
-- `Option::<Box<Node>>::is_none(&self)`.
minirust_library OptionIsNoneNode from "rust/lib.json" fn 6
-- `Option::<Box<Node>>::as_ref(&self)`.
minirust_library OptionAsRefNode from "rust/lib.json" fn 7
-- `Option::<&Box<Node>>::unwrap(self)`.
minirust_library OptionUnwrapRefNode from "rust/lib.json" fn 8
-- `Option::<Box<Node>>::as_mut(&mut self)`.
minirust_library OptionAsMutNode from "rust/lib.json" fn 9
-- `Option::<&mut Box<Node>>::unwrap(self)`.
minirust_library OptionUnwrapMutNode from "rust/lib.json" fn 10
-- `Option::<Box<Node>>::unwrap(self)`.
minirust_library OptionUnwrapNode from "rust/lib.json" fn 12

end MiniRust.Library
