import MiniRustTools.Bundles.Command
import MiniRustEntry.Layout.ListTree
import MiniRustTools.Types.Field
import MiniRustTools.Calls.Lookup
import MiniRustTools.Calls.Basic

/-!
# The library bundles

Each bundle is a library function that VerificationGym's translations call, with everything it
calls (`minirust_library`, `MiniRustTools/Bundles/Command.lean`), taken from `rust/lib.rs`
(`rust/lib.json`, `rust/lib.names`: `scripts/minimize.sh --minimize-dump=json` with
`MINIMIZE_FN_NAMES`). A library function has the same body in every program, so these bundles,
and the summaries proved about them (`MiniRustStd/*.lean`), hold in every program that contains
them (`minirust_library_in` proves it for a given program). Every summary module imports this
file, and through it the proof layer the summaries share: `MiniRustTools/Types/Field.lean` (a field of a stored
value, its simp sets) and `MiniRustTools/Calls/Lookup.lean` (`minirust_lookup`).

**Lake does not track the `.json`
files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `std::alloc::alloc(layout)`: the heap allocation (`__rust_alloc`).
minirust_library AllocAlloc from "../rust/lib.json" fn 139
-- `__rust_alloc_zeroed(size, align)`: the heap allocation, then a loop zeroing every byte.
minirust_library RustAllocZeroed from "../rust/lib.json" fn 182
-- `std::alloc::alloc_zeroed(layout)`: `__rust_alloc_zeroed(layout.size(), layout.align())`.
minirust_library AllocZeroed from "../rust/lib.json" fn 138 uses RustAllocZeroed
-- `NonNull::<u8>::new(ptr)`.
minirust_library NonNullNew from "../rust/lib.json" fn 140
-- `NonNull::<[u8]>::slice_from_raw_parts(data, len)`.
minirust_library SliceFromRaw from "../rust/lib.json" fn 137
-- `Global::alloc_impl_runtime(layout, zeroed)`: `alloc` (or `alloc_zeroed`), then the result as
-- `Result<NonNull<[u8]>, AllocError>`.
minirust_library AllocImplRuntime from "../rust/lib.json" fn 111 uses AllocAlloc, AllocZeroed,
  NonNullNew, SliceFromRaw
-- `<Global as Allocator>::allocate(layout)`: the heap allocation of `Box` and `Vec`.
minirust_library GlobalAllocate from "../rust/lib.json" fn 49 uses AllocImplRuntime
-- `<Global as Allocator>::allocate_zeroed(layout)`: `vec![0; n]`'s allocation.
minirust_library GlobalAllocateZ from "../rust/lib.json" fn 170 uses AllocImplRuntime
-- `std::boxed::box_new_uninit(layout) -> *mut u8`: allocates through `Global::allocate`.
minirust_library BoxNewUninit from "../rust/lib.json" fn 29 uses GlobalAllocate
-- `<Global as Allocator>::deallocate(ptr, layout)`.
minirust_library GlobalDeallocate from "../rust/lib.json" fn 57
-- `<Range<usize> as Iterator>::next`.
minirust_library RangeNext from "../rust/lib.json" fn 20
end MiniRust.Library
