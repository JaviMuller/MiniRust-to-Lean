import MiniRustStd.Bundles.Basic

/-!
# Bundles: copies, swaps, `Box::<[T; N]>::new_uninit` and the growth of an allocation

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `usize::checked_add(self, rhs)`.
minirust_library CheckedAdd from "../rust/lib.json" fn 154

-- `std::cmp::max::<usize>(v1, v2)`.
minirust_library CmpMax from "../rust/lib.json" fn 158

-- `raw_vec::min_non_zero_cap(size)`.
minirust_library MinNonZeroCap from "../rust/lib.json" fn 159

-- `usize::checked_mul(self, rhs)`.
minirust_library CheckedMul from "../rust/lib.json" fn 220

-- `Layout::from_size_alignment(size, align)`.
minirust_library FromSizeAlignment from "../rust/lib.json" fn 221

-- `Layout::repeat_packed(&self, n)`.
minirust_library RepeatPacked from "../rust/lib.json" fn 204 uses CheckedMul, FromSizeAlignment

-- `alloc::raw_vec::layout_array(cap, elem_layout)`.
minirust_library LayoutArray from "../rust/lib.json" fn 168 uses RepeatPacked

-- `Layout::align(&self)`.
minirust_library LayoutAlign from "../rust/lib.json" fn 112

-- `__rust_realloc(ptr, old_size, align, new_size)` (patch 11).
minirust_library RustRealloc from "../rust/lib.json" fn 238

-- `realloc_nonnull(ptr, layout, new_size)`.
minirust_library ReallocNonnull from "../rust/lib.json" fn 232 uses RustRealloc

-- `Global::grow_impl_runtime(&self, ptr, old_layout, new_layout, zeroed)`.
minirust_library GrowImplRuntime from "../rust/lib.json" fn 227 uses ReallocNonnull, NonNullNew, SliceFromRaw

-- `<Global as Allocator>::grow` (with `Global::grow_impl`, fn 217, inline).
minirust_library GlobalGrow from "../rust/lib.json" fn 198 uses GrowImplRuntime

-- `copy_nonoverlapping::<T>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_generic_library CopyShim from "../rust/vec3.json" fn 505 also 509, 513

-- `ptr::copy_nonoverlapping::<T>(src, dst, count)`: the precondition check (skipped), then the shim.
minirust_generic_library CopyNonoverlapping from "../rust/vec3.json" fn 418 also 427, 436 uses CopyShim

-- `Box::<[T; N]>::new_uninit()`.
minirust_generic_library BoxNewUninitT from "../rust/vec3.json" fn 67 also 69, 71, 76, 78, 80, 85, 87, 89 uses BoxNewUninit

-- `copy_nonoverlapping::<T>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_generic_library CopyShim1 from "../rust/vec10.json" fn 213 also 223, 227, 231

-- `ptr::copy_nonoverlapping::<T>(src, dst, count)`: the precondition check (skipped), then the shim.
minirust_generic_library CopyNonoverlapping1 from "../rust/vec10.json" fn 172 also 180, 185, 190 uses CopyShim1

-- `<*const T>::copy_to_nonoverlapping(self, dest, count)`, with `ptr::copy_nonoverlapping::<T>`.
minirust_generic_library CopyToNonoverlapping1 from "../rust/vec10.json" fn 128 also 140, 150, 160 uses CopyNonoverlapping1

minirust_generic_library MaybeUninitWrite from "../rust/vec11.json" fn 282 also 297, 317, 339

minirust_generic_library MemSwap from "../rust/swap.json" fn 2 also 4, 5, 7, 9

-- `ptr::copy::<T>`'s shim (`minimize`, patch 12): a byte loop, upwards or downwards.
minirust_generic_library CopyOverlap from "../rust/vec3.json" fn 307 also 330, 341

-- `ptr::copy::<T>(src, dst, count)`.
minirust_generic_library PtrCopy from "../rust/vec3.json" fn 214 also 244, 264 uses CopyOverlap

-- `ptr::copy::<T>`'s shim (`minimize`, patch 12): a byte loop, upwards or downwards.
minirust_generic_library CopyOverlap1 from "../rust/vec7.json" fn 281 also 287, 299

-- `ptr::copy::<T>(src, dst, count)`.
minirust_generic_library PtrCopy1 from "../rust/vec7.json" fn 187 also 199, 223 uses CopyOverlap1

-- `copy_nonoverlapping::<i64>`'s body (`minimize`'s shim, patch 12): a byte loop.
minirust_library CopyI64 from "../rust/vec2.json" fn 337

-- `<*const T>::copy_to_nonoverlapping(self, dest, count)`, with `ptr::copy_nonoverlapping::<T>`.
minirust_generic_library CopyToNonoverlapping from "../rust/vec3.json" fn 362 also 370, 377 uses CopyNonoverlapping

end MiniRust.Library
