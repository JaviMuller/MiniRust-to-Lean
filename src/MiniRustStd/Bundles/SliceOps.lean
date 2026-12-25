import MiniRustStd.Bundles.Memory
import MiniRustStd.Bundles.Slice
import MiniRustStd.Bundles.VecGrow

/-!
# Bundles: the functions of slices that move or compare elements

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `core::intrinsics::compare_bytes(a, b, n)`.
minirust_library CompareBytes from "../rust/slice2.json" fn 208

-- `<[T]>::as_mut_ptr(&mut self)`.
minirust_generic_library SliceAsMutPtr from "../rust/vec5.json" fn 237 also 270, 300

-- `<[T]>::copy_from_slice(&mut self, src)` and its body.
minirust_generic_library CopyFromSliceImpl from "../rust/vec5.json" fn 146 also 171, 196 uses SliceLen, SliceAsPtr, SliceAsMutPtr, CopyNonoverlapping leaving 247

minirust_generic_library CopyFromSlice from "../rust/vec5.json" fn 50 also 75, 100 uses CopyFromSliceImpl

-- `<[T] as PartialEq>::eq(&self, other)`, `T` an integer or `char`.
minirust_generic_library SliceEq from "../rust/slice2.json" fn 68 also 69, 70 uses CompareBytes

-- `<[T]>::get::<usize>(&self, i)`.
minirust_generic_library SliceGet from "../rust/vec5.json" fn 58 also 83, 108

-- `<slice::Iter<T> as Iterator>::position::<F>(&mut self, p)`.
minirust_generic_library SlicePosition from "../rust/position.json" fn 5 also 8, 10, 12 uses SliceIterNext leaving 17

-- `<[T]>::split_at_mut(&mut self, mid)`.
minirust_generic_library SplitAtMut from "../rust/vec5.json" fn 242 also 274, 304

-- `<[T]>::reverse`'s loop over the two halves.
minirust_generic_library RevSwap from "../rust/vec5.json" fn 139 also 164, 189 uses SplitAtMut, MemSwap

-- `<[T]>::as_mut_ptr_range(&mut self)`.
minirust_generic_library SliceAsMutPtrRange from "../rust/vec5.json" fn 136 also 161, 186

-- `slice::from_raw_parts_mut(p, n)`.
minirust_generic_library FromRawPartsMut from "../rust/vec5.json" fn 137 also 162, 187

-- `<*mut T>::sub(self, n)`.
minirust_generic_library MutPtrSub from "../rust/vec5.json" fn 138 also 163, 188

-- `<[T]>::reverse(&mut self)`.
minirust_generic_library SliceReverse from "../rust/vec5.json" fn 43 also 68, 93 uses SliceAsMutPtrRange, FromRawPartsMut, MutPtrSub, RevSwap

-- `<[T]>::split_first(&self)`.
minirust_generic_library SliceSplitFirst from "../rust/slice2.json" fn 10 also 17, 23

-- `Option::<(&T, &[T])>::unwrap(self)`.
minirust_generic_library OptSplitUnwrap from "../rust/slice2.json" fn 11 also 18, 24

-- `ptr::swap::<T>(x, y)`.
minirust_generic_library PtrSwap from "../rust/vec5.json" fn 135 also 160, 185 uses CopyNonoverlapping, PtrCopy

-- `<[T]>::swap(&mut self, a, b)`.
minirust_generic_library SliceSwap from "../rust/vec5.json" fn 42 also 67, 92 uses PtrSwap

end MiniRust.Library
