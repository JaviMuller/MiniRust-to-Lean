import MiniRustStd.Bundles.Slice
import MiniRustStd.Bundles.VecGrow
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Calls.IntVar
import MiniRustTools.Calls.Memory
import MiniRustTools.Closures.RefCall
import MiniRustTools.Types.Append
import MiniRustTools.Types.DecodeFields

/-!
# The functions of `v.extend(w)` for a `Vec` and of `v.extend_from_slice(s)`

Both end in `Vec::append_elements`. The reference program is `rust/ext.rs`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `Vec::<T>::append_elements(&mut self, other: *const [T])`
minirust_generic_library AppendElements from "../rust/ext.json" fn 108 also 126, 144 uses VecReserve, VecLen, VecAsMutPtr, MutPtrAdd, CopyNonoverlapping
-- `slice::from_raw_parts(p, n)`, `NonNull::<T>::offset_from_unsigned`, `RawVec::<T>::from_nonnull_in`
minirust_generic_library FromRawParts from "../rust/ext.json" fn 186 also 209, 232
minirust_generic_library OffsetFrom from "../rust/ext.json" fn 338 also 341, 344
minirust_generic_library RawVecFromNonNull from "../rust/ext.json" fn 297 also 315, 333
-- `<Vec<T> as IntoIterator>::into_iter`, `vec::IntoIter::<T>::{size_hint, len, as_slice, forget_remaining_elements_and_dealloc}`
minirust_generic_library VecIntoIterOwned from "../rust/ext.json" fn 54 also 60, 66 uses VecLen
minirust_generic_library IntoIterSizeHint from "../rust/ext.json" fn 284 also 308, 326 uses OffsetFrom
minirust_generic_library IntoIterLen from "../rust/ext.json" fn 185 also 208, 231 uses IntoIterSizeHint leaving 286
minirust_generic_library IntoIterAsSlice from "../rust/ext.json" fn 107 also 125, 143 uses IntoIterLen, FromRawParts
minirust_generic_library IntoIterForget from "../rust/ext.json" fn 109 also 127, 145 uses RawVecFromNonNull, RawVecDealloc
-- `<Vec<T> as SpecExtend<T, IntoIter<T>>>::spec_extend`, `<Vec<T> as Extend<T>>::extend::<Vec<T>>`
minirust_generic_library SpecExtendVec from "../rust/ext.json" fn 55 also 61, 67 uses AppendElements, IntoIterAsSlice, IntoIterForget
minirust_generic_library ExtendVec from "../rust/ext.json" fn 29 also 33, 37 uses VecIntoIterOwned, SpecExtendVec
-- `slice::Iter::<T>::as_slice`, `<Vec<T> as SpecExtend<&T, slice::Iter<T>>>::spec_extend`, `Vec::<T>::extend_from_slice`
minirust_generic_library SliceIterAsSlice from "../rust/ext.json" fn 148 also 150, 152 uses OffsetFrom, FromRawParts
minirust_generic_library SpecExtendSlice from "../rust/ext.json" fn 69 also 71, 73 uses AppendElements, SliceIterAsSlice
minirust_generic_library ExtendFromSlice from "../rust/ext.json" fn 38 also 39, 40 uses SliceIter, SpecExtendSlice

end MiniRust.Library
