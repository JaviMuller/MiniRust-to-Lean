import MiniRustStd.Bundles.Basic
import MiniRustStd.Bundles.Memory
import MiniRustStd.Bundles.Slice
import MiniRustStd.Bundles.Vec
import MiniRustStd.Bundles.VecGrow

/-!
# Bundles: the other functions of `Vec<T>`

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library TakeEnumNext from "../rust/vec11.json" fn 279 also 294, 314, 336 uses SliceIterNext

minirust_generic_library ConvertToVecD from "../rust/vec11.json" fn 184 also 188, 196, 208 uses VecWithCapacityIn, SpareCapacity, SliceIter, TakeEnumNext, MaybeUninitWrite, SetLen leaving 281, 284, 21

minirust_generic_library ToVecInD from "../rust/vec11.json" fn 105 also 110, 116, 124 uses ConvertToVecD

minirust_generic_library SliceToVecD from "../rust/vec11.json" fn 50 also 53, 58, 65 uses ToVecInD

minirust_generic_library VecCloneD from "../rust/vec11.json" fn 51 also 54, 59, 66 uses VecDeref, ToVecInD

-- `Vec::<T>::extend_with(&mut self, n, value)`, without `<T as Clone>::clone`.
minirust_generic_library ExtendWith from "../rust/vec2.json" fn 76 also 80, 84, 88
  uses VecReserve, VecAsMutPtr, VecLen, PtrWrite, RangeNext leaving 155

-- `Box::<[T]>::into_raw_with_allocator(b)`.
minirust_generic_library BoxIntoRaw from "../rust/vec3.json" fn 281 also 287, 293

-- `Vec::<T>::from_raw_parts_in(ptr, length, capacity, alloc)`.
minirust_generic_library VecFromRawPartsIn from "../rust/vec3.json" fn 282 also 288, 294

-- `<[T]>::into_vec(b)`.
minirust_generic_library IntoVec from "../rust/vec3.json" fn 186 also 194, 201 uses BoxIntoRaw, VecFromRawPartsIn

-- `box_assume_init_into_vec_unsafe::<T, N>(b)`: the `Vec` of the `N` elements in the box `b` (`vec![a, ..]`).
minirust_generic_library BoxIntoVec from "../rust/vec3.json" fn 68 also 70, 72, 77, 79, 81, 86, 88, 90 uses IntoVec

-- `<[T]>::into_vec(b)`.
minirust_generic_library IntoVecD from "../rust/vec11.json" fn 48 also 83, 94, 113, 121 uses BoxIntoRaw, VecFromRawPartsIn leaving 102

-- `box_assume_init_into_vec_unsafe::<T, N>(b)`: the `Vec` of the `N` elements in the box `b` (`vec![a, ..]`).
minirust_generic_library BoxIntoVecD from "../rust/vec11.json" fn 11 also 23, 25, 29, 31, 33, 40, 42, 44, 56, 63 uses IntoVecD

-- `RawVecInner::try_allocate_in(n, init, alloc, elem_layout)`, for `AllocInit::Zeroed`.
minirust_library TryAllocateInZ from "../rust/vec2.json" fn 230 uses LayoutArray, GlobalAllocateZ

-- `RawVecInner::with_capacity_zeroed_in(n, alloc, elem_layout)`.
minirust_library WithCapacityZeroedInner from "../rust/vec2.json" fn 150 uses TryAllocateInZ

-- `<T as SpecFromElem>::from_elem(elem, n, alloc)` (`vec![elem; n]`); `<T as IsZero>::is_zero` is left out.
minirust_generic_library FromElem from "../rust/vec2.json" fn 32 also 33, 34, 35 uses WithCapacityZeroedInner, VecWithCapacityIn, ExtendWith leaving 73

-- `<Vec<T> as Index<Range<usize>>>::index`.
minirust_generic_library VecIndexRange from "../rust/vec5.json" fn 52 also 77, 102 uses VecDeref, SliceIndexRange

-- `<Vec<T> as IndexMut<Range<usize>>>::index_mut`.
minirust_generic_library VecIndexMutRange from "../rust/vec5.json" fn 55 also 80, 105 uses VecDerefMut, SliceIndexMutRange

-- `<Vec<T> as Index<RangeFrom<usize>>>::index`.
minirust_generic_library VecIndexRangeFrom from "../rust/vec5.json" fn 54 also 79, 104 uses VecDeref, SliceIndexRangeFrom

-- `<Vec<T> as IndexMut<RangeFrom<usize>>>::index_mut`.
minirust_generic_library VecIndexMutRangeFrom from "../rust/vec5.json" fn 57 also 82, 107 uses VecDerefMut, SliceIndexMutRangeFrom

-- `<Vec<T> as Index<RangeTo<usize>>>::index`.
minirust_generic_library VecIndexRangeTo from "../rust/vec5.json" fn 53 also 78, 103 uses VecDeref, SliceIndexRangeTo

-- `<Vec<T> as IndexMut<RangeTo<usize>>>::index_mut`.
minirust_generic_library VecIndexMutRangeTo from "../rust/vec5.json" fn 56 also 81, 106 uses VecDerefMut, SliceIndexMutRangeTo

-- `Vec::<T>::insert_mut(&mut self, index, element)`.
minirust_generic_library VecInsertMut from "../rust/vec3.json" fn 98 also 130, 159 uses VecLen, RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrCopy, PtrWrite, SetLen leaving 213

-- `Vec::<T>::insert(&mut self, index, element)`.
minirust_generic_library VecInsert from "../rust/vec3.json" fn 11 also 31, 51 uses VecInsertMut

-- `Vec::<T>::insert_mut(&mut self, index, element)`.
minirust_generic_library VecInsertMut1 from "../rust/vec8.json" fn 31 also 38, 44, 50 uses VecLen, RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrCopy1, PtrWrite, SetLen leaving 60

-- `Vec::<T>::insert(&mut self, index, element)`.
minirust_generic_library VecInsert1 from "../rust/vec8.json" fn 7 also 13, 19, 25 uses VecInsertMut1

-- `Vec::<T>::insert_mut(&mut self, index, element)`.
minirust_generic_library VecInsertMutD from "../rust/vec9.json" fn 55 also 65, 72, 78 uses VecLen, RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrCopy, PtrWrite, SetLen leaving 106, 14

-- `Vec::<T>::insert(&mut self, index, element)`.
minirust_generic_library VecInsertD from "../rust/vec9.json" fn 17 also 24, 31, 37 uses VecInsertMutD

-- `Vec::<T>::pop(&mut self)`.
minirust_generic_library VecPop from "../rust/vec7.json" fn 17 also 24, 31, 38, 45, 52, 59, 65 uses VecLen

-- `Vec::<T>::try_remove(&mut self, index)`.
minirust_generic_library VecTryRemove from "../rust/vec7.json" fn 72 also 84, 114, 134 uses VecLen, VecAsMutPtr, MutPtrAdd, PtrCopy, SetLen

-- `Vec::<T>::remove(&mut self, index)`.
minirust_generic_library VecRemove from "../rust/vec7.json" fn 16 also 23, 44, 58 uses VecTryRemove, VecLen leaving 73

-- `Vec::<T>::try_remove(&mut self, index)`.
minirust_generic_library VecTryRemove1 from "../rust/vec8.json" fn 32 also 39, 45, 51 uses VecLen, VecAsMutPtr, MutPtrAdd, PtrCopy1, SetLen

-- `Vec::<T>::remove(&mut self, index)`.
minirust_generic_library VecRemove1 from "../rust/vec8.json" fn 8 also 14, 20, 26 uses VecTryRemove1, VecLen leaving 33

-- `Vec::<T>::try_remove(&mut self, index)`.
minirust_generic_library VecTryRemoveD from "../rust/vec9.json" fn 56 also 66, 73, 79, 86 uses VecLen, VecAsMutPtr, MutPtrAdd, PtrCopy, SetLen leaving 14

-- `Vec::<T>::remove(&mut self, index)`.
minirust_generic_library VecRemoveD from "../rust/vec9.json" fn 18 also 25, 32, 38, 47 uses VecTryRemoveD, VecLen leaving 57

-- `Vec::<T>::truncate(&mut self, len)`.
minirust_generic_library VecTruncate from "../rust/vec3.json" fn 13 also 33, 53 uses VecAsMutPtr, MutPtrAdd, DropSliceNop

-- `Vec::<T>::resize(&mut self, new_len, value)`; `T::clone` stays a parameter.
minirust_generic_library VecResize from "../rust/vec3.json" fn 12 also 32, 52 uses VecLen, VecTruncate, ExtendWith

-- `<T as IsZero>::is_zero(&self)`: of an integer type, `bool`, `char`, an `Option` of an integer type.
minirust_generic_library IsZeroInt from "../rust/vec6.json" fn 71 also 79, 87, 95, 103, 111

minirust_library IsZeroBool from "../rust/vec6.json" fn 119

minirust_library IsZeroChar from "../rust/vec6.json" fn 127

minirust_generic_library IsZeroOptInt from "../rust/vec6.json" fn 135 also 143

-- `<T as Clone>::clone(&self)`: of a scalar type (a copy), an `Option` of an integer type.
minirust_generic_library ScalarClone from "../rust/vec6.json" fn 159 also 170, 178, 186, 194, 202, 210, 218

minirust_generic_library OptIntClone from "../rust/vec6.json" fn 226 also 234

-- `<T as ConvertVec>::to_vec(s, alloc)` for `T: Copy`: a new `Vec` of capacity `s.len()`, the slice copied into it.
minirust_generic_library ConvertToVec from "../rust/vec3.json" fn 285 also 291, 297 uses VecWithCapacityIn, SliceAsPtr,
  VecAsMutPtr, CopyToNonoverlapping, SetLen

-- `<[T]>::to_vec_in(&self, alloc)`.
minirust_generic_library ToVecIn from "../rust/vec3.json" fn 190 also 198, 205 uses ConvertToVec

-- `<[T]>::to_vec(&self)`.
minirust_generic_library SliceToVec from "../rust/vec3.json" fn 74 also 83, 92 uses ToVecIn

-- `<Vec<T> as Clone>::clone(&self)`.
minirust_generic_library VecClone from "../rust/vec3.json" fn 75 also 84, 93 uses VecDeref, ToVecIn

-- `<T as ConvertVec>::to_vec(s, alloc)` for `T: Copy`: a new `Vec` of capacity `s.len()`, the slice copied into it.
minirust_generic_library ConvertToVec1 from "../rust/vec10.json" fn 100 also 74, 87, 113 uses VecWithCapacityIn, SliceAsPtr,
  VecAsMutPtr, CopyToNonoverlapping1, SetLen

-- `<[T]>::to_vec_in(&self, alloc)`.
minirust_generic_library ToVecIn1 from "../rust/vec10.json" fn 54 also 37, 46, 62 uses ConvertToVec1

-- `<[T]>::to_vec(&self)`.
minirust_generic_library SliceToVec1 from "../rust/vec10.json" fn 22 also 8, 15, 29 uses ToVecIn1

-- `<Vec<T> as Clone>::clone(&self)`.
minirust_generic_library VecClone1 from "../rust/vec10.json" fn 23 also 9, 16, 30 uses VecDeref, ToVecIn1

end MiniRust.Library
