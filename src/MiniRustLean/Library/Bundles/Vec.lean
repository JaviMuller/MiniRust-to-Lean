import MiniRustLean.Library.Bundles.Basic

/-!
# The bundles of `Vec<T>`, for every element type `T`

The methods of `Vec<T>` that VerificationGym's translations call, generic in the element
(`minirust_generic_library`; `Library/Bundles/Rc.lean` explains the kinds of bundles), from `rust/vec3.rs`,
with the elements `i64`, `u16` and `Option<usize>`. What differs between them are the element's type, its
size and its alignment, and they are the parameters of the bundles; `new` depends on the alignment only.

`DropVec` (`drop_in_place::<Vec<T>>`) leaves out `drop_in_place::<[T]>`, the drop of the elements:
nothing for the elements that own nothing (`DropSliceNop`), a loop for the others.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library

-- `Vec::<T>::new()`.
minirust_generic_library VecNew from "../rust/vec3.json" fn 7 also 27, 47
-- `Vec::<T>::len(&self)`.
minirust_generic_library VecLen from "../rust/vec3.json" fn 17 also 37, 57
-- `Vec::<T>::is_empty(&self)`.
minirust_generic_library VecIsEmpty from "../rust/vec3.json" fn 20 also 40, 60 uses VecLen
-- `RawVec::<T>::ptr(&self)`: the buffer's pointer.
minirust_generic_library RawVecPtr from "../rust/vec3.json" fn 223 also 248, 268
-- `Vec::<T>::as_ptr(&self)`.
minirust_generic_library VecAsPtr from "../rust/vec3.json" fn 108 also 138, 167 uses RawVecPtr
-- `Vec::<T>::as_mut_ptr(&mut self)`.
minirust_generic_library VecAsMutPtr from "../rust/vec3.json" fn 100 also 132, 161 uses RawVecPtr
-- `<Vec<T> as Deref>::deref(&self)`: the slice.
minirust_generic_library VecDeref from "../rust/vec3.json" fn 21 also 41, 61 uses VecAsPtr
-- `<Vec<T> as DerefMut>::deref_mut(&mut self)`.
minirust_generic_library VecDerefMut from "../rust/vec3.json" fn 23 also 43, 63 uses VecAsMutPtr
-- `<Vec<T> as Index<usize>>::index(&self, i)`.
minirust_generic_library VecIndex from "../rust/vec3.json" fn 9 also 29, 49 uses VecDeref
-- `<Vec<T> as IndexMut<usize>>::index_mut(&mut self, i)`.
minirust_generic_library VecIndexMut from "../rust/vec3.json" fn 10 also 30, 50 uses VecDerefMut
-- `<&Vec<T> as IntoIterator>::into_iter(self)`: the slice's iterator.
minirust_generic_library VecIntoIter from "../rust/vec3.json" fn 18 also 38, 58 uses VecDeref

/-! ## The drop -/

-- `<usize>::unchecked_mul(self, rhs)`.
minirust_library UncheckedMul from "../rust/vec3.json" fn 480
-- `Layout::from_size_align_unchecked(size, align)`.
minirust_library LayoutFromSizeAlign from "../rust/vec3.json" fn 481
-- `RawVecInner::current_memory(&self, elem_layout)`: the buffer and its layout.
minirust_library CurrentMemory from "../rust/vec3.json" fn 398 uses UncheckedMul, LayoutFromSizeAlign
-- `RawVecInner::deallocate(&mut self, elem_layout)`.
minirust_library RawVecDealloc from "../rust/vec3.json" fn 326 uses CurrentMemory, GlobalDeallocate
-- `drop_in_place::<Vec<T>>`, without `drop_in_place::<[T]>`.
minirust_generic_library DropVec from "../rust/vec3.json" fn 26 also 46, 66 uses VecAsMutPtr, RawVecDealloc
  leaving 103
-- `drop_in_place::<[T]>` of elements without a drop.
minirust_generic_library DropSliceNop from "../rust/vec3.json" fn 103 also 135, 164

end MiniRust.Library
