import MiniRustStd.Bundles.Basic
import MiniRustStd.Bundles.Memory
import MiniRustStd.Bundles.Vec

/-!
# Bundles: how a `Vec<T>` gets its buffer and grows; `push`, `reserve`, `with_capacity`

The bodies that the summaries in `MiniRustStd/` are about, cut out of the programs in `rust/` (`MiniRustTools/Bundles/Command.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `RawVec::<T>::capacity(&self)`.
minirust_generic_library RawVecCapacity from "../rust/vec3.json" fn 208 also 239, 259

-- `RawVecInner::finish_grow(&self, cap, elem_layout)`.
minirust_library FinishGrow from "../rust/lib.json" fn 160 uses LayoutArray, CurrentMemory, LayoutAlign, GlobalGrow,
  GlobalAllocate

-- `RawVecInner::set_ptr_and_cap(&mut self, ptr, cap)`.
minirust_library SetPtrAndCap from "../rust/lib.json" fn 162

-- `RawVecInner::grow_amortized(&mut self, len, additional, elem_layout)`.
minirust_library GrowAmortized from "../rust/lib.json" fn 128 uses CheckedAdd, CmpMax, MinNonZeroCap, FinishGrow, SetPtrAndCap

-- `RawVecInner::reserve(&mut self, len, additional, elem_layout)`.
minirust_library ReserveInner from "../rust/vec2.json" fn 247 uses GrowAmortized

-- `Vec::<T>::reserve(&mut self, additional)`.
minirust_generic_library VecReserve from "../rust/vec2.json" fn 152 also 159, 166, 172 uses ReserveInner

-- `<*mut T>::add(self, n)`.
minirust_generic_library MutPtrAdd from "../rust/vec3.json" fn 101 also 133, 162

-- `ptr::write::<T>(dst, x)`.
minirust_generic_library PtrWrite from "../rust/vec3.json" fn 210 also 241, 261

-- `Vec::<T>::set_len(&mut self, new_len)`.
minirust_generic_library SetLen from "../rust/vec3.json" fn 215 also 245, 265

-- `RawVecInner::try_allocate_in(n, init, alloc, elem_layout)`.
minirust_library TryAllocateIn from "../rust/vec3.json" fn 395 uses LayoutArray, GlobalAllocate

-- `RawVecInner::with_capacity_in(n, alloc, elem_layout)`.
minirust_library WithCapacityInner from "../rust/vec3.json" fn 318 uses TryAllocateIn

-- `Vec::<T>::with_capacity(n)`.
minirust_generic_library VecWithCapacity from "../rust/vec3.json" fn 16 also 36, 56 uses WithCapacityInner

-- `RawVecInner::grow_one(&mut self, elem_layout)`.
minirust_library GrowOneInner from "../rust/lib.json" fn 99 uses GrowAmortized

-- `RawVec::<T>::grow_one(&mut self)`.
minirust_generic_library RawVecGrowOne from "../rust/vec3.json" fn 209 also 240, 260 uses GrowOneInner

-- `Vec::<T>::push_mut(&mut self, x)`.
minirust_generic_library VecPushMut from "../rust/vec3.json" fn 95 also 127, 156
  uses RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrWrite

-- `Vec::<T>::push(&mut self, x)`.
minirust_generic_library VecPush from "../rust/vec3.json" fn 8 also 28, 48 uses VecPushMut

-- `<[T]>::as_ptr(&self)`.
minirust_generic_library SliceAsPtr from "../rust/vec3.json" fn 361 also 369, 376

-- `Vec::<T>::with_capacity_in(n, alloc)`.
minirust_generic_library VecWithCapacityIn from "../rust/vec3.json" fn 111 also 141, 170 uses WithCapacityInner

minirust_generic_library SpareCapacity from "../rust/vec11.json" fn 273 also 288, 308, 330 uses VecAsMutPtr, RawVecCapacity, MutPtrAdd

-- `Vec::<T>::push_mut(&mut self, x)`.
minirust_generic_library VecPushMutD from "../rust/vec9.json" fn 54 also 64, 71, 77
  uses RawVecCapacity, RawVecGrowOne, VecAsMutPtr, MutPtrAdd, PtrWrite leaving 14

-- `Vec::<T>::push(&mut self, x)`.
minirust_generic_library VecPushD from "../rust/vec9.json" fn 16 also 23, 30, 36 uses VecPushMutD

end MiniRust.Library
