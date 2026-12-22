import MiniRustLean.Library.Vec
import MiniRustLean.Proof.BoxPayload

/-!
# `vec![a, ..]`: `box_assume_init_into_vec_unsafe`, for every `T`

`vec![a, ..]` boxes the array of its elements, then turns the box into a `Vec`: `<[T]>::into_vec`, which takes the
box apart (`Box::into_raw_with_allocator`) and makes the `Vec` of the same buffer (`Vec::from_raw_parts_in`).

The element type is described by its size `sz` and alignment `al`, the `Vec` by `vecHdr` (`Proof/Layout.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `Box::<[T]>::into_raw_with_allocator(b)`.
minirust_generic_library BoxIntoRaw from "rust/vec3.json" fn 281 also 287, 293
-- `Vec::<T>::from_raw_parts_in(ptr, length, capacity, alloc)`.
minirust_generic_library VecFromRawPartsIn from "rust/vec3.json" fn 282 also 288, 294
-- `<[T]>::into_vec(b)`.
minirust_generic_library IntoVec from "rust/vec3.json" fn 186 also 194, 201 uses BoxIntoRaw, VecFromRawPartsIn
-- `box_assume_init_into_vec_unsafe::<T, N>(b)`: the `Vec` of the `N` elements in the box `b` (`vec![a, ..]`).
minirust_generic_library BoxIntoVec from "rust/vec3.json" fn 68 also 70, 72, 77, 79, 81, 86, 88, 90 uses IntoVec

/-- **`Box::<[T]>::into_raw_with_allocator(b)`** of a box `b` of `N` elements of `T` (the heap allocation `kb` at
`ab`): its wide pointer, and the allocator; nothing else changes. -/
theorem boxIntoRaw_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxIntoRaw.Names) (sz al : Nat) (pt : Ty) (hb : BoxIntoRaw.Body prog ns sz al pt) (hp : BoxIntoRaw.Ptrs fp ns) (N : Int) (szN : Nat) (hsz : 0 < sz) (hal : ElemAlign al) (hN : 0 < N) (hszN : (szN : Int) = sz * N)
    (hszN2 : szN < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      pre[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩ →
      d.length = szN →
      ab % al = 0 →
      0 < ab →
      ab + szN < 18446744073709551616 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb ab ++ (u64Bytes N).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab ++ (u64Bytes N).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxIntoRaw.Box_into_raw_with_allocator ns sz al pt) 6 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab d hk hslot hr h0 h1 hkb hdl hab0 hab1 hab2 hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hN1 : N ≤ szN := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hszN' : N * (sz : Int) = szN := by rw [Int.mul_comm]; exact hszN.symm
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`Vec::<T>::from_raw_parts_in(ptr, length, capacity, alloc)`** of a non-null pointer: the `Vec` with that
buffer, length and capacity; nothing else changes. -/
theorem vecFromRawPartsIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecFromRawPartsIn.Names) (hb : VecFromRawPartsIn.Body prog ns) (hp : VecFromRawPartsIn.Ptrs fp ns) (n cap : Int) (hn : 0 ≤ n) (hn2 : n < 18446744073709551616) (hc : 0 ≤ cap)
    (hc2 : cap < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      LocalAddr x4 1 0 →
      0 < ab →
      ab < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr cap (ptrBytes kb ab) n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cap, x3, 8, .Stack, true, ()⟩,
                   ⟨#[], x4, 1, .Stack, true, ()⟩])
          acc ({ func := VecFromRawPartsIn.Vec_from_raw_parts_in ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨9⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kb ab hk hslot hr h0 h1 h2 h3 h4 hab1 hab2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`<[T]>::into_vec(b)`** of a box `b` of `N` elements of `T` (the heap allocation `kb` at `ab`): the `Vec` of
capacity and length `N` over the same allocation; nothing else changes. -/
theorem intoVec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IntoVec.Names) (pt : Ty) (sz al : Nat) (hb : IntoVec.Body prog ns pt sz al) (hp : IntoVec.Ptrs fp ns) (N : Int) (szN : Nat) (hsz : 0 < sz) (hal : ElemAlign al) (hN : 0 < N) (hszN : (szN : Int) = sz * N)
    (hszN2 : szN < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      pre[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩ →
      d.length = szN →
      ab % al = 0 →
      0 < ab →
      ab + szN < 18446744073709551616 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr N (ptrBytes kb ab) N).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab ++ (u64Bytes N).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IntoVec.slice_into_vec ns pt sz al) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab d hk hslot hr h0 h1 hkb hdl hab0 hab1 hab2 hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hN1 : N ≤ szN := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hszN' : N * (sz : Int) = szN := by rw [Int.mul_comm]; exact hszN.symm
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [BoxIntoRaw.Box_into_raw_with_allocator]
  minirust_call2 (boxIntoRaw_summary o prog gp fp vp ns.BoxIntoRaw sz al pt h_BoxIntoRaw p_BoxIntoRaw N szN hsz hal hN hszN hszN2) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecFromRawPartsIn.Vec_from_raw_parts_in]
  minirust_call2 (vecFromRawPartsIn_summary o prog gp fp vp ns.VecFromRawPartsIn h_VecFromRawPartsIn p_VecFromRawPartsIn N N (by omega) (by omega) (by omega) (by omega)) entering 5
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`box_assume_init_into_vec_unsafe::<T, N>(b)`** of a box `b` holding `N` elements of `T` (the heap allocation
`kb` at `ab`), the expansion of `vec![a, ..]`: the `Vec` of capacity and length `N` over the same allocation;
nothing else changes. -/
theorem boxIntoVec_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxIntoVec.Names) (sz al : Nat) (N : Int) (szN : Nat) (pt : Ty) (hb : BoxIntoVec.Body prog ns sz al N szN pt) (hp : BoxIntoVec.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al) (hN : 0 < N) (hszN : (szN : Int) = sz * N)
    (hszN2 : szN < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩ →
      d.length = szN →
      ab % al = 0 →
      0 < ab →
      ab + szN < 18446744073709551616 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr N (ptrBytes kb ab) N).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxIntoVec.boxed_box_assume_init_into_vec_unsafe ns sz al N szN pt) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab d hk hslot hr h0 h1 hkb hdl hab0 hab1 hab2 hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hN1 : N ≤ szN := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hszN' : N * (sz : Int) = szN := by rw [Int.mul_comm]; exact hszN.symm
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [IntoVec.slice_into_vec]
  minirust_call2 (intoVec_summary o prog gp fp vp ns.IntoVec pt sz al h_IntoVec p_IntoVec N szN hsz hal hN hszN hszN2) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
