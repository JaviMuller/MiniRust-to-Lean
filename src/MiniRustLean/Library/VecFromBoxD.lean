import MiniRustLean.Library.VecFromBox

/-!
# `vec![a, ..]`, for element types that own memory

As `Library/VecFromBox.lean`. `into_vec` drops the box of the elements on unwinding; the code of that drop runs the drop of each
element, so the function is not an instance of the one there. The summaries do not depend on it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<[T]>::into_vec(b)`.
minirust_generic_library IntoVecD from "rust/vec11.json" fn 48 also 83, 94, 113, 121 uses BoxIntoRaw, VecFromRawPartsIn leaving 102
-- `box_assume_init_into_vec_unsafe::<T, N>(b)`: the `Vec` of the `N` elements in the box `b` (`vec![a, ..]`).
minirust_generic_library BoxIntoVecD from "rust/vec11.json" fn 11 also 23, 25, 29, 31, 33, 40, 42, 44, 56, 63 uses IntoVecD

/-- **`<[T]>::into_vec(b)`** of a box `b` of `N` elements of `T` (the heap allocation `kb` at `ab`): the `Vec` of
capacity and length `N` over the same allocation; nothing else changes. -/
theorem intoVecD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IntoVecD.Names) (pt : Ty) (sz : Nat) (hb : IntoVecD.Body prog ns pt sz 8) (hp : IntoVecD.Ptrs fp ns) (N : Int) (szN : Nat) (hsz : 0 < sz) (hN : 0 < N) (hszN : (szN : Int) = sz * N)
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
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      d.length = szN →
      ab % 8 = 0 →
      0 < ab →
      ab + szN < 18446744073709551616 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr N (ptrBytes kb ab) N).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab ++ (u64Bytes N).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IntoVecD.slice_into_vec ns pt sz 8) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab d hk hslot hr h0 h1 hkb hdl hab0 hab1 hab2 hrk
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hN1 : N ≤ szN := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hszN' : N * (sz : Int) = szN := by rw [Int.mul_comm]; exact hszN.symm
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [BoxIntoRaw.Box_into_raw_with_allocator]
  minirust_call2 (boxIntoRaw_summary o prog gp fp vp ns.BoxIntoRaw sz 8 pt h_BoxIntoRaw p_BoxIntoRaw N szN hsz hal hN hszN hszN2) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecFromRawPartsIn.Vec_from_raw_parts_in]
  minirust_call2 (vecFromRawPartsIn_summary o prog gp fp vp ns.VecFromRawPartsIn h_VecFromRawPartsIn p_VecFromRawPartsIn N N (by omega) (by omega) (by omega) (by omega)) entering 5
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

/-- **`box_assume_init_into_vec_unsafe::<T, N>(b)`** of a box `b` holding `N` elements of `T` (the heap allocation
`kb` at `ab`), the expansion of `vec![a, ..]`: the `Vec` of capacity and length `N` over the same allocation;
nothing else changes. -/
theorem boxIntoVecD_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxIntoVecD.Names) (sz : Nat) (N : Int) (szN : Nat) (pt : Ty) (hb : BoxIntoVecD.Body prog ns sz N szN pt 8) (hp : BoxIntoVecD.Ptrs fp ns) (hsz : 0 < sz) (hN : 0 < N) (hszN : (szN : Int) = sz * N)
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
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      d.length = szN →
      ab % 8 = 0 →
      0 < ab →
      ab + szN < 18446744073709551616 →
      kb ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr N (ptrBytes kb ab) N).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxIntoVecD.boxed_box_assume_init_into_vec_unsafe ns sz N szN pt 8) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kb ab d hk hslot hr h0 h1 hkb hdl hab0 hab1 hab2 hrk
  subst hk
  have hal : ElemAlign 8 := .inr (.inr (.inr rfl))
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have e0 : (0 : Int) < 8 := by exact_mod_cast hal.pos
  have e1 : ((8 : Nat) : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hN1 : N ≤ szN := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hszN' : N * (sz : Int) = szN := by rw [Int.mul_comm]; exact hszN.symm
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [IntoVecD.slice_into_vec]
  minirust_call2 (intoVecD_summary o prog gp fp vp ns.IntoVecD pt sz h_IntoVecD p_IntoVecD N szN hsz hN hszN hszN2) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, vecHdr, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
