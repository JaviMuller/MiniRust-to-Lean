import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Library.Slices
import MiniRustLean.Proof.HeapRun
import MiniRustLean.Library.VecAppendRun
import MiniRustLean.Library.IntoIterOwned
import MiniRustLean.Library.IntoIterSlice
import MiniRustLean.Library.IntoIterForget
import MiniRustLean.Library.VecToVecZero

/-!
# `<Vec<T> as Extend<T>>::extend::<Vec<T>>`

The elements of the other `Vec` are copied, its buffer is freed: no elements, elements that fit, and growth.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload



/-- **`<Vec<T> as SpecExtend<T, vec::IntoIter<T>>>::spec_extend(&mut self, iterator)`**: `append_elements` with the iterator's elements, then its
buffer is freed. -/
theorem specExtendVec_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SpecExtendVec.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : SpecExtendVec.Body prog ns pt sz al sz al M M2) (hp : SpecExtendVec.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    {I : Type} {ts : List Nat} {pre : List Allocation} {G : I → Prop} {E : I → List Allocation} {N : I → List (Nat × Allocation)}
    (kx : Nat) (ax : Int) (kd : AllocationKind) (D : Bytes) (px : Nat) (hX : pre[kx]? = some ⟨D.toArray, ax, 8, kd, true, ()⟩)
    (hax : LocalAddr ax 8 D.length) (hpx : px % 8 = 0) (hpD : px + 24 ≤ D.length)
    (q : Option (Nat × Int)) (cw n : Nat) (dw : Bytes) (hB : VecBuf sz al pre cw q dw) (hnc : n ≤ cw)
    (hBE : ∀ i, G i → VecBuf sz al (E i) cw q dw) (hqt : ∀ k a, q = some (k, a) → k ∈ ts)
    (hA : HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns.AppendElements M sz al M2) 10 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ (u64Bytes n).toList) ts pre G E N) (hT : Touches ts pre G E) :
    HeapRun o prog gp fp vp (SpecExtendVec.Vec_spec_extend ns pt sz al sz al M M2) 7 32 (ptrBytes kx (ax + px)) (intoIterV sz al q cw n) ts pre G (fun i => vecFree (E i) al q dw) N := by
  have hBE0 := hBE
  minirust_open hb hp
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  replace hA := hA.append L
  replace hT := hT.append L
  have hQ := (hB.sliceRef hnc).append L
  replace hB : VecBuf sz al (pre ++ L) cw q dw := hB.append L
  have hBl := hB.lt_length
  replace hBE : ∀ i, G i → VecBuf sz al (E i ++ L) cw q dw := fun i hi => (hBE i hi).append L
  have hfr : ∀ i, G i → vecFree (E i) al q dw ++ L = vecFree (E i ++ L) al q dw := fun i hi => (vecFree_append (hBE0 i hi).lt_length L).symm
  replace hX : (pre ++ L)[kx]? = _ := (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX
  obtain ⟨E', hE'⟩ : ∃ E' : I → List Allocation, E' = fun i => E i ++ L := ⟨_, rfl⟩
  have hE2 : ∀ i, E i ++ L = E' i := fun i => by rw [hE']
  simp only [hE2] at hA hT hBE hfr
  clear hE' hE2 hBE0
  generalize pre ++ L = pre at *
  refine Reaches.mono (I := fun m => ∃ i, G i ∧ (∀ x ∈ N i, k ≤ x.1) ∧
      CallExitH prog gp fp vp (vecFree (E' i) al q dw) r raddr 1 #[] ((N i).map (·.1)) (News (N i)) cf callers nb out m) ?_
    (fun m ⟨i, hi, h1, h2⟩ => ⟨i, hi, h1, by rw [hfr i hi]; exact h2⟩) (fun _ _ h => h)
  clear hfr
  subst hk
  obtain ⟨hrl, hR⟩ := hslot.elim0
  obtain ⟨hax0, hax1, hax2⟩ := hax
  have ep := hal.pow2
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hcw : sz * cw ≤ 9223372036854775807 := hB.le
  have hcw2 : cw ≤ sz * cw := Nat.le_mul_of_pos_left cw hsz
  have hncw : sz * n ≤ sz * cw := Nat.mul_le_mul_left sz hnc
  have hmI : (sz : Int) * (n : Int) = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hmJ : (n : Int) * (sz : Int) = ((sz * n : Nat) : Int) := by rw [Int.mul_comm]; push_cast; rfl
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : cw = 0 := hB.1
    obtain rfl : n = 0 := by omega
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [IntoIterAsSlice.IntoIter_as_slice]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd h1 h2 h3 h4 h5 => intoIterAsSlice_summary o prog gp fp vp ns.IntoIterAsSlice pt sz al h_IntoIterAsSlice p_IntoIterAsSlice hpt hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none 0 0 ((0 : Nat) : Int) h1 h2 h3 h4 h5 rfl
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [AppendElements.Vec_append_elements]
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hA)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
    minirust_call_h (hA.call hT.1) entering 3
    obtain ⟨i, hi, hNk, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    obtain ⟨hl1, hl2⟩ : (E' i).length = pre.length ∧ ∀ j, j ∉ ts → (E' i)[j]? = pre[j]? := hT.2 i hi
    have hR1 := (hl2 r hrt).trans hR
    have hB1 := hBE i hi
    obtain ⟨m1, hm1⟩ : ∃ m, m = E' i := ⟨_, rfl⟩
    rw [← hm1] at hl1 hR1 hpost hB1 hcj
    simp only [← hm1] at ⊢
    replace hm1 : Unit → m1 = E' i := fun _ => hm1
    (try simp only [← hl1] at ⊢)
    minirust_facts
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [IntoIterForget.IntoIter_forget_remaining_elements_and_dealloc]
    have hC := fun LL k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => intoIterForget_summary o prog gp fp vp ns.IntoIterForget sz al h_IntoIterForget p_IntoIterForget hsz hsz2 hal hsa (m1 ++ LL) k r raddr x0 x1 acc cf callers nb ub c out none 0 0 dw h1 h2 h3 h4 h5 (hB1.append LL) (by omega)
    simp only [vecFree_append hB1.lt_length] at hC
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.natCast_zero, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil] at hC
    minirust_call2 hC entering 2
    clear hC
    have hR2 : (vecFree m1 al none dw)[r]? = _ := (vecFree_get (fun k a h e => hrt (by rw [e]; exact hqt k a h))).trans hR1
    have hv : (vecFree m1 al none dw).length = m1.length := vecFree_length ..
    obtain ⟨m2, hm2⟩ : ∃ m, m = vecFree m1 al none dw := ⟨_, rfl⟩
    rw [← hm2] at hR2 hv
    simp only [← hm2, soloMachine] at ⊢
    replace hm2 : Unit → m2 = vecFree m1 al none dw := fun _ => hm2
    (try simp only [← hv] at ⊢)
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨i, hi, ?_, ?_⟩
    · intro x hx
      have := hNk x hx
      (try simp only [List.length_append, List.length_cons, List.length_nil] at this)
      have hm3 : m1.length = (E' i).length := congrArg _ (hm1 ())
      have hm4 := (hT.2 i hi).1
      omega
    · rw [← hm1 (), ← hm2 ()]
      unfold CallExitH
      rw [List.set_of_getElem?_eq hR2]
      refine ⟨_, _, _, ?_, ?_, rfl⟩
      · minirust_heap_junk hcj
      · refine hpost.shift (fun x hx => by have := hNk x hx; (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at this ⊢); omega) ?_
        minirust_heap_shift
  · obtain ⟨hw0, hw1, hwK, ⟨has0, has1, has2⟩, hdw⟩ := id hB
    rw [hdw] at has2
    minirust_facts
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [IntoIterAsSlice.IntoIter_as_slice]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd h1 h2 h3 h4 h5 => intoIterAsSlice_summary o prog gp fp vp ns.IntoIterAsSlice pt sz al h_IntoIterAsSlice p_IntoIterAsSlice hpt hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (ks, a)) cw n ((n : Nat) : Int) h1 h2 h3 h4 h5 rfl
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [AppendElements.Vec_append_elements]
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
    minirust_call_h (hA.call hT.1) entering 3
    obtain ⟨i, hi, hNk, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    obtain ⟨hl1, hl2⟩ : (E' i).length = pre.length ∧ ∀ j, j ∉ ts → (E' i)[j]? = pre[j]? := hT.2 i hi
    have hR1 := (hl2 r hrt).trans hR
    have hB1 := hBE i hi
    obtain ⟨m1, hm1⟩ : ∃ m, m = E' i := ⟨_, rfl⟩
    rw [← hm1] at hl1 hR1 hpost hB1 hcj
    simp only [← hm1] at ⊢
    replace hm1 : Unit → m1 = E' i := fun _ => hm1
    (try simp only [← hl1] at ⊢)
    minirust_facts
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_steps_to [IntoIterForget.IntoIter_forget_remaining_elements_and_dealloc]
    have hC := fun LL k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => intoIterForget_summary o prog gp fp vp ns.IntoIterForget sz al h_IntoIterForget p_IntoIterForget hsz hsz2 hal hsa (m1 ++ LL) k r raddr x0 x1 acc cf callers nb ub c out (some (ks, a)) cw n dw h1 h2 h3 h4 h5 (hB1.append LL) (by omega)
    simp only [vecFree_append hB1.lt_length] at hC
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.natCast_zero, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil] at hC
    minirust_call2 hC entering 2
    clear hC
    have hR2 : (vecFree m1 al (some (ks, a)) dw)[r]? = _ := (vecFree_get (fun k a h e => hrt (by rw [e]; exact hqt k a h))).trans hR1
    have hv : (vecFree m1 al (some (ks, a)) dw).length = m1.length := vecFree_length ..
    obtain ⟨m2, hm2⟩ : ∃ m, m = vecFree m1 al (some (ks, a)) dw := ⟨_, rfl⟩
    rw [← hm2] at hR2 hv
    simp only [← hm2, soloMachine] at ⊢
    replace hm2 : Unit → m2 = vecFree m1 al (some (ks, a)) dw := fun _ => hm2
    (try simp only [← hv] at ⊢)
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨i, hi, ?_, ?_⟩
    · intro x hx
      have := hNk x hx
      (try simp only [List.length_append, List.length_cons, List.length_nil] at this)
      have hm3 : m1.length = (E' i).length := congrArg _ (hm1 ())
      have hm4 := (hT.2 i hi).1
      omega
    · rw [← hm1 (), ← hm2 ()]
      unfold CallExitH
      rw [List.set_of_getElem?_eq hR2]
      refine ⟨_, _, _, ?_, ?_, rfl⟩
      · minirust_heap_junk hcj
      · refine hpost.shift (fun x hx => by have := hNk x hx; (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at this ⊢); omega) ?_
        minirust_heap_shift

/-- **`<Vec<T> as Extend<T>>::extend::<Vec<T>>(&mut self, iter)`**: `append_elements` with the elements of `iter`, then its buffer is freed. -/
theorem extendVec_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendVec.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendVec.Body prog ns sz M pt sz al al M2) (hp : ExtendVec.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    {I : Type} {ts : List Nat} {pre : List Allocation} {G : I → Prop} {E : I → List Allocation} {N : I → List (Nat × Allocation)}
    (kx : Nat) (ax : Int) (kd : AllocationKind) (D : Bytes) (px : Nat) (hX : pre[kx]? = some ⟨D.toArray, ax, 8, kd, true, ()⟩)
    (hax : LocalAddr ax 8 D.length) (hpx : px % 8 = 0) (hpD : px + 24 ≤ D.length)
    (q : Option (Nat × Int)) (cw n : Nat) (dw : Bytes) (hB : VecBuf sz al pre cw q dw) (hnc : n ≤ cw)
    (hBE : ∀ i, G i → VecBuf sz al (E i) cw q dw) (hqt : ∀ k a, q = some (k, a) → k ∈ ts)
    (hnM : (n : Int) ≤ M)
    (hA : HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns.SpecExtendVec.AppendElements M sz al M2) 10 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ (u64Bytes n).toList) ts pre G E N) (hT : Touches ts pre G E) :
    HeapRun o prog gp fp vp (ExtendVec.Vec_extend ns sz M pt sz al al M2) 4 24 (ptrBytes kx (ax + px)) (vecHdr cw (vecPtr al q) n) ts pre G (fun i => vecFree (E i) al q dw) N := by
  have hTq : Touches ts pre G (fun i => vecFree (E i) al q dw) := ⟨hT.1, fun i hi => ⟨(vecFree_length ..).trans (hT.2 i hi).1, fun j hj =>
    (vecFree_get (fun k a h e => hj (by rw [e]; exact hqt k a h))).trans ((hT.2 i hi).2 j hj)⟩⟩
  have hnM' := hnM
  replace hA := specExtendVec_run o prog gp fp vp ns.SpecExtendVec pt sz al M M2 hb.SpecExtendVec hp.SpecExtendVec hpt hsz hsz2 hal hsa kx ax kd D px hX hax hpx hpD
    q cw n dw hB hnc hBE hqt hA hT
  clear hT hBE
  obtain ⟨F, hF⟩ : ∃ F : I → List Allocation, F = fun i => vecFree (E i) al q dw := ⟨_, rfl⟩
  rw [← hF] at hA hTq ⊢
  clear hF E
  rename' F => E, hTq => hT
  have hA0 := hA
  minirust_open hb hp
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  replace hA := hA.append L
  replace hT := hT.append L
  replace hB : VecBuf sz al (pre ++ L) cw q dw := hB.append L
  replace hX : (pre ++ L)[kx]? = _ := (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX
  obtain ⟨E', hE'⟩ : ∃ E' : I → List Allocation, E' = fun i => E i ++ L := ⟨_, rfl⟩
  have hE2 : ∀ i, E i ++ L = E' i := fun i => by rw [hE']
  simp only [hE2] at hA hT ⊢
  clear hE' hE2 hA0
  generalize pre ++ L = pre at *
  subst hk
  obtain ⟨hrl, hR⟩ := hslot.elim0
  obtain ⟨hax0, hax1, hax2⟩ := hax
  have ep := hal.pow2
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hcw : sz * cw ≤ 9223372036854775807 := hB.le
  have hcw2 : cw ≤ sz * cw := Nat.le_mul_of_pos_left cw hsz
  have hncw : sz * n ≤ sz * cw := Nat.mul_le_mul_left sz hnc
  have hmI : (sz : Int) * (n : Int) = ((sz * n : Nat) : Int) := by push_cast; rfl
  have hmJ : (n : Int) * (sz : Int) = ((sz * n : Nat) : Int) := by rw [Int.mul_comm]; push_cast; rfl
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : cw = 0 := hB.1
    obtain rfl : n = 0 := by omega
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [VecIntoIterOwned.Vec_into_iter]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out => vecIntoIterOwned_summary o prog gp fp vp ns.VecIntoIterOwned sz al M h_VecIntoIterOwned p_VecIntoIterOwned hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 dw
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.natCast_zero, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SpecExtendVec.Vec_spec_extend]
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hA)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
    (try simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hA)
    minirust_call_h (hA.call hT.1) entering 3
    obtain ⟨i, hi, hNk, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    obtain ⟨hl1, hl2⟩ : (E' i).length = pre.length ∧ ∀ j, j ∉ ts → (E' i)[j]? = pre[j]? := hT.2 i hi
    have hR1 := (hl2 r hrt).trans hR
    obtain ⟨m1, hm1⟩ : ∃ m, m = E' i := ⟨_, rfl⟩
    rw [← hm1] at hl1 hR1 hpost hcj
    simp only [← hm1] at ⊢
    replace hm1 : Unit → m1 = E' i := fun _ => hm1
    (try simp only [← hl1] at ⊢)
    minirust_facts
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨i, hi, ?_, ?_⟩
    · intro x hx
      have := hNk x hx
      (try simp only [List.length_append, List.length_cons, List.length_nil] at this)
      have hm3 : m1.length = (E' i).length := congrArg _ (hm1 ())
      have hm4 := (hT.2 i hi).1
      omega
    · rw [← hm1 ()]
      unfold CallExitH
      rw [List.set_of_getElem?_eq hR1]
      refine ⟨_, _, _, ?_, ?_, rfl⟩
      · minirust_heap_junk hcj
      · refine hpost.shift (fun x hx => by have := hNk x hx; (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at this ⊢); omega) ?_
        minirust_heap_shift
  · obtain ⟨hw0, hw1, hwK, ⟨has0, has1, has2⟩, hdw⟩ := id hB
    rw [hdw] at has2
    minirust_facts
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [VecIntoIterOwned.Vec_into_iter]
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out => vecIntoIterOwned_summary o prog gp fp vp ns.VecIntoIterOwned sz al M h_VecIntoIterOwned p_VecIntoIterOwned hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, a)) cw n dw
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.natCast_zero, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SpecExtendVec.Vec_spec_extend]
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
    (try simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero] at hA)
    minirust_call_h (hA.call hT.1) entering 3
    obtain ⟨i, hi, hNk, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    obtain ⟨hl1, hl2⟩ : (E' i).length = pre.length ∧ ∀ j, j ∉ ts → (E' i)[j]? = pre[j]? := hT.2 i hi
    have hR1 := (hl2 r hrt).trans hR
    obtain ⟨m1, hm1⟩ : ∃ m, m = E' i := ⟨_, rfl⟩
    rw [← hm1] at hl1 hR1 hpost hcj
    simp only [← hm1] at ⊢
    replace hm1 : Unit → m1 = E' i := fun _ => hm1
    (try simp only [← hl1] at ⊢)
    minirust_facts
    simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨i, hi, ?_, ?_⟩
    · intro x hx
      have := hNk x hx
      (try simp only [List.length_append, List.length_cons, List.length_nil] at this)
      have hm3 : m1.length = (E' i).length := congrArg _ (hm1 ())
      have hm4 := (hT.2 i hi).1
      omega
    · rw [← hm1 ()]
      unfold CallExitH
      rw [List.set_of_getElem?_eq hR1]
      refine ⟨_, _, _, ?_, ?_, rfl⟩
      · minirust_heap_junk hcj
      · refine hpost.shift (fun x hx => by have := hNk x hx; (try simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at this ⊢); omega) ?_
        minirust_heap_shift

/-- **`<Vec<T> as Extend<T>>::extend::<Vec<T>>(&mut self, iter)`** of no elements: nothing changes, the buffer of `iter` is freed. -/
theorem vecExtend_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendVec.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendVec.Body prog ns sz M pt sz al al M2) (hp : ExtendVec.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap len : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 24)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (hB : VecBuf sz al pre cap p d) (hlc : len ≤ cap) (hlM : (len : Int) ≤ M)
    (q : Option (Nat × Int)) (cw : Nat) (dw : Bytes) (hW : VecBuf sz al pre cw q dw) (hqx : ∀ ks ps, q = some (ks, ps) → ks ≠ kx) (hM : 0 ≤ M) :
    Reaches o (CallExit prog gp fp vp (vecFree pre al q dw) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(vecHdr cw (vecPtr al q) (0 : Nat)).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendVec.Vec_extend ns sz M pt sz al al M2) 4 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  have hQ : SliceRef sz al pre 0 q := hW.sliceRef (Nat.zero_le _)
  have hrl := (List.getElem?_eq_some_iff.mp hslot.elim0.2).1
  have hkx := (List.getElem?_eq_some_iff.mp hX).1
  have hD : (dl ++ vecHdr cap (vecPtr al p) len ++ dr).length = dl.length + 24 + dr.length := by
    simp only [List.length_append, vecHdr_length, vecPtr_length]
  have hax' : LocalAddr ax 8 (dl ++ vecHdr cap (vecPtr al p) len ++ dr).length := by rw [hD]; exact hax
  obtain ⟨-, hp0, hp1⟩ := VecBuf.addr hal hB
  have hq : 0 < vecAddr al q ∧ vecAddr al q < 18446744073709551616 := by
    rcases q with _ | ⟨ks, a⟩
    · have h1 : (0 : Int) < al := by exact_mod_cast hal.pos
      have h2 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
      exact ⟨h1, by show (al : Int) < _; omega⟩
    · obtain ⟨sa, als, kks, sl, S, sr, _, _, rfl, _, ⟨_, h1, h2⟩, _⟩ := hQ
      exact ⟨by show 0 < sa + (sl.length : Int); omega, by show sa + (sl.length : Int) < _; omega⟩
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hB.le
  have hts : ∀ t ∈ [kx] ++ (q.map (·.1)).toList, t < pre.length := by
    rcases q with _ | ⟨ks, a⟩
    · simpa using hkx
    · simpa using ⟨hkx, hW.lt_length ks a rfl⟩
  have h := extendVec_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    q cw 0 dw hW (Nat.zero_le _) (fun _ _ => hW) (by rintro _ _ rfl; simp) (by simpa using hM)
    ((appendElements_zeroRun o prog gp fp vp ns.SpecExtendVec.AppendElements sz al M M2 hb.SpecExtendVec.AppendElements hp.SpecExtendVec.AppendElements hsz hsz2 hal hsa len hlM pre kx ax kd dl dr p cap q hX hdl hax hp0 hp1 hq.1 hq.2 hc2 hlc).mono (ts2 := [kx] ++ (q.map (·.1)).toList) (by simp))
    (⟨hts, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩)
  have hrt : r ∉ [kx] ++ (q.map (·.1)).toList := by
    have := hW.ne_slot hslot
    rcases q with _ | ⟨ks, a⟩
    · simpa [eq_comm] using hrk
    · simp [Ne.symm hrk, this ks a rfl]
  have h' := h [] k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using hk) hrt (by simpa using hslot) hr h0 h1 h2
  simp only [List.append_nil, List.map_nil] at h'
  exact h'.mono (fun m ⟨_, _, _, hm⟩ => hm.callExit) (fun _ _ h => h)

/-- **`<Vec<T> as Extend<T>>::extend::<Vec<T>>(&mut self, iter)`** with room for the `n > 0` elements of `iter`, whose buffer is freed. -/
theorem vecExtend_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendVec.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendVec.Body prog ns sz M pt sz al al M2) (hp : ExtendVec.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (cap len n : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 24)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (hxb : kx ≠ kb) (hB : VecBuf sz al pre cap (some (kb, ab)) d) (hnc : len + n ≤ cap) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2)
    (ks : Nat) (ps : Int) (cw : Nat) (dw : Bytes) (hW : VecBuf sz al pre cw (some (ks, ps)) dw) (hncw : n ≤ cw) (hsx : ks ≠ kx)
    (hnM1 : (n : Int) ≤ M)
    (hsb : ks ≠ kb) (hov : ab + sz * len + sz * n ≤ ps ∨ ps + sz * n ≤ ab + sz * len) :
    Reaches o (CallExit prog gp fp vp (vecFree (appendSpare sz al pre kx ax kd dl dr kb ab cap len n d (dw.take (sz * n))) al (some (ks, ps)) dw) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(vecHdr cw (ptrBytes ks ps) n).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendVec.Vec_extend ns sz M pt sz al al M2) 4 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  have hS := hW.2.2.1
  have hsr : ks ≠ r := (hW.ne_slot hslot ks ps rfl).symm
  have hW1 : LocalAddr ps al dw.length := hW.2.2.2.1
  have hsl : 0 + sz * n ≤ dw.length := by rw [hW.2.2.2.2, Nat.zero_add]; exact Nat.mul_le_mul_left sz hncw
  have hps : ps = ps + ((0 : Nat) : Int) := by simp
  have hsm : ps % al = 0 := hW1.1
  have hsa2 : LocalAddr ps 1 dw.length := ⟨by omega, hW1.2.1, hW1.2.2⟩
  have hszn : sz * n ≤ 9223372036854775807 := by
    have := Nat.mul_le_mul_left sz (show n ≤ cap by omega)
    have := hB.le
    omega
  have hrl := (List.getElem?_eq_some_iff.mp hslot.elim0.2).1
  have hkx := (List.getElem?_eq_some_iff.mp hX).1
  have hks := (List.getElem?_eq_some_iff.mp hS).1
  have hD : (dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).length = dl.length + 24 + dr.length := by
    simp only [List.length_append, vecHdr_length, vecPtr_length]
  have hax' : LocalAddr ax 8 (dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).length := by rw [hD]; exact hax
  have hkb := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hbr : r ≠ kb := hB.ne_slot hslot kb ab rfl
  have h := extendVec_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    (some (ks, ps)) cw n dw hW hncw (fun _ _ => ⟨hW.1, hW.2.1, by unfold appendSpare; rw [List.getElem?_set_ne (Ne.symm hsx), List.getElem?_set_ne (Ne.symm hsb)]; exact hW.2.2.1, hW.2.2.2⟩) (by rintro _ _ ⟨⟩; simp) hnM1
    (appendElements_spareRun o prog gp fp vp ns.SpecExtendVec.AppendElements sz al M M2 hb.SpecExtendVec.AppendElements hp.SpecExtendVec.AppendElements hsz hsz2 hal hsa len n hn hlM hnM pre kx ax kd dl dr kb ab cap d hX hdl hax hxb hB hnc
      ks ps al .Heap dw 0 ps hS hps hsl hsm hsa2 hsx hsb hov)
    (appendSpare_touches ks hkx hkb hks)
  simp only [List.drop_zero] at h
  have h' := h [] k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using hk) (by simp [Ne.symm hrk, hbr, Ne.symm hsr]) (by simpa using hslot) hr h0 h1 h2
  simp only [List.append_nil, List.map_nil] at h'
  exact h'.mono (fun m ⟨_, _, _, hm⟩ => hm.callExit) (fun _ _ h => h)

/-- **`<Vec<T> as Extend<T>>::extend::<Vec<T>>(&mut self, iter)`** when the capacity does not suffice for the `n > 0` elements of `iter`, whose buffer is freed: a new buffer `kn`. -/
theorem vecExtend_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendVec.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendVec.Body prog ns sz M pt sz al al M2) (hp : ExtendVec.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap len n : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 24)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (ks : Nat) (ps : Int) (cw : Nat) (dw : Bytes) (hW : VecBuf sz al pre cw (some (ks, ps)) dw) (hncw : n ≤ cw) (hsx : ks ≠ kx)
    (hnM1 : (n : Int) ≤ M)
    (hxb : ∀ kb ab, p = some (kb, ab) → kx ≠ kb ∧ ks ≠ kb) (hB : VecBuf sz al pre cap p d) (hlc : len ≤ cap) (hlt : cap < len + n) (hn : 0 < n)
    (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2) (hsg : sz * growCap sz cap (len + n) ≤ 9223372036854775800) :
    Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
        (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + n))) ∧
        CallExitH prog gp fp vp (vecFree (appendGrow sz al pre kx ax kd dl dr p cap len n d kn an) al (some (ks, ps)) dw) r raddr 1 #[] [kn] (fun allocs => allocs[kn]? = some (growBuf sz al cap len n d (dw.take (sz * n)) an)) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(vecHdr cw (ptrBytes ks ps) n).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendVec.Vec_extend ns sz M pt sz al al M2) 4 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  have hS := hW.2.2.1
  have hsr : ks ≠ r := (hW.ne_slot hslot ks ps rfl).symm
  have hW1 : LocalAddr ps al dw.length := hW.2.2.2.1
  have hsl : 0 + sz * n ≤ dw.length := by rw [hW.2.2.2.2, Nat.zero_add]; exact Nat.mul_le_mul_left sz hncw
  have hps : ps = ps + ((0 : Nat) : Int) := by simp
  have hsm : ps % al = 0 := hW1.1
  have hsa2 : LocalAddr ps 1 dw.length := ⟨by omega, hW1.2.1, hW1.2.2⟩
  have hszn : sz * n ≤ 9223372036854775807 := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show (n : Int) ≤ growCap sz cap (len + n) from by have := le_growCap sz cap (len + n); omega) (show (0 : Int) ≤ sz by omega)
    have h2 : ((sz * n : Nat) : Int) = sz * (n : Int) := by push_cast; rfl
    omega
  have hrl := (List.getElem?_eq_some_iff.mp hslot.elim0.2).1
  have hkx := (List.getElem?_eq_some_iff.mp hX).1
  have hks := (List.getElem?_eq_some_iff.mp hS).1
  have hD : (dl ++ vecHdr cap (vecPtr al p) len ++ dr).length = dl.length + 24 + dr.length := by
    simp only [List.length_append, vecHdr_length, vecPtr_length]
  have hax' : LocalAddr ax 8 (dl ++ vecHdr cap (vecPtr al p) len ++ dr).length := by rw [hD]; exact hax
  have h := extendVec_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    (some (ks, ps)) cw n dw hW hncw (fun _ _ => ⟨hW.1, hW.2.1, by unfold appendGrow; rw [List.getElem?_set_ne (Ne.symm hsx), vecFree_get (fun kb ab e => (hxb kb ab e).2)]; exact hW.2.2.1, hW.2.2.2⟩) (by rintro _ _ ⟨⟩; simp) hnM1
    (appendElements_growRun o prog gp fp vp ns.SpecExtendVec.AppendElements sz al M M2 hb.SpecExtendVec.AppendElements hp.SpecExtendVec.AppendElements hsz hsz2 hal hsa len n hn hlM hnM pre kx ax kd dl dr p cap d hX hdl hax
      ks ps al .Heap dw 0 ps hS hps hsl hsm hsa2 hsx hxb hB hlc hlt hsg)
    (appendGrow_touches ks hkx hks hB.lt_length)
  simp only [List.drop_zero] at h
  have hrt : r ∉ [kx, ks] ++ (p.map (·.1)).toList := by
    have := hB.ne_slot hslot
    rcases p with _ | ⟨kb, ab⟩
    · simp [Ne.symm hrk, Ne.symm hsr]
    · simp [Ne.symm hrk, Ne.symm hsr, this kb ab rfl]
  have h' := h [] k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using hk) hrt (by simpa using hslot) hr h0 h1 h2
  simp only [List.append_nil] at h'
  refine h'.mono (fun m ⟨i, hi, hN, hm⟩ => ⟨i.1, i.2, hN _ (List.mem_singleton.mpr rfl), hi, ?_⟩) (fun _ _ h => h)
  obtain ⟨junk, accs, chs, h1, h2, h3⟩ := hm
  exact ⟨junk, accs, chs, h1, h2 _ (List.mem_singleton.mpr rfl), h3⟩

end MiniRust.Library
