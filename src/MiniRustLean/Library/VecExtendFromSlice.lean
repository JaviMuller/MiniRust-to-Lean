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
import MiniRustLean.Library.SliceIterAsSlice
import MiniRustLean.Library.VecToVecZero

/-!
# `Vec::<T>::extend_from_slice`

For a `T: Copy`: no elements, elements that fit, and growth.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`<Vec<T> as SpecExtend<&T, slice::Iter<T>>>::spec_extend(&mut self, iter)`** does what `append_elements` does with the slice left in the iterator. -/
theorem specExtendSlice_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SpecExtendSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : SpecExtendSlice.Body prog ns pt sz al sz al M M2) (hp : SpecExtendSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    {I : Type} {ts : List Nat} {pre : List Allocation} {G : I → Prop} {E : I → List Allocation} {N : I → List (Nat × Allocation)}
    (kx : Nat) (ax : Int) (kd : AllocationKind) (D : Bytes) (px : Nat) (hX : pre[kx]? = some ⟨D.toArray, ax, 8, kd, true, ()⟩)
    (hax : LocalAddr ax 8 D.length) (hpx : px % 8 = 0) (hpD : px + 24 ≤ D.length)
    (q : Option (Nat × Int)) (n : Nat) (nI : Int) (hnI : nI = n) (hQ : SliceRef sz al pre n q)
    (hA : HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns.AppendElements M sz al M2) 10 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ (u64Bytes nI).toList) ts pre G E N) (hT : Touches ts pre G E) :
    HeapRun o prog gp fp vp (SpecExtendSlice.Vec_spec_extend ns pt sz al sz al M M2) 3 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ vecPtrAt al q (sz * nI)) ts pre G E N := by
  have hA0 := hA
  minirust_open hb hp
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  replace hA := hA.append L
  replace hT := hT.append L
  replace hQ := hQ.append L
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
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SliceIterAsSlice.Iter_as_slice]
    have hnI : 0 = ((0 : Nat) : Int) := rfl
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd h1 h2 h3 h4 h5 => sliceIterAsSlice_summary o prog gp fp vp ns.SliceIterAsSlice pt sz al h_SliceIterAsSlice p_SliceIterAsSlice hpt hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd none 0 0 h1 h2 h3 h4 h5 hnI
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC hnI
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [AppendElements.Vec_append_elements]
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hA)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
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
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := id hQ
    have hnIs : Unit → _ := fun _ => hnI
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hnI0 : 0 ≤ nI := by omega
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnn : nI ≤ sz * nI := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by exact_mod_cast hsz) hnI0
      omega
    obtain ⟨has0, has1, has2⟩ := id has
    clear hnI hSl0
    minirust_facts
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SliceIterAsSlice.Iter_as_slice]
    have hnI : nI = ((n : Nat) : Int) := hnIs ()
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd h1 h2 h3 h4 h5 => sliceIterAsSlice_summary o prog gp fp vp ns.SliceIterAsSlice pt sz al h_SliceIterAsSlice p_SliceIterAsSlice hpt hsz hsz2 hal hsa pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd (some (ks, sa + sl.length)) n nI h1 h2 h3 h4 h5 hnI
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC hnI
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [AppendElements.Vec_append_elements]
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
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

/-- **`Vec::<T>::extend_from_slice(&mut self, other)`** does what `append_elements` does with the slice. -/
theorem extendFromSlice_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendFromSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendFromSlice.Body prog ns pt sz al sz al M M2) (hp : ExtendFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    {I : Type} {ts : List Nat} {pre : List Allocation} {G : I → Prop} {E : I → List Allocation} {N : I → List (Nat × Allocation)}
    (kx : Nat) (ax : Int) (kd : AllocationKind) (D : Bytes) (px : Nat) (hX : pre[kx]? = some ⟨D.toArray, ax, 8, kd, true, ()⟩)
    (hax : LocalAddr ax 8 D.length) (hpx : px % 8 = 0) (hpD : px + 24 ≤ D.length)
    (q : Option (Nat × Int)) (n : Nat) (nI : Int) (hnI : nI = n) (hQ : SliceRef sz al pre n q)
    (hA : HeapRun o prog gp fp vp (AppendElements.Vec_append_elements ns.SpecExtendSlice.AppendElements M sz al M2) 10 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ (u64Bytes nI).toList) ts pre G E N) (hT : Touches ts pre G E) :
    HeapRun o prog gp fp vp (ExtendFromSlice.Vec_extend_from_slice ns pt sz al sz al M M2) 3 16 (ptrBytes kx (ax + px)) (vecPtr al q ++ (u64Bytes nI).toList) ts pre G E N := by
  replace hA := specExtendSlice_run o prog gp fp vp ns.SpecExtendSlice pt sz al M M2 hb.SpecExtendSlice hp.SpecExtendSlice hpt hsz hsz2 hal hsa kx ax kd D px hX hax hpx hpD q n nI hnI hQ hA hT
  have hA0 := hA
  minirust_open hb hp
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrt hslot hr h0 h1 h2
  replace hA := hA.append L
  replace hT := hT.append L
  replace hQ := hQ.append L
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
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    have hnI : 0 = ((0 : Nat) : Int) := rfl
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => sliceIter_summary o prog gp fp vp ns.SliceIter pt sz al h_SliceIter p_SliceIter hpt hsz hal pre k r raddr x0 x1 acc cf callers nb ub c out none 0 0 h1 h2 h3 h4 h5 hnI
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC hnI
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SpecExtendSlice.Vec_spec_extend]
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hA)
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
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
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := id hQ
    have hnIs : Unit → _ := fun _ => hnI
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hnI0 : 0 ≤ nI := by omega
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnn : nI ≤ sz * nI := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by exact_mod_cast hsz) hnI0
      omega
    obtain ⟨has0, has1, has2⟩ := id has
    clear hnI hSl0
    minirust_facts
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    have hnI : nI = ((n : Nat) : Int) := hnIs ()
    have hC := fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => sliceIter_summary o prog gp fp vp ns.SliceIter pt sz al h_SliceIter p_SliceIter hpt hsz hal pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks, sa + sl.length)) n nI h1 h2 h3 h4 h5 hnI
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC
    minirust_call2 hC entering 2
    clear hC hnI
    simp only [callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.mul_zero, Int.add_zero, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
    minirust_steps_to [SpecExtendSlice.Vec_spec_extend]
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hA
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

/-- **`Vec::<T>::extend_from_slice(&mut self, other)`** of no elements: nothing changes. -/
theorem vecExtendFromSlice_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendFromSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendFromSlice.Body prog ns pt sz al sz al M M2) (hp : ExtendFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap len : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 16)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (hB : VecBuf sz al pre cap p d) (hlc : len ≤ cap) (hlM : (len : Int) ≤ M)
    (q : Option (Nat × Int)) (hQ : SliceRef sz al pre 0 q) :
    Reaches o (CallExit prog gp fp vp (pre) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(vecPtr al q ++ (u64Bytes (0 : Nat)).toList).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendFromSlice.Vec_extend_from_slice ns pt sz al sz al M M2) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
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
  have h := extendFromSlice_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    q 0 0 rfl hQ
    (appendElements_zeroRun o prog gp fp vp ns.SpecExtendSlice.AppendElements sz al M M2 hb.SpecExtendSlice.AppendElements hp.SpecExtendSlice.AppendElements hsz hsz2 hal hsa len hlM pre kx ax kd dl dr p cap q hX hdl hax hp0 hp1 hq.1 hq.2 hc2 hlc)
    (⟨by simpa using hkx, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩)
  have h' := h [] k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using hk) (by simpa [eq_comm] using hrk) (by simpa using hslot) hr h0 h1 h2
  simp only [List.append_nil, List.map_nil] at h'
  exact h'.mono (fun m ⟨_, _, _, hm⟩ => hm.callExit) (fun _ _ h => h)

/-- **`Vec::<T>::extend_from_slice(&mut self, other)`** with room for the `n > 0` elements. -/
theorem vecExtendFromSlice_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendFromSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendFromSlice.Body prog ns pt sz al sz al M M2) (hp : ExtendFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (cap len n : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 16)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (hxb : kx ≠ kb) (hB : VecBuf sz al pre cap (some (kb, ab)) d) (hnc : len + n ≤ cap) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int) (hS : pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩)
    (hps : ps = sa + a) (hsl : a + sz * n ≤ ds.length) (hsm : ps % al = 0) (hsa2 : LocalAddr sa 1 ds.length) (hsx : ks ≠ kx) (hsr : ks ≠ r)
    (hsb : ks ≠ kb) (hov : ab + sz * len + sz * n ≤ ps ∨ ps + sz * n ≤ ab + sz * len) :
    Reaches o (CallExit prog gp fp vp (appendSpare sz al pre kx ax kd dl dr kb ab cap len n d ((ds.drop a).take (sz * n))) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks ps ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendFromSlice.Vec_extend_from_slice ns pt sz al sz al M M2) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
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
  have h := extendFromSlice_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    (some (ks, ps)) n n rfl (sliceRef_at hS hps hsl hsm hsa2 hszn)
    (appendElements_spareRun o prog gp fp vp ns.SpecExtendSlice.AppendElements sz al M M2 hb.SpecExtendSlice.AppendElements hp.SpecExtendSlice.AppendElements hsz hsz2 hal hsa len n hn hlM hnM pre kx ax kd dl dr kb ab cap d hX hdl hax hxb hB hnc
      ks sa als kks ds a ps hS hps hsl hsm hsa2 hsx hsb hov)
    (appendSpare_touches ks hkx hkb hks)
  have h' := h [] k r raddr x0 x1 x2 acc cf callers nb ub c out (by simpa using hk) (by simp [Ne.symm hrk, hbr, Ne.symm hsr]) (by simpa using hslot) hr h0 h1 h2
  simp only [List.append_nil, List.map_nil] at h'
  exact h'.mono (fun m ⟨_, _, _, hm⟩ => hm.callExit) (fun _ _ h => h)

/-- **`Vec::<T>::extend_from_slice(&mut self, other)`** when the capacity does not suffice for the `n > 0` elements: a new buffer `kn`. -/
theorem vecExtendFromSlice_grow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendFromSlice.Names) (pt : Ty) (sz al : Nat) (M M2 : Int) (hb : ExtendFromSlice.Body prog ns pt sz al sz al M M2) (hp : ExtendFromSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (p : Option (Nat × Int)) (cap len n : Nat) (d : Bytes)
    (hk : pre.length = k) (hslot : RetSlot pre r raddr 0 1) (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8)
    (h2 : LocalAddr x2 8 16)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hrk : kx ≠ r)
    (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int) (hS : pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩)
    (hps : ps = sa + a) (hsl : a + sz * n ≤ ds.length) (hsm : ps % al = 0) (hsa2 : LocalAddr sa 1 ds.length) (hsx : ks ≠ kx) (hsr : ks ≠ r)
    (hxb : ∀ kb ab, p = some (kb, ab) → kx ≠ kb ∧ ks ≠ kb) (hB : VecBuf sz al pre cap p d) (hlc : len ≤ cap) (hlt : cap < len + n) (hn : 0 < n)
    (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2) (hsg : sz * growCap sz cap (len + n) ≤ 9223372036854775800) :
    Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
        (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + n) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + n))) ∧
        CallExitH prog gp fp vp (appendGrow sz al pre kx ax kd dl dr p cap len n d kn an) r raddr 1 #[] [kn] (fun allocs => allocs[kn]? = some (growBuf sz al cap len n d ((ds.drop a).take (sz * n)) an)) cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks ps ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (ExtendFromSlice.Vec_extend_from_slice ns pt sz al sz al M M2) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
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
  have h := extendFromSlice_run o prog gp fp vp ns pt sz al M M2 hb hp hpt hsz hsz2 hal hsa kx ax kd _ dl.length hX hax' hdl (by rw [hD]; omega)
    (some (ks, ps)) n n rfl (sliceRef_at hS hps hsl hsm hsa2 hszn)
    (appendElements_growRun o prog gp fp vp ns.SpecExtendSlice.AppendElements sz al M M2 hb.SpecExtendSlice.AppendElements hp.SpecExtendSlice.AppendElements hsz hsz2 hal hsa len n hn hlM hnM pre kx ax kd dl dr p cap d hX hdl hax
      ks sa als kks ds a ps hS hps hsl hsm hsa2 hsx hxb hB hlc hlt hsg)
    (appendGrow_touches ks hkx hks hB.lt_length)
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
