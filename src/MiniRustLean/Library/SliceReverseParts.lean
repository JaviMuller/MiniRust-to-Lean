import MiniRustLean.Library.SliceIndexRange
import MiniRustLean.Library.MemSwap
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.TypedAppend

/-!
# The pointer functions that `<[T]>::reverse` calls

`as_mut_ptr_range`, `from_raw_parts_mut` and `<*mut T>::sub`, for every element type.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

-- `<[T]>::as_mut_ptr_range(&mut self)`.
minirust_generic_library SliceAsMutPtrRange from "rust/vec5.json" fn 136 also 161, 186

-- `slice::from_raw_parts_mut(p, n)`.
minirust_generic_library FromRawPartsMut from "rust/vec5.json" fn 137 also 162, 187

-- `<*mut T>::sub(self, n)`.
minirust_generic_library MutPtrSub from "rust/vec5.json" fn 138 also 163, 188

/-- **`<[T]>::as_mut_ptr_range(&mut self)`**: the pointers to the first element and behind the last one. -/
theorem sliceAsMutPtrRange_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsMutPtrRange.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsMutPtrRange.Body prog ns pt sz al sz) (hp : SliceAsMutPtrRange.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ vecPtrAt al q (sz * nI)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := SliceAsMutPtrRange.slice_as_mut_ptr_range ns pt sz al sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q n nI hk hslot hr h0 h1 hnI hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    simp only [vecPtr, vecPtrAt, vecAddr, Int.mul_zero, Int.add_zero, Int.sub_zero] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have m0 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) hnI0
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); minirust_exit)
/-- **`p.sub(n)`** of the pointer behind the `nN` elements of a slice, `n ≤ nN`. -/
theorem mutPtrSub_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MutPtrSub.Names) (pt : Ty) (sz al : Nat) (hb : MutPtrSub.Body prog ns sz) (hp : MutPtrSub.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (m : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ m →
      m ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtrAt al q (sz * nI - sz * m)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtrAt al q (sz * nI)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes m, x2, 8, .Stack, true, ()⟩])
          acc ({ func := MutPtrSub.mut_ptr_sub ns sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI m hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    obtain rfl : m = 0 := by omega
    simp only [vecPtr, vecPtrAt, vecAddr, Int.mul_zero, Int.add_zero, Int.sub_zero] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have m0 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) hnI0
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    have m1 : (sz : Int) * m ≤ sz * nI := Int.mul_le_mul_of_nonneg_left g1 (by omega)
    have m2 : (0 : Int) ≤ sz * m := Int.mul_nonneg (by omega) g0
    have m3 : (0 - m) * (sz : Int) = - (sz * m) := by rw [Int.zero_sub, Int.neg_mul, Int.mul_comm]
    have m4 : -m * (sz : Int) = - (sz * m) := by rw [Int.neg_mul, Int.mul_comm]
    have m5 : m * (sz : Int) = sz * m := Int.mul_comm _ _
    have m6 : sa + sl.length + (sz : Int) * nI + -(sz * m) = sa + sl.length + (sz * nI - sz * m) := by omega
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [m3, m4, m5, m6] at ⊢); minirust_exit)
/-- **`slice::from_raw_parts_mut(p, n)`**: the slice of `n` elements at `p`. -/
theorem fromRawPartsMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromRawPartsMut.Names) (pt : Ty) (sz al : Nat) (hb : FromRawPartsMut.Body prog ns pt sz al sz al) (hp : FromRawPartsMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      (∀ k a, q = some (k, a) → 0 < a) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ (u64Bytes nI).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nI, x2, 8, .Stack, true, ()⟩])
          acc ({ func := FromRawPartsMut.slice_from_raw_parts_mut ns pt sz al sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨9⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI hk hslot hr h0 h1 h2 hnI hQ hqr hq0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    simp only [vecPtr, vecPtrAt, vecAddr, Int.mul_zero, Int.add_zero, Int.sub_zero] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have m0 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) hnI0
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    have ha0 := hq0 _ _ rfl
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); minirust_exit)
/-- `sliceAsMutPtrRange_summary` of a slice in an allocation. -/
theorem sliceAsMutPtrRange_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceAsMutPtrRange.Names) (pt : Ty) (sz al : Nat) (hb : SliceAsMutPtrRange.Body prog ns pt sz al sz) (hp : SliceAsMutPtrRange.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al)
    (n ks : Nat) (pa nI : Int) (hnI : nI = n) (pE : Int) (hpE : pE = pa + sz * nI) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      SliceRef sz al pre n (some (ks, pa)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks pa ++ ptrBytes ks pE).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks pa ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceAsMutPtrRange.slice_as_mut_ptr_range ns pt sz al sz) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hQ hkr
  subst hpE
  exact sliceAsMutPtrRange_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 acc cf callers nb ub c out
    (some (ks, pa)) n nI hk hslot hr h0 h1 hnI hQ (fun k a h => by cases h; exact hkr)

/-- `mutPtrSub_summary` of a slice in an allocation. -/
theorem mutPtrSub_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MutPtrSub.Names) (pt : Ty) (sz al : Nat) (hb : MutPtrSub.Body prog ns sz) (hp : MutPtrSub.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al)
    (n ks : Nat) (pa nI : Int) (hnI : nI = n) (pE pB m : Int) (hpE : pE = pa + sz * nI) (hpB : pB = pa + (sz * nI - sz * m)) (hm0 : 0 ≤ m) (hm1 : m ≤ nI) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      SliceRef sz al pre n (some (ks, pa)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks pB).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks pE).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes m, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (MutPtrSub.mut_ptr_sub ns sz) 4 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  subst hpE hpB
  exact mutPtrSub_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    (some (ks, pa)) n nI m hk hslot hr h0 h1 h2 hnI hQ (fun k a h => by cases h; exact hkr) hm0 hm1

/-- `fromRawPartsMut_summary` of a slice in an allocation. -/
theorem fromRawPartsMut_at (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromRawPartsMut.Names) (pt : Ty) (sz al : Nat) (hb : FromRawPartsMut.Body prog ns pt sz al sz al) (hp : FromRawPartsMut.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al)
    (n ks : Nat) (pa nI : Int) (hnI : nI = n) (hpa : 0 < pa) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      SliceRef sz al pre n (some (ks, pa)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks pa ++ (u64Bytes nI).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks pa).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nI, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (FromRawPartsMut.slice_from_raw_parts_mut ns pt sz al sz al) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hQ hkr
  exact fromRawPartsMut_summary o prog gp fp vp ns pt sz al hb hp hpt hsz hsa hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    (some (ks, pa)) n nI hk hslot hr h0 h1 h2 hnI hQ (fun k a h => by cases h; exact hkr) (fun k a h => by cases h; exact hpa)

end MiniRust.Library
