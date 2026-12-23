import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `len`, `is_empty`, `iter` and `into_iter` of a slice, for every element type

A slice of `n` elements at `vecPtr al q` is described by `SliceRef` (`Proof/SliceRef.lean`): `q = none` is the dangling
pointer of an empty `Vec`, `q = some (k, a)` a place in allocation `k`, so a slice may be a part of a buffer. The length
is an integer `nI` with `nI = n`, which a caller's `u64Bytes` matches directly.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<[T]>::len(&self)`** of a slice of `n` elements. -/
theorem sliceLen_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceLen.Names) (pt : Ty) (sz al : Nat) (hb : SliceLen.Body prog ns pt sz al) (hp : SliceLen.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes nI) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceLen.slice_len ns pt sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q n nI hk hslot hr h0 h1 hnI hQ hqr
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
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have hnIs : Unit → _ := fun _ => hnI
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

/-- **`<[T]>::is_empty(&self)`** of a slice of `n` elements. -/
theorem sliceIsEmpty_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIsEmpty.Names) (pt : Ty) (sz al : Nat) (hb : SliceIsEmpty.Body prog ns pt sz al) (hp : SliceIsEmpty.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 16 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if nI = 0 then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIsEmpty.slice_is_empty ns pt sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q n nI hk hslot hr h0 h1 hnI hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceLen.slice_len]
    have hC := sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := none) (n := 0) (nI := 0)
    simp only [vecPtr, vecPtrAt, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have hnIs : Unit → _ := fun _ => hnI
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    by_cases hn0 : nI = 0
    · subst hn0
      minirust_facts
      simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to [SliceLen.slice_len]
      have hnI := hnIs ()
      minirust_call2 (sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (ks, sa + sl.length)) (n := n) (nI := 0)) entering 2
      clear hnI
      simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)
    · minirust_facts
      simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to [SliceLen.slice_len]
      have hnI := hnIs ()
      minirust_call2 (sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (ks, sa + sl.length)) (n := n) (nI := nI)) entering 2
      clear hnI
      simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

/-- **`<[T]>::iter(&self)`** of a slice of `n` elements: its start and end pointers. -/
theorem sliceIter_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIter.Names) (pt : Ty) (sz al : Nat) (hb : SliceIter.Body prog ns pt sz al sz) (hp : SliceIter.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al) :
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
          acc (callFrame1 (SliceIter.slice_iter ns pt sz al sz) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceLen.slice_len]
    have hC := sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := none) (n := 0) (nI := 0)
    simp only [vecPtr, vecPtrAt, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have hnIs : Unit → _ := fun _ => hnI
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceLen.slice_len]
    have hnI := hnIs ()
    minirust_call2 (sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt0 hsz hal (q := some (ks, sa + sl.length)) (n := n) (nI := nI)) entering 2
    clear hnI
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

/-- **`<&[T] as IntoIterator>::into_iter(self)`**: `sliceIter_summary`. -/
theorem sliceIntoIter_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIntoIter.Names) (pt : Ty) (sz al : Nat) (hb : SliceIntoIter.Body prog ns pt sz al sz) (hp : SliceIntoIter.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al) :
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
          acc (callFrame1 (SliceIntoIter.iter_into_iter ns pt sz al sz) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    have hC := sliceIter_summary o prog gp fp vp ns.SliceIter pt sz al h_SliceIter p_SliceIter hpt0 hsz hal (q := none) (n := 0) (nI := 0)
    simp only [vecPtr, vecPtrAt, u64Bytes_align hal, u64Bytes_zero] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)
  · have hQ0 := hQ
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hn3 : n < 9223372036854775808 := by
      have := Nat.le_mul_of_pos_left n hsz
      omega
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hnI0 : 0 ≤ nI := by omega
    have hnI1 : nI < 9223372036854775808 := by omega
    have hkr : ks ≠ r := hqr _ _ rfl
    have hnIs : Unit → _ := fun _ => hnI
    clear hnI
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [SliceIter.slice_iter]
    have hnI := hnIs ()
    minirust_call2 (sliceIter_summary o prog gp fp vp ns.SliceIter pt sz al h_SliceIter p_SliceIter hpt0 hsz hal (q := some (ks, sa + sl.length)) (n := n) (nI := nI)) entering 2
    clear hnI
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

end MiniRust.Library
