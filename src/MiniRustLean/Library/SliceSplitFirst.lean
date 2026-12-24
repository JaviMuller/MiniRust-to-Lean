import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `<[T]>::split_first` and the `unwrap` of its result, for every element type

`split_first`: `Some((&s[0], &s[1..]))` of a slice that is not empty, else `None`; the memory does not change. The result is 24
bytes: the pointer to the first element, then the slice behind it. A null first pointer is `None`, the other 16 bytes are then
uninitialized.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<[T]>::split_first(&self)`.
minirust_generic_library SliceSplitFirst from "rust/slice2.json" fn 10 also 17, 23
-- `Option::<(&T, &[T])>::unwrap(self)`.
minirust_generic_library OptSplitUnwrap from "rust/slice2.json" fn 11 also 18, 24

/-- The first `m` elements behind the first `j` of a slice are a slice. -/
theorem _root_.MiniRust.SliceRef.part {sz al : Nat} {A : List Allocation} {n k : Nat} {a : Int} (hsa : sz % al = 0)
    (h : SliceRef sz al A n (some (k, a))) (j m : Nat) (hm : j + m ≤ n) : SliceRef sz al A m (some (k, a + sz * j)) := by
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, rfl, hal, ⟨h0, h1, h2⟩, hn⟩ := h
  have e1 : sz * (j + m) ≤ sz * n := Nat.mul_le_mul_left _ hm
  have e2 : sz * (j + m) = sz * j + sz * m := Nat.mul_add ..
  have l1 : (S.take (sz * j)).length = sz * j := by rw [List.length_take]; omega
  have l2 : ((S.drop (sz * j)).take (sz * m)).length = sz * m := by rw [List.length_take, List.length_drop]; omega
  have l3 : ((S.drop (sz * j)).drop (sz * m)).length = S.length - sz * j - sz * m := by rw [List.length_drop, List.length_drop]
  refine ⟨sa, als, kd, sl ++ S.take (sz * j), (S.drop (sz * j)).take (sz * m), (S.drop (sz * j)).drop (sz * m) ++ sr, ?_, l2, ?_, ?_, ⟨h0, h1, ?_⟩, by omega⟩
  · rw [hS]; congr 3
    conv => lhs; rw [← List.take_append_drop (sz * j) S, ← List.take_append_drop (sz * m) (S.drop (sz * j))]
    simp only [List.append_assoc]
  · rw [List.length_append, l1]; push_cast; omega
  · have hz : ((sz : Int) * j) % al = 0 := by
      have : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.mul_emod, this]; simp
    rw [Int.add_emod, hal, hz]; simp
  · simp only [List.length_append, l1, l2, l3]; omega

/-- **`<[T]>::split_first(&self)`** of a slice that is not empty: the pointer to its first element and the slice of the others. -/
theorem sliceSplitFirst_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceSplitFirst.Names) (pt : Ty) (sz al : Nat) (hb : SliceSplitFirst.Body prog ns pt sz al sz) (hp : SliceSplitFirst.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (a : Int) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      nI = n → 0 < n →
      SliceRef sz al pre n (some (ks, a)) →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks a ++ (ptrBytes ks (a + sz) ++ (u64Bytes (nI - 1)).toList)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceSplitFirst.slice_split_first ns pt sz al sz) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out ks a n nI hk hslot hr h0 h1 hnI hn0 hQ hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := hslot.elim24
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  simp only [T, x86_64] at hpt
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
  have hn3 : n < 9223372036854775808 := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
  have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
  have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
  have hnI0 : 1 ≤ nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  clear hnI
  have m1 : (sz : Int) + sz * (nI - 1) = sz * nI := by rw [Int.mul_sub]; omega
  have m3 : (nI - 1) * (sz : Int) = sz * (nI - 1) := Int.mul_comm _ _
  have m2 : (0 : Int) ≤ sz * (nI - 1) := Int.mul_nonneg (by omega) (by omega)
  have hel : (sa + sl.length + sz) % al = 0 := by
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, hsl, hsaI]; simp
  minirust_facts
  simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<[T]>::split_first(&self)`** of an empty slice: `None`. -/
theorem sliceSplitFirst_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceSplitFirst.Names) (pt : Ty) (sz al : Nat) (hb : SliceSplitFirst.Body prog ns pt sz al sz) (hp : SliceSplitFirst.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      
      SliceRef sz al pre 0 q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (List.replicate 8 (.Init 0 none) ++ List.replicate 16 .Uninit : Bytes).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes 0).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceSplitFirst.slice_split_first ns pt sz al sz) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out q hk hslot hr h0 h1 hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := hslot.elim24
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hkr : ks ≠ r := hqr _ _ rfl
    simp only [vecPtr, vecPtrAt] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

/-- **`Option::<(&T, &[T])>::unwrap(Some((x, s)))`** returns the pair. `None` panics and has no summary. -/
theorem optSplitUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptSplitUnwrap.Names) (sz al : Nat) (hb : OptSplitUnwrap.Body prog ns sz al) (hp : OptSplitUnwrap.Ptrs fp ns)
    (hsz : 0 < sz) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 24 →
      nI = n →
      SliceRef sz al pre 1 (some (kx, ax)) →
      kx ≠ r →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kx ax ++ (vecPtr al q ++ (u64Bytes nI).toList)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax ++ (vecPtr al q ++ (u64Bytes nI).toList)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptSplitUnwrap.Option_unwrap ns sz al) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax q n nI hk hslot hr h0 h1 hnI hX hxr hQ hqr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := hslot.elim24
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  obtain ⟨xa, xals, xkd, xl, X, xr, hXs, hXl, rfl, hxal, hxas, hxn⟩ := hX
  simp only [Nat.mul_one] at hXl hxn
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    simp only [vecPtr, vecPtrAt, vecAddr] at *
    try simp only [u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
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
    clear hnI
    have hkr : ks ≠ r := hqr _ _ rfl
    simp only [vecPtr, vecPtrAt] at *
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then minirust_exit

end MiniRust.Library
