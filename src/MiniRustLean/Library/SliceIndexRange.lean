import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `&s[lo..hi]` and `&mut s[lo..hi]` of a slice, for every element type

`<[T] as Index<Range<usize>>>::index` and `IndexMut`'s `index_mut`, for bounds within the slice: the pointer to element `lo` and the
length, as the result `SliceRef` of a part of the same allocation; the memory does not change.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<[T] as Index<Range<usize>>>::index(self, lo..hi)`** in bounds: the slice of those elements. -/
theorem sliceIndexRange_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIndexRange.Names) (pt : Ty) (sz al : Nat) (hb : SliceIndexRange.Body prog ns pt sz al sz) (hp : SliceIndexRange.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (lo hi : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ lo →
      lo ≤ hi →
      hi ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtrAt al q (sz * lo) ++ (u64Bytes (hi - lo)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes lo ++ u64Bytes hi), x2, 8, .Stack, true, ()⟩])
          acc ({ func := SliceIndexRange.index_index ns pt sz al sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI lo hi hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 g2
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
    obtain rfl : hi = 0 := by omega
    obtain rfl : lo = 0 := by omega
    simp only [Int.mul_zero, Int.sub_zero, Int.add_zero] at *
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
    have m0 : (0 : Int) ≤ sz * lo := Int.mul_nonneg (by omega) g0
    have m1 : (sz : Int) * lo + sz * (hi - lo) = sz * hi := by rw [← Int.mul_add]; congr 1; omega
    have m2 : (sz : Int) * hi ≤ sz * nI := Int.mul_le_mul_of_nonneg_left g2 (by omega)
    have m3 : (0 : Int) ≤ sz * (hi - lo) := Int.mul_nonneg (by omega) (by omega)
    have m4 : lo * (sz : Int) = sz * lo := Int.mul_comm _ _
    have m5 : (hi - lo) * (sz : Int) = sz * (hi - lo) := Int.mul_comm _ _
    have hel : (sa + sl.length + sz * lo) % al = 0 := by
      have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hel' : (sa + sl.length + lo * sz) % al = 0 := by rw [m4]; exact hel
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

/-- **`<[T] as IndexMut<Range<usize>>>::index_mut(self, lo..hi)`** in bounds: the slice of those elements. -/
theorem sliceIndexMutRange_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIndexMutRange.Names) (pt : Ty) (sz al : Nat) (hb : SliceIndexMutRange.Body prog ns pt sz al sz) (hp : SliceIndexMutRange.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI : Int) (lo hi : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 16 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ lo →
      lo ≤ hi →
      hi ≤ nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtrAt al q (sz * lo) ++ (u64Bytes (hi - lo)).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes lo ++ u64Bytes hi), x2, 8, .Stack, true, ()⟩])
          acc ({ func := SliceIndexMutRange.index_index_mut ns pt sz al sz
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI lo hi hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 g2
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
    obtain rfl : hi = 0 := by omega
    obtain rfl : lo = 0 := by omega
    simp only [Int.mul_zero, Int.sub_zero, Int.add_zero] at *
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
    have m0 : (0 : Int) ≤ sz * lo := Int.mul_nonneg (by omega) g0
    have m1 : (sz : Int) * lo + sz * (hi - lo) = sz * hi := by rw [← Int.mul_add]; congr 1; omega
    have m2 : (sz : Int) * hi ≤ sz * nI := Int.mul_le_mul_of_nonneg_left g2 (by omega)
    have m3 : (0 : Int) ≤ sz * (hi - lo) := Int.mul_nonneg (by omega) (by omega)
    have m4 : lo * (sz : Int) = sz * lo := Int.mul_comm _ _
    have m5 : (hi - lo) * (sz : Int) = sz * (hi - lo) := Int.mul_comm _ _
    have hel : (sa + sl.length + sz * lo) % al = 0 := by
      have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hel' : (sa + sl.length + lo * sz) % al = 0 := by rw [m4]; exact hel
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); (try simp only [Int.mul_comm lo (sz : Int)] at ⊢); minirust_exit)

end MiniRust.Library
