import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `<[T]>::get(i)` of a slice, for every element type

`slice::get::<usize>`: `Some` of the pointer to element `i` when `i` is below the length, else `None`; the memory does not change.
An option of a reference is a pointer, or null (`optPtrBytes`).

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `<[T]>::get::<usize>(&self, i)`.
minirust_generic_library SliceGet from "rust/vec5.json" fn 58 also 83, 108

/-- **`<[T]>::get(&self, i)`** in bounds: `Some` of the pointer to element `i`. -/
theorem sliceGet_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceGet.Names) (pt : Ty) (sz al : Nat) (hb : SliceGet.Body prog ns pt sz al) (hp : SliceGet.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (a : Int) (n : Nat) (nI i : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n (some (ks, a)) →
      ks ≠ r →
      0 ≤ i →
      i < nI →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes ks (a + sz * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SliceGet.slice_get ns pt sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks a n nI i hk hslot hr h0 h1 h2 hnI hQ hkr g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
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
  have hnI0 : 0 ≤ nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  clear hnI
  have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) g0
  have m1 : (sz : Int) * i + sz * (nI - i) = sz * nI := by rw [← Int.mul_add]; congr 1; omega
  have m2 : (sz : Int) * 1 ≤ sz * (nI - i) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have m4 : i * (sz : Int) = sz * i := Int.mul_comm _ _
  have hel : (sa + sl.length + sz * i) % al = 0 := by
    have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
    rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
  have hel' : (sa + sl.length + i * sz) % al = 0 := by rw [m4]; exact hel
  minirust_facts
  simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, ptrBytes, optPtrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then ((try simp only [Int.mul_comm i (sz : Int)] at ⊢); minirust_exit)

/-- **`<[T]>::get(&self, i)`** out of bounds: `None`. -/
theorem sliceGet_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceGet.Names) (pt : Ty) (sz al : Nat) (hb : SliceGet.Body prog ns pt sz al) (hp : SliceGet.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (n : Nat) (nI i : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      LocalAddr x2 8 8 →
      nI = n →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      0 ≤ i →
      nI ≤ i →
      i < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes nI).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := SliceGet.slice_get ns pt sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q n nI i hk hslot hr h0 h1 h2 hnI hQ hqr g0 g1 g2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  simp only [T, x86_64] at hpt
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
