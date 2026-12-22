import MiniRustLean.Library.Vec
import MiniRustLean.Library.RawVecDealloc
import MiniRustLean.Proof.DropSlice

/-!
# `drop_in_place::<Vec<T>>`, for every `T`

The drop of a `Vec` is the drop of its elements, a hypothesis (`DropsSliceTo`, `Proof/DropSlice.lean`) that the
glue of a concrete `T` proves, and the free of the buffer.
The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- The dangling pointer of a `Vec` as the bytes of an alignment. -/
theorem u64Bytes_align {al : Nat} (h : ElemAlign al) : (u64Bytes al).toList = alignBytes al := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem u64Bytes_zero : (u64Bytes 0).toList = List.replicate 8 (.Init 0 none) := by decide


/-- **`drop_in_place::<Vec<T>>`**: the drop of the elements (`DropsSliceTo`: what `drop_in_place::<[T]>` does, which
depends on `T`), then the buffer is freed. The `Vec` is at offset `dl.length` of allocation `kx`, before and after the
drop of the elements. -/
theorem dropVec (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropVec.Names) (sz al : Nat) (hb : DropVec.Body prog ns sz al) (hp : DropVec.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (kx : Nat) (ax : Int) (kd kd' : AllocationKind) (dl dr dl' dr' : Bytes) (pre m1 : List Allocation)
    (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) n ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hX1 : m1[kx]? = some ⟨(dl' ++ vecHdr cap (vecPtr al p) n ++ dr').toArray, ax, 8, kd', true, ()⟩)
    (hll : dl'.length = dl.length) (hlr : dr'.length = dr.length)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 24 + dr.length))
    (hxn : ∀ kb ab, p = some (kb, ab) → kx ≠ kb) (hn0 : 0 ≤ n) (hnc : n ≤ cap)
    (hB : VecBuf sz al m1 cap p d)
    (hd : DropsSliceTo o prog gp fp vp ns.ptr_drop_in_place_103 (vecPtr al p) n pre m1) :
    DropsTo o prog gp fp vp ns.ptr_drop_in_place kx (ax + dl.length) pre (vecFree m1 al p d) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, by simp [hd.length_eq],
    DropVec.ptr_drop_in_place ns sz al, _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (cap : Int) ≤ sz * cap := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cap by omega)
    omega
  have hp0 : 0 < vecAddr al p := by rcases p with _ | ⟨kb, ab⟩ <;> [exact e0; exact hB.2.2.2.1.2.1]
  have hp1 : vecAddr al p < 18446744073709551616 := by
    rcases p with _ | ⟨kb, ab⟩ <;> [(show (al : Int) < _; omega); (have := hB.2.2.2.1.2.2; show ab < _; omega)]
  have hbl : ∀ kb ab, p = some (kb, ab) → kb < m1.length := by
    rintro kb ab rfl
    exact (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  replace hd := hd.append L
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hX1 := getElem?_append_of_some (l₂ := L) hX1
  have hfr : vecFree m1 al p d ++ L = vecFree (m1 ++ L) al p d := by
    rcases p with _ | ⟨kb, ab⟩
    · rfl
    · exact (List.set_append_left _ _ (hbl kb ab rfl)).symm
  rw [hfr]
  replace hB := hB.append L
  generalize pre ++ L = pre at *
  generalize m1 ++ L = m1 at *
  subst hk
  obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
  have hax2 : BoxAddr ax (dl'.length + 16 + ((u64Bytes n).toList ++ dr').length) := by
    have : ((u64Bytes n).toList ++ dr').length = 8 + dr'.length := by simp [u64Bytes]; omega
    rw [this, hll, hlr]; convert hax using 1; omega
  have hdl2 : dl'.length % 8 = 0 := by omega
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al) entering 2
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [vecPtr, u64Bytes_align hal, u64Bytes_zero, List.replicate_succ, List.replicate_zero] at hc1
    simp only [soloMachine, vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    have hX2 : m1[kx]? = some ⟨(dl' ++ (u64Bytes (0 : Nat)).toList ++ vecPtr al none ++ ((u64Bytes 0).toList ++ dr')).toArray,
        ax, 8, kd', true, ()⟩ := by rw [hX1]; simp [vecHdr, vecPtr, u64Bytes_align hal, u64Bytes_zero, u64Bytes, alignBytes, ptrBytes]
    minirust_facts
    simp only [← List.append_assoc] at hc1
    minirust_steps_to_top [MiniRust.sliceGlueFn]
    minirust_call2 hc1 entering 2
    have hB0 : VecBuf sz al m1 0 none [] := ⟨rfl, rfl⟩
    simp only [soloMachine, ← hlen1, ← hll] at ⊢
    minirust_steps_to [RawVecDealloc.RawVecInner_deallocate]
    minirust_call2 (rawVecDealloc_summary o prog gp fp vp ns.RawVecDealloc h_RawVecDealloc p_RawVecDealloc sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, vecFree] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      repeat' apply And.intro
      all_goals assumption)
  · have hB0 := hB
    obtain ⟨hc0, hc1', hK, hab, hdl'⟩ := hB
    simp only [vecPtr] at hc1
    have hxn := hxn kb ab rfl
    have hbl := hbl kb ab rfl
    simp only [soloMachine, vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    have hX2 : m1[kx]? = some ⟨(dl' ++ (u64Bytes cap).toList ++ vecPtr al (some (kb, ab)) ++ ((u64Bytes n).toList ++ dr')).toArray,
        ax, 8, kd', true, ()⟩ := by rw [hX1]; simp [vecHdr, vecPtr, u64Bytes_align hal, u64Bytes_zero, u64Bytes, alignBytes, ptrBytes]
    minirust_facts
    simp only [← List.append_assoc] at hc1
    minirust_steps_to_top [MiniRust.sliceGlueFn]
    minirust_call2 hc1 entering 2
    simp only [soloMachine, ← hlen1, ← hll] at ⊢
    minirust_steps_to [RawVecDealloc.RawVecInner_deallocate]
    minirust_call2 (rawVecDealloc_summary o prog gp fp vp ns.RawVecDealloc h_RawVecDealloc p_RawVecDealloc sz al hsz hsz2 hal) entering 3
    simp only [soloMachine, vecFree] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        true_and]
      repeat' apply And.intro
      all_goals assumption)

end MiniRust.Library
