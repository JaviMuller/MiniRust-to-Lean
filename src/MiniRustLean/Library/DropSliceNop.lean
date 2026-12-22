import MiniRustLean.Library.BundlesVec
import MiniRustLean.Proof.DropSlice
import MiniRustLean.Proof.BoxPayload

/-!
# `drop_in_place::<[T]>` for elements that own nothing

The drop of the elements in a `Vec<T>` with a `T` without drop glue: nothing happens.
The element type is described by its size `sz` and alignment `al`, the memory of the `Vec` by `vecHdr` and
`VecBuf` (`Proof/VecLayout.lean`). The `Vec` may lie anywhere in an allocation `kx` (`dl` before it, `dr` after
it): a local, a field, a box.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`drop_in_place::<[T]>` for a `T` that owns nothing** (`i64`, `char`, `Option<usize>`, …): the memory is unchanged.
For the first `n` elements of the buffer of a `Vec`. -/
theorem dropSliceNop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropSliceNop.Names) (pt : Ty) (sz al : Nat) (hb : DropSliceNop.Body prog ns pt sz al)
    (hp : DropSliceNop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0)
    (hal : ElemAlign al) (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes)
    (hB : VecBuf sz al pre cap p d) (hn0 : 0 ≤ n) (hnc : n ≤ cap) :
    DropsSliceTo o prog gp fp vp ns.ptr_drop_in_place (vecPtr al p) n pre pre := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, rfl, DropSliceNop.ptr_drop_in_place ns pt sz al, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl0 hslot hr hx0 hx1
  replace hB := hB.append L
  generalize pre ++ L = pre at *
  subst hk
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * n ≤ sz * cap := Int.mul_le_mul_of_nonneg_left hnc (by omega)
  have e5 : n ≤ sz * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hn0
    omega
  have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
  have e10 : (al : Int) % al = 0 := Int.emod_self
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [callFrame1, soloMachine] at ⊢
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_of_getElem?_eq hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp)
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_of_getElem?_eq hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp)

end MiniRust.Library
