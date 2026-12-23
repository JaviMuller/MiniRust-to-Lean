import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.DropSliceNop
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.CallMem
import MiniRustLean.Proof.IntVar

/-!
# `Vec::<T>::truncate`, for every element type that owns nothing

To at most the length: the length changes, the buffer does not.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::truncate(&mut self, len)`.
minirust_generic_library VecTruncate from "rust/vec3.json" fn 13 also 33, 53 uses VecAsMutPtr, MutPtrAdd, DropSliceNop

/-- **`Vec::<T>::truncate(&mut self, len)`**, `len` at most the length, for a `T` that owns nothing: the length changes, the buffer
does not. -/
theorem vecTruncate_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecTruncate.Names) (pt : Ty) (sz al : Nat) (hb : VecTruncate.Body prog ns sz pt sz al) (hp : VecTruncate.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsa : sz % al = 0) (hal : ElemAlign al) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap n : Nat) (nI hi : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      nI = n →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) nI ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      n ≤ cap →
      0 ≤ hi →
      hi ≤ nI →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dl ++ vecHdr cap (vecPtr al p) hi ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes hi, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecTruncate.Vec_truncate ns sz pt sz al
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨8⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap n nI hi d hk hslot hr h0 h1 h2 hnI hX hdl hax hrk hxb hB hnc hi0 hi1
  subst hk
  minirust_open hb hp
  minirust_open h_VecAsMutPtr p_VecAsMutPtr
  minirust_open h_RawVecPtr p_RawVecPtr
  minirust_open h_MutPtrAdd p_MutPtrAdd
  minirust_open h_DropSliceNop p_DropSliceNop
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  have hcap : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hB.le
  have hn0 : 0 ≤ nI := by omega
  have hnI1 : nI < 9223372036854775808 := by omega
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    obtain rfl : nI = 0 := hnI
    obtain rfl : hi = 0 := by omega
    rw [List.set_of_getElem?_eq hX]
    simp only [vecPtr, vecPtrAt, vecAddr, vecHdr, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, vecHdr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 60
    minirust_return_unit
  · have hnc1 : nI ≤ cap := by omega
    clear hnI
    obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    have hxb0 : kx ≠ kb := hxb kb ab rfl
    have m0 : (0 : Int) ≤ sz * hi := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * hi + sz * (nI - hi) = sz * nI := by rw [← Int.mul_add]; congr 1; omega
    have m3 : (0 : Int) ≤ sz * (nI - hi) := Int.mul_nonneg (by omega) (by omega)
    have m4 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hc1
    have m5 : (ab + sz * hi) % al = 0 := by
      have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
      rw [Int.add_emod, hab1, Int.mul_emod, hsaI]; simp
    have m6 : (sz : Int) * nI ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have m7 : nI * (sz : Int) = sz * nI := Int.mul_comm ..
    have m8 : (0 : Int) ≤ sz * nI := Int.mul_nonneg (by omega) (by omega)
    have m9 : (nI - hi) * (sz : Int) = sz * (nI - hi) := Int.mul_comm ..
    have m10 : hi * (sz : Int) = sz * hi := Int.mul_comm ..
    have m12 : (ab + hi * (sz : Int)) % al = 0 := by rw [m10]; exact m5
    have m11 : (d.length : Int) = sz * cap := by rw [hdl']; push_cast; rfl
    simp only [vecPtr, vecPtrAt, vecAddr, vecHdr, u64Bytes, ptrBytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, vecPtr, vecPtrAt, vecAddr, vecHdr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 60
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ hrk.symm hR]
    refine ⟨_, _, _, ?_, rfl⟩
    simp

end MiniRust.Library
