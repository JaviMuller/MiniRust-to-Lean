import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall
import MiniRustLean.Library.IntoIterParts

/-!
# `vec::IntoIter::<T>::forget_remaining_elements_and_dealloc`

The buffer is freed, no element is dropped.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- The callee's return: the machine without unfolding anything, then the dead allocations. -/
local macro "fold_exit" : tactic => `(tactic| (
    first
      | minirust_exit
      | (refine Reaches.here (M := BasicMemory) ?_
         unfold CallExit
         try simp only [List.append_assoc]
         refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
         case heq => first | rfl | (congr 1 <;> rfl)
         case hj => minirust_junk_parts)))

/-- **`IntoIter::<T>::forget_remaining_elements_and_dealloc(self)`**: the buffer is freed, nothing is dropped. -/
theorem intoIterForget_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IntoIterForget.Names) (sz al : Nat) (hb : IntoIterForget.Body prog ns sz al) (hp : IntoIterForget.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 32 →
      VecBuf sz al pre cap p d →
      n ≤ cap →
      Reaches o (CallExit prog gp fp vp (vecFree pre al p d) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(intoIterV sz al p cap n).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IntoIterForget.IntoIter_forget_remaining_elements_and_dealloc ns sz al) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out p cap n d hk hslot hr h0 h1 hB hnc
  have hbr := fun kb ab h => (hB.ne_slot hslot kb ab h).symm
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hB0 := hB
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have e2 : sz * cap ≤ 9223372036854775807 := hB.le
  have e3 : d.length = sz * cap := hB.length
  have e7 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) e2
  have e4 : sz * n ≤ sz * cap := Nat.mul_le_mul_left sz hnc
  have e5 : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have e6 : (n : Int) * (sz : Int) = ((sz * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have e6' : (sz : Int) * (n : Int) = ((sz * n : Nat) : Int) := by push_cast; rfl
  have e10 : (al : Int) % al = 0 := Int.emod_self
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : n = 0 := by omega
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    minirust_steps_to [RawVecFromNonNull.RawVec_from_nonnull_in]
    have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 => rawVecFromNonNull_summary o prog gp fp vp ns.RawVecFromNonNull sz al h_RawVecFromNonNull p_RawVecFromNonNull hsz hsz2 hal hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out none 0 g1 g2 g3 g4 g5 g6 g7 (by omega) (by omega) (by simp only [vecAddr]; omega) (by simp only [vecAddr]; omega)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 4
    clear hC
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [RawVecDealloc.RawVecInner_deallocate]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd => rawVecDealloc_summary o prog gp fp vp ns.RawVecDealloc h_RawVecDealloc p_RawVecDealloc sz al hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd [] [] none 0 []
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecFree] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts
  · obtain ⟨hc0, hc1, hK, ⟨hab1, hab2, hab3⟩, hdl'⟩ := hB
    simp only [callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    minirust_steps_to [RawVecFromNonNull.RawVec_from_nonnull_in]
    have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 => rawVecFromNonNull_summary o prog gp fp vp ns.RawVecFromNonNull sz al h_RawVecFromNonNull p_RawVecFromNonNull hsz hsz2 hal hsa pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out (some (kb, ab)) (cap : Int) g1 g2 g3 g4 g5 g6 g7 (by omega) (by omega) (by simp only [vecAddr]; omega) (by simp only [vecAddr]; omega)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 4
    clear hC
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [RawVecDealloc.RawVecInner_deallocate]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd => rawVecDealloc_summary o prog gp fp vp ns.RawVecDealloc h_RawVecDealloc p_RawVecDealloc sz al hsz hsz2 hal pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd [] [] (some (kb, ab)) cap d
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC
    simp only [soloMachine, vecFree] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk (by first | (rw [List.getElem?_set_ne (hbr kb ab rfl)]; exact hR) | (rw [List.getElem?_set_ne (hbr kb ab rfl).symm]; exact hR)) ?_
    minirust_junk_parts

end MiniRust.Library
