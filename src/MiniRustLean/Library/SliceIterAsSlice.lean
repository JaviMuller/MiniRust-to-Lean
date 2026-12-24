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
import MiniRustLean.Library.SliceFromRawParts
import MiniRustLean.Library.NonNullOffsetFrom

/-!
# `slice::Iter::<T>::as_slice`

For an iterator that has yielded nothing.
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

/-- **`slice::Iter::<T>::as_slice(&self)`** of an iterator over the slice `q` of `n` elements that has yielded nothing. -/
theorem sliceIterAsSlice_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterAsSlice.Names) (pt : Ty) (sz al : Nat) (hb : SliceIterAsSlice.Body prog ns pt sz al sz al) (hp : SliceIterAsSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (q : Option (Nat × Int)) (n : Nat) (nI : Int),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      nI = n →
      pre[kx]? = some ⟨(vecPtr al q ++ vecPtrAt al q (sz * nI)).toArray, ax, 8, kd, true, ()⟩ →
      BoxAddr ax 16 →
      kx ≠ r →
      SliceRef sz al pre n q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecPtr al q ++ (u64Bytes nI).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterAsSlice.Iter_as_slice ns pt sz al sz al) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd q n nI hk hslot hr h0 h1 hnI hX hax hrk hQ hqr
  subst hk
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hszI : (0 : Int) < sz := by exact_mod_cast hsz
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    obtain rfl : nI = 0 := hnI
    have hz1 : Int.tmod 0 (sz : Int) = 0 := Int.zero_tmod _
    have hz2 : Int.tdiv 0 (sz : Int) = 0 := Int.zero_tdiv _
    have hz3 : (0 : Int) % sz = 0 := Int.zero_emod _
    have hz4 : (0 : Int) / sz = 0 := Int.zero_ediv _
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at *)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes] at *)
    minirust_facts
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [OffsetFrom.NonNull_offset_from_unsigned]
    have hnI2 : 0 = ((0 : Nat) : Int) := rfl
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out h0 h1 h2 h3 h4 h5 => offsetFrom_summary o prog gp fp vp ns.OffsetFrom sz al h_OffsetFrom p_OffsetFrom hsz hsz2 hal hsa pre k r raddr x0 x1 x2 acc cf callers nb ub c out none 0 0 h0 h1 h2 h3 h4 h5 hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [FromRawParts.slice_from_raw_parts]
    have hnI2 : 0 = ((0 : Nat) : Int) := rfl
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out h0 h1 h2 h3 h4 h5 => fromRawParts_summary o prog gp fp vp ns.FromRawParts pt sz al h_FromRawParts p_FromRawParts hpt hsz hsz2 hal hsa pre k r raddr x0 x1 x2 acc cf callers nb ub c out none 0 0 h0 h1 h2 h3 h4 h5 hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at hC)
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, List.length_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes, layoutBytes] at ⊢)
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_run 24 then ((try simp only [hz1, hz2, hz3, hz4, Int.zero_emod, Int.zero_ediv, Int.zero_mul, Int.zero_add, Int.add_zero, Int.toNat_zero, Nat.zero_mod, Nat.zero_div] at ⊢); fold_exit)
  · have hQ0 := hQ
    have hnIs : Unit → _ := fun _ => hnI
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hQ
    have hSl : (S.length : Int) = sz * nI := by rw [hnI]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * nI < 9223372036854775808 := by rw [hnI]; exact_mod_cast Nat.lt_succ_of_le hszn
    have hnI0 : 0 ≤ nI := by omega
    have hnn : nI ≤ sz * nI := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) hnI0
      omega
    have hdiv : (sz : Int) * nI / sz = nI := Int.mul_ediv_cancel_left _ (by omega)
    have hmod : (sz : Int) * nI % sz = 0 := Int.mul_emod_right _ _
    have hdivt : ((sz : Int) * nI).tdiv sz = nI := Int.mul_tdiv_cancel_left _ (by omega)
    have hmodt : ((sz : Int) * nI).tmod sz = 0 := Int.mul_tmod_right _ _
    have hcomm : nI * (sz : Int) = sz * nI := Int.mul_comm _ _
    have hkr : ks ≠ r := hqr _ _ rfl
    obtain ⟨has0, has1, has2⟩ := has
    clear hnI hSl0 hszn
    simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at *
    minirust_facts
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [OffsetFrom.NonNull_offset_from_unsigned]
    have hnI2 : nI = ((n : Nat) : Int) := hnIs ()
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out h0 h1 h2 h3 h4 h5 => offsetFrom_summary o prog gp fp vp ns.OffsetFrom sz al h_OffsetFrom p_OffsetFrom hsz hsz2 hal hsa pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa + sl.length)) n nI h0 h1 h2 h3 h4 h5 hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC hnI2
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_steps_to [FromRawParts.slice_from_raw_parts]
    have hnI2 : nI = ((n : Nat) : Int) := hnIs ()
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out h0 h1 h2 h3 h4 h5 => fromRawParts_summary o prog gp fp vp ns.FromRawParts pt sz al h_FromRawParts p_FromRawParts hpt hsz hsz2 hal hsa pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (ks, sa + sl.length)) n nI h0 h1 h2 h3 h4 h5 hnI2
    (try simp only [intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.length_nil, Int.natCast_zero, Int.add_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at hC)
    minirust_call2 hC entering 3
    clear hC hnI2
    (try simp only [callFrame3, callFrame2, callFrame1, soloMachine, intoIterV, vecHdr, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    minirust_run 24 then ((try simp only [Int.mul_comm nI (sz : Int)] at ⊢); fold_exit)

end MiniRust.Library
