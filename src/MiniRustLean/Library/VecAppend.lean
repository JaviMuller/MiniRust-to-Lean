import MiniRustLean.Library.BundlesExtend
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecExtendGrow
import MiniRustLean.Library.CopyFromSlice
import MiniRustLean.Library.SliceSwap
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import MiniRustLean.Proof.ClosureCall

/-!
# `Vec::append_elements`

The copy behind both `extend_from_slice` and `extend::<Vec<T>>`, for no elements and for elements that fit into the capacity.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`Vec::<T>::append_elements(&mut self, other)`** of no elements: nothing changes. -/
theorem appendElements_zero (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len : Nat) (hlM : (len : Int) ≤ M) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (q : Option (Nat × Int)),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al p) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      0 < vecAddr al p → vecAddr al p < 18446744073709551616 →
      0 < vecAddr al q → vecAddr al q < 18446744073709551616 →
      (cap : Int) ≤ 9223372036854775807 →
      len ≤ cap →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr al q ++ (u64Bytes (0 : Nat)).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (AppendElements.Vec_append_elements ns M sz al M2) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap q hk hslot hr h0 h1 h2 hX hdl hax hrk hp0 hp1 hq0 hq1 hc2 hle
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hlM0 := Int.natCast_nonneg len
  have hLen := fun (hl64 : (len : Int) < 18446744073709551616) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap (len : Int)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 hlM0 hlM hl64
  replace hLen := hLen (by omega)
  have hXs : Unit → _ := fun _ => hX
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ : ∃ q0 q1 q2 q3 q4 q5 q6 q7, vecPtr al p = [q0, q1, q2, q3, q4, q5, q6, q7] := by
    match vecPtr al p, vecPtr_length al p with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  simp only [vecHdr, hq, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  rcases q with _ | ⟨kq, aq⟩
  all_goals
    simp only [vecAddr] at hq0 hq1
    (try simp only [vecPtr, vecPtrAt, vecAddr, Int.natCast_zero, Int.mul_zero, Int.add_zero, u64Bytes_align hal, u64Bytes_zero, alignBytes] at ⊢)
    minirust_facts
    simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    have hX2 := hXs ()
    have hRes := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 => vecReserve_summary o prog gp fp vp ns.VecReserve sz al h_VecReserve p_VecReserve hsz hsz2 hal len ((0 : Nat) : Int) (by omega) (by omega)
      pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr p cap g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hp0 hp1 hc2 (by omega)
    simp only [Int.natCast_zero, u64Bytes_zero] at hRes
    minirust_call2 hRes entering 3
    clear hRes
    clear hX2
    simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    have hX2 := hXs ()
    minirust_call2 hLen entering 2
    clear hX2
    simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts

/-- **`Vec::<T>::append_elements(&mut self, other)`** with room for the `n` elements of `ds` from offset `a` on: they are copied behind the `len` elements of the
buffer `kb`, whose bytes are `d`. -/
theorem appendElements_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : AppendElements.Names) (sz al : Nat) (M M2 : Int) (hb : AppendElements.Body prog ns M sz al M2) (hp : AppendElements.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (len n : Nat) (hn : 0 < n) (hlM : (len : Int) ≤ M) (hnM : (n : Int) ≤ M2) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int) (cap : Nat) (d : Bytes)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (ds : Bytes) (a : Nat) (ps : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 16 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) len ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 24 + dr.length) →
      kx ≠ r →
      kx ≠ kb →
      VecBuf sz al pre cap (some (kb, ab)) d →
      len + n ≤ cap →
      pre[ks]? = some ⟨ds.toArray, sa, als, kks, true, ()⟩ →
      ps = sa + a →
      a + sz * n ≤ ds.length →
      ps % al = 0 →
      LocalAddr sa 1 ds.length →
      ks ≠ kx → ks ≠ r →
      ks ≠ kb →
      (ab + sz * len + sz * n ≤ ps ∨ ps + sz * n ≤ ab + sz * len) →
      Reaches o (CallExit prog gp fp vp ((pre.set kb ⟨(d.take (sz * len) ++ ((ds.drop a).take (sz * n) ++ d.drop (sz * len + sz * n))).toArray, ab, al, .Heap, true, ()⟩).set kx
          ⟨(dl ++ vecHdr cap (vecPtr al (some (kb, ab))) (len + n : Nat) ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks ps ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (AppendElements.Vec_append_elements ns M sz al M2) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab cap d ks sa als kks ds a ps hk hslot hr h0 h1 h2 hX hdl hax hrk hxb hB hnc hS hps hsl hsm hsa2 hsx hsr hsb hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hlM0 := Int.natCast_nonneg len
  have hLen := fun (hl64 : (len : Int) < 18446744073709551616) pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    vecLen_summary o prog gp fp vp ns.VecLen M h_VecLen p_VecLen al pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr p cap (len : Int)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 hlM0 hlM hl64
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  have hoff : ((len : Nat) : Int) * (sz : Nat) = ((sz * len : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hos : sz * len + sz * n ≤ sz * cap := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left sz hnc
  have hoa : sz * len % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := id hB
  have hrb : r ≠ kb := by
    rintro rfl
    rw [hK] at hR
    simp at hR
  replace hLen := hLen (by omega)
  have hXs : Unit → _ := fun _ => hX
  simp only [vecHdr, vecPtr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  have hel : (ab + (sz * len : Nat)) % al = 0 := by
    have h : ((sz * len : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, hab.1, h]; simp
  have hL0 : 0 < sz * n := Nat.mul_pos hsz hn
  have hnL : n ≤ sz * n := Nat.le_mul_of_pos_left n hsz
  have hLc : ((sz * n : Nat) : Int) = sz * (n : Int) := by push_cast; rfl
  have hov' : ab + (sz * len : Nat) + (sz * n : Nat) ≤ ps ∨ ps + (sz * n : Nat) ≤ ab + (sz * len : Nat) := by push_cast; exact hov
  clear hov
  have hpa0 : 0 < vecAddr al (some (kb, ab)) := hab.2.1
  have hpa1 : vecAddr al (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; show ab < _; omega
  have hsm2 : (sa + (a : Int)) % al = 0 := hps ▸ hsm
  have hab1 : LocalAddr ab 1 d.length := ⟨by omega, hab.2.1, hab.2.2⟩
  generalize sz * n = L at *
  generalize sz * len = off at *
  minirust_facts
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecReserve.Vec_reserve]
  have hX2 := hXs ()
  minirust_call2 (vecReserve_summary o prog gp fp vp ns.VecReserve sz al h_VecReserve p_VecReserve hsz hsz2 hal len n (by omega) (by omega)) entering 3
  clear hX2
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecLen.Vec_len]
  have hX2 := hXs ()
  minirust_call2 hLen entering 2
  clear hX2
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  have hX2 := hXs ()
  minirust_call2 (vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr al) entering 2
  clear hX2
  simp only [soloMachine, vecPtr, u64Bytes, ptrBytes] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd sz h_MutPtrAdd p_MutPtrAdd al hal len off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  minirust_call2 (copyNonoverlapping_at o prog gp fp vp ns.CopyNonoverlapping sz al M2 h_CopyNonoverlapping p_CopyNonoverlapping hsz hal n (by omega) hnM L hLc (by omega) a off) entering 4
  simp only [callFrame2, callFrame1, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_facts
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [set_slot_self (A := List.set _ _ _) ((List.getElem?_set_ne hrk).trans ((List.getElem?_set_ne (Ne.symm hrb)).trans hR))]
  simp only [vecHdr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

end MiniRust.Library
