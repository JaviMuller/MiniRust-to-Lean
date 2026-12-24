import MiniRustLean.Library.ExtendNext
import MiniRustLean.Library.MapCollect
import MiniRustLean.Library.VecToVec
/-!
# `iter.collect::<Vec<i64>>()` of an iterator without an exact length

The first element by `next`, the capacity from `size_hint`, the others by `extend_desugared`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `fromIterNext_summary` of an iterator without elements (the first `next` gives `None`): the empty `Vec`, without a buffer. -/
theorem fromIterNext_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (ib ib1 : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hnx : NextTo o prog gp fp vp ns.StepBy_next isz 8 optI64V ib pre noneI64 ib1) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 isz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromIterNext.Vec_from_iter ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hv : vecHdr 0 (vecPtr 8 none) 0 = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 8 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  have hW := vecNew_summary o prog gp fp vp ns.VecNew 8 h_VecNew p_VecNew (by simp [ElemAlign])
  simp only [hv, List.toList_toArray] at hW ⊢
  clear hv
  obtain ⟨hl1, ⟨pn, hpn⟩, _, lsn, bln, stn, rfl, hnn, HN⟩ := hnx
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  dsimp only [mapV, optI64V] at *
  simp only [FnIn, FnAt, Map.get?] at hpn hnn
  subst hib
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call' HN entering 2
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecNew.Vec_new]
  minirust_call2 hW entering 1
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

local macro "minirust_call_vec " h:term " entering " k:num : tactic => `(tactic| (
    minirust_split_allocs $k
    apply Reaches.call
    case hd => minirust_depth_le
    case summary =>
      apply $h <;> try minirust_call_side
      all_goals first
        | minirust_call_side
        | (simp only [vecHdr, vecPtr, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
            List.append_nil]; minirust_call_side)
    intro _ hexit
    first | unfold CallExit at hexit | unfold CallExitZ at hexit
    obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
    subst hm
    have hnoheap := CallExit.junk_noHeap hjunk))

/-- The last byte of an `i64` in the form that its decoding takes. -/
@[local minirust_simps] theorem emod_top_byte (x : Int) :
    (x % 18446744073709551616).toNat / 72057594037927936 % 256 = (x % 18446744073709551616).toNat / 72057594037927936 := Nat.mod_eq_of_lt (by omega)

/-- **`SpecFromIterNested::from_iter`** of an iterator without an exact length: `next` gives `g 0`, then `size_hint` the lower bound `m`, then `next` gives
`g 1`, …, `g j`; the capacity `max(4, m + 1)` suffices for them. -/
theorem fromIterNext_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (ib ib1 : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hnx : NextTo o prog gp fp vp ns.StepBy_next isz 8 optI64V ib pre (someI64 (g 0)) ib1)
    (hg : I64 (g 0)) (vI1 : Val BasicMemory) (hI1 : TypedAt pre (mapV mf isz).ty vI1 ib1) (m j cap : Nat) (hcap : cap = max 4 (m + 1)) (hj : 1 + j ≤ cap)
    (hc2 : 8 * cap ≤ 9223372036854775800)
    (hh : RefCallIn o prog gp fp vp ns.StepBy_size_hint isz 8 hintV ib1 pre (hintBytes m))
    (hrow : NextRow o prog gp fp vp ns.ExtendNext.StepBy_next isz 8 (mapV mf isz).ty g pre j 1 ib1) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 isz →
      Reaches o (fun mc => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * cap < 18446744073709551616 ∧ Fresh pre an (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (vecPtr 8 (some (kn, an))) (1 + j : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(elemsI64 g 0 (1 + j) ++ List.replicate (8 * (cap - (1 + j))) (AbstractByte.Uninit (Provenance := BasicProvenance))).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out mc)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FromIterNext.Vec_from_iter ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hI1' := hI1
  obtain ⟨hl1, ⟨pn, hpn⟩, _, lsn, bln, stn, rfl, hnn, HN⟩ := hnx
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh.call
  have hS := fun (L : List Allocation) => specExtendNext o prog gp fp vp ns isz mf hb0 hp0 his his2 his8 g pre j 1 ib1 (hl1.trans hib) vI1 hI1' hrow L
  clear hrow hh hI1'
  have hcm : max (4 : Int) ((m : Int) + 1) = cap := by omega
  have hc4 : 4 ≤ cap ∧ m + 1 ≤ cap := by omega
  clear hcap
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne1 : ib1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hI1
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  obtain ⟨hg0, hg1⟩ := I64.bounds hg
  dsimp only [mapV, hintV, optI64V] at *
  simp only [FnIn, FnAt, Map.get?] at hpn hnn hph hnh
  subst hib
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call' HN entering 2
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_block 3 0
  clear HN hdec henc hchk habi hret hne
  generalize ib.length = isz at *
  subst hl1
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 HH entering 2
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call2 (cmpMax_summary o prog gp fp vp ns.CmpMax h_CmpMax p_CmpMax 4 (m + 1) (by omega) (by omega) (by omega) (by omega)) entering 3
  simp only [hcm] at ⊢
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [VecWithCapacity.Vec_with_capacity]
  minirust_call_h (vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity 8 8 (by omega) (by omega) (by simp [ElemAlign]) h_VecWithCapacity p_VecWithCapacity cap (by omega) (by omega)) entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp at hkn
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  -- the buffer with the first element, and with all of them
  have hel : (i64Bytes (g 0)).length = 8 := rfl
  have hloc : LocalAddr an 8 (8 * cap) := ⟨ha0, ha1, by omega⟩
  have HW := fun (K : Nat) (P : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 =>
    ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by omega) (by omega) (by simp [ElemAlign]) (.Int (g 0)) (i64Bytes (g 0)) hel 0
      P k r raddr x0 x1 x2 acc cf callers nb ub c out K an .Heap (List.replicate (8 * cap) .Uninit) h1 h2 h3 h4 h5 h6 (TypedAt.int _ (encodeInt_i64 hg) (by decide))
  obtain ⟨d1, hd1⟩ : ∃ d1 : Bytes, d1 = (List.replicate (8 * cap) .Uninit).take 0 ++ (i64Bytes (g 0) ++ (List.replicate (8 * cap) .Uninit).drop (0 + 8)) := ⟨_, rfl⟩
  have hd1l : d1.length = 8 * cap := by rw [hd1]; simp [hel]; omega
  simp only [← hd1, Int.natCast_zero, Int.add_zero] at HW
  have hloc1 : LocalAddr an 8 (List.replicate (8 * cap) (AbstractByte.Uninit : AbstractByte BasicProvenance)).length := by rw [List.length_replicate]; exact hloc
  have HE := fun (K : Nat) (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    hS L k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax K an cap 1 d1
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hloc hd1l hj (by omega)
  obtain ⟨d2, hd2⟩ : ∃ d2 : Bytes, d2 = d1.take (8 * 1) ++ (elemsI64 g 1 j ++ d1.drop (8 * 1 + 8 * j)) := ⟨_, rfl⟩
  simp only [extended, ← hd2] at HE
  have hd2e : d2 = elemsI64 g 0 (1 + j) ++ List.replicate (8 * (cap - (1 + j))) .Uninit := by
    rw [hd2, hd1, Nat.add_comm 1 j, elemsI64, List.take_zero, List.nil_append, List.take_append_of_le_length (by rw [hel]), List.take_of_length_le (by rw [hel]),
      List.drop_append, List.drop_of_length_le (by rw [hel]; omega), List.nil_append, List.drop_drop, List.drop_replicate, List.append_assoc, hel,
      show 8 * cap - (0 + 8 + (8 * 1 + 8 * j - 8)) = 8 * (cap - (j + 1)) by omega]
  have hd2l : d2.length = 8 * cap := by rw [hd2e]; simp [elemsI64_length]; omega
  clear hd1 hd2 hd1l
  have HA := fun (K : Nat) (P : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) =>
    vecAsMutPtr_local_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 P k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack (some (K, an)) cap 0
  have HL := fun (K : Nat) (P : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) =>
    vecSetLen_local_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 P k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax .Stack (some (K, an)) cap 0 1
  simp only [Nat.cast_ofNat] at HL
  have hcc : (8 * (cap : Int)).toNat = 8 * cap := by omega
  simp only [hcc] at ⊢
  clear hcc
  obtain ⟨K, hK⟩ : ∃ K : Nat, K = kn := ⟨_, rfl⟩
  have hKp : pre.length ≤ K := by omega
  replace HE := HE kn
  subst hkn
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
  minirust_call_vec HA entering 2
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call_vec HW entering 3
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_steps_to [SetLen.Vec_set_len]
  minirust_call_vec HL entering 3
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_steps_to [FromIterNext.Vec_spec_extend]
  minirust_call_vec HE entering 3
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_store
  minirust_run 24
  (try simp only [hd2e] at ⊢)
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨K, an, hKp, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  subst hK
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup

/-- `NextRow` in a memory that starts with the caller's. -/
theorem NextRow.append {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {isz ia : Nat} {t : Ty} {g : Nat → Int} {pre : List Allocation} (A : List Allocation) :
    ∀ {j i : Nat} {ib : Bytes}, NextRow o prog gp fp vp n isz ia t g pre j i ib → NextRow o prog gp fp vp n isz ia t g (pre ++ A) j i ib
  | 0, _, _, ⟨ib', h⟩ => ⟨ib', h.append A⟩
  | _ + 1, _, _, ⟨ib1, h, hg, ⟨v, hv⟩, hr⟩ => ⟨ib1, h.append A, hg, ⟨v, hv.append A⟩, NextRow.append A hr⟩

/-- `collectNext_summary` of an iterator without elements: the empty `Vec`, without a buffer. -/
theorem collectNext_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CollectNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : CollectNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : CollectNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (ib ib1 : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hnx : NextTo o prog gp fp vp ns.FromIterNext.StepBy_next isz 8 optI64V ib pre noneI64 ib1) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 isz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hv : vecHdr 0 (vecPtr 8 none) 0 = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 8 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  have hI0 := hI
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  have H := fun (L : List Allocation) => fromIterNext_zero_summary o prog gp fp vp ns.FromIterNext isz mf h_FromIterNext p_FromIterNext his his2 his8 g (pre ++ L) ib ib1 hib vI
    (hI0.append L) (hnx.append L)
  simp only [hv, List.toList_toArray] at H ⊢
  clear hv hI0
  dsimp only [mapV, optI64V] at *
  subst hib
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [FromIterNext.Vec_from_iter]
  minirust_call2 (H _) entering 2
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- **`iter.collect::<Vec<i64>>()`** of an iterator without an exact length and with a first element: `next` gives `g 0`, then `size_hint` the
lower bound `m`, then `next` gives `g 1`, …, `g j`; the capacity `cap = max(4, m + 1)` suffices for them. -/
theorem collectNext_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CollectNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : CollectNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : CollectNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (ib ib1 : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hnx : NextTo o prog gp fp vp ns.FromIterNext.StepBy_next isz 8 optI64V ib pre (someI64 (g 0)) ib1)
    (hg : I64 (g 0)) (vI1 : Val BasicMemory) (hI1 : TypedAt pre (mapV mf isz).ty vI1 ib1) (m j cap : Nat) (hcap : cap = max 4 (m + 1)) (hj : 1 + j ≤ cap)
    (hc2 : 8 * cap ≤ 9223372036854775800)
    (hh : RefCallIn o prog gp fp vp ns.FromIterNext.StepBy_size_hint isz 8 hintV ib1 pre (hintBytes m))
    (hrow : NextRow o prog gp fp vp ns.FromIterNext.ExtendNext.StepBy_next isz 8 (mapV mf isz).ty g pre j 1 ib1) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 isz →
      Reaches o (fun mc => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + 8 * cap < 18446744073709551616 ∧ Fresh pre an (8 * cap)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr cap (vecPtr 8 (some (kn, an))) (1 + j : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(elemsI64 g 0 (1 + j) ++ List.replicate (8 * (cap - (1 + j))) (AbstractByte.Uninit (Provenance := BasicProvenance))).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out mc)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hI0 := hI
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  have H := fun (L : List Allocation) => fromIterNext_summary o prog gp fp vp ns.FromIterNext isz mf h_FromIterNext p_FromIterNext his his2 his8 g (pre ++ L) ib ib1 hib vI
    (hI0.append L) (hnx.append L) hg vI1 (hI1.append L) m j cap hcap hj hc2 (hh.append L) (hrow.append L)
  clear hrow hh hI1 hI0 hcap
  dsimp only [mapV, hintV, optI64V] at *
  subst hib
  minirust_facts
  simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [FromIterNext.Vec_from_iter]
  minirust_call_h (H _) entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  simp only [soloMachine, hintBytes, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, by omega, ⟨ha0, ha1, ha2, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_call_junk hcj
  · minirust_lookup_close hpost

end MiniRust.Library
