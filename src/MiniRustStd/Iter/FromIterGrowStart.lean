import MiniRustStd.Iter.FromIterGrowInv
import MiniRustStd.Vec.ToVec
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Vec.WithCapacity

/-!
# `Vec::<i64>::from_iter(iter)` with growth: up to the allocation

The first element, `size_hint` and `with_capacity`.
-/

namespace MiniRust.Library.ExtendGrow
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open scoped MiniRust.Rules.NewBuffer MiniRust.Rules.TypedBytesAt MiniRust.Library.Rules.Starts

local macro "from_new_in" : tactic => `(tactic| (
      simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
      repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)))

theorem fromIterGrow_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ I64_MAX) (his8 : isz % 8 = 0)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (pb : List Allocation) (hP : Starts pb pre) (ib ib1 : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (v : Int) (hvI : I64 v) (hnx : NextTo o prog gp fp vp ns.StepBy_next isz 8 optI64V ib pb (someI64 v) ib1)
    (vI1 : Val BasicMemory) (hI1 : TypedAt pre (mapV mf isz).ty vI1 ib1)
    (lo hi : Nat) (hh : RefCallIn o prog gp fp vp ns.StepBy_size_hint isz 8 hintV ib1 pb (hintRange lo hi))
    (N : Nat) (hN : lo + 1 ≤ N) (hN2 : 16 * N + 32 ≤ VEC_BYTES_MAX) (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (x0 x1 : Int) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 isz) (acc : List Access) (c : Nat) :
    Reaches o (fun m => ∃ cap, 4 ≤ cap ∧ cap ≤ 2 * N + 4 ∧ FromStart prog gp fp vp ns isz mf pre k cf callers nb ub r raddr out ib1 cap v m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (FromIterNext.Vec_from_iter ns isz mf VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal8 : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hPl := hP.length
  have hlo : (lo : Int) < 9223372036854775807 := by omega
  obtain ⟨cp, hcp⟩ : ∃ cp : Nat, cp = max 4 (lo + 1) := ⟨_, rfl⟩
  have hcm : max (4 : Int) ((lo : Int) + 1) = cp := by omega
  have hcq : 4 ≤ cp ∧ cp ≤ 2 * N + 4 := by omega
  obtain ⟨hcp4, hcpN⟩ := hcq
  clear hcp
  obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, HN⟩ := hnx.run
  replace HN := HN (pre.length + 1) x1 8 .Stack
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh.run
  replace HH := HH (pre.length + 1) x1 8 .Stack
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne1 : ib1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hI1
  obtain ⟨hg0, hg1⟩ := I64.bounds hvI
  dsimp only [mapV, hintV, optI64V] at *
  simp only [FnIn, FnAt, Map.get?] at hpc hnc hph hnh
  subst hib
  minirust_sealed
    minirust_facts
    simp only [soloMachine, callFrame1, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HN entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to_block 3 0
    clear HN hdec henc hchk habi hret hne
    generalize ib.length = isz at *
    subst hl1
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HH entering 2
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [CmpMax.cmp_max]
    minirust_call2 (cmpMax_summary o prog gp fp vp ns.CmpMax h_CmpMax p_CmpMax 4 (lo + 1) (by omega) (by omega) (by omega) (by omega)) entering 3
    simp only [hcm] at ⊢
    simp only [soloMachine, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [VecWithCapacity.Vec_with_capacity]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity 8 8 (by decide) (by decide) hal8 h_VecWithCapacity p_VecWithCapacity (cp : Int) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁
    minirust_call_h hC entering 2
    clear hC
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    clear hfr
    have hcn : (((8 : Nat) : Int) * (cp : Int)).toNat = 8 * cp := by omega
    rw [hcn] at hpost
    have hd0 : Array.replicate (8 * cp) (AbstractByte.Uninit : AbstractByte BasicProvenance) = (List.replicate (8 * cp) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray := by rw [List.toArray_replicate]
    rw [hd0] at hpost
    clear hd0
    minirust_split_new hcj hpost hkn
    have hjj := ‹junk = _›
    subst hjj
    obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
    subst hkn
    simp only [soloMachine, callFrame1, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_store
    simp only [soloMachine, callFrame1, someI64, noneI64, hintRange, i64Bytes, i64LE, List.map_cons, List.map_nil, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨cp, by omega, by omega, _, _, _, kbn, an, List.replicate (8 * cp) .Uninit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, List.length_replicate, ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try subst hkbn
    · constructor <;> first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · intro i hi; minirust_lookup
    rotate_right
    · refine NewBut.append_in (fun i a h1 h2 h3 => ?_) ?_
      · have := (List.getElem?_eq_some_iff.mp h3).1; omega
      all_goals from_new_in
    all_goals first
      | (unfold RetSlot; minirust_lookup; (try rfl); done)
      | (minirust_lookup; (try rfl); done)

end MiniRust.Library.ExtendGrow
