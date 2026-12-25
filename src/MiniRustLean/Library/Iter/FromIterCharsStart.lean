import MiniRustLean.Library.Iter.FromIterCharsInv
import MiniRustLean.Proof.Seal

/-!
# `Vec::<char>::from_iter(chars)`: up to the allocation

The first character, `size_hint` and `with_capacity`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

attribute [local minirust_unfold] FromIterChars.c0 FromIterChars.c1 FromIterChars.c2 FromIterChars.c3 FromIterChars.c4

/- The constants of the bundle (sizes, the element type), unfolded by symbolic execution. -/
attribute [local minirust_unfold] ExtendChars.c0 ExtendChars.c1 ExtendChars.c2 ExtendChars.c3 ExtendChars.c4 ExtendChars.c5

/-- `minirust_call2` for a callee that reads a local `Vec`: a side condition that looks the local up may need its
header unfolded to the bytes the executor wrote. -/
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

set_option hygiene false in
/-- The new buffer among the allocations of the call that made it. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine ⟨by omega, by omega, ?_, (by first | assumption | exact ⟨by omega, by omega, by omega⟩), by omega⟩
      show (_ : Option Allocation) = _
      minirust_lookup
      first | done | assumption))



set_option hygiene false in
/-- The typed character through the function's own writes. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | exact TypedBytes.at (by assumption) _
      | (simp only [List.length_cons, List.length_drop, List.length_append, List.length_nil]; omega))

/-- The leak condition over the function's own writes, down to `h`. -/
local macro "from_new " h:term : tactic => `(tactic| (
      repeat first
        | with_reducible refine NewBut.append_in ?_ ?_
        | (with_reducible refine NewBut.set_live (.inl ?_) ?_; (on_goal 1 => (simp [fromSlots] <;> fail)))
        | (with_reducible refine NewBut.set_live (.inr (.inr ⟨?_, ?_⟩)) ?_; (on_goal 1 => (first | rfl | assumption)); (on_goal 1 => (simp <;> fail)))
        | (with_reducible refine NewBut.set_dead ⟨?_, ?_⟩ ?_; (on_goal 1 => rfl); (on_goal 1 => rfl))
        | (with_reducible refine NewBut.set_live (.inr (.inl ?_)) ?_; (on_goal 1 => omega))
        | (with_reducible refine NewBut.mono ?_ ?_ $h; (on_goal 1 => (simp [fromSlots] <;> fail)); (on_goal 1 => (intro i hi; first | exact hi | (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi ⊢; revert hi; clear * -; tauto))))
      all_goals
        try simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
        repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)
        | (refine NewIn.of_callJunk (by assumption) ?_ ?_
           · simp only [List.length_append, List.length_cons, List.length_set, List.length_nil]; omega
           · intro i hi; simp [hi])))


local macro "from_new_in" : tactic => `(tactic| (
      simp only [NewIn.append_iff, NewIn.cons_iff, true_and, and_true, true_or, or_true, reduceCtorEq, false_and, and_false, or_false, false_or]
      repeat' apply And.intro
      all_goals first
        | exact NewIn.nil _ _ _
        | (apply NewIn.of_dead; assumption)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; done)
        | (simp only [fromSlots, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil, List.length_set, true_or, or_true]; omega)))

theorem fromIterChars_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterChars.Names) (hb : FromIterChars.Body prog ns) (hp : FromIterChars.Ptrs fp ns)
    (pre : List Allocation) (k : Nat) (hk : pre.length = k) (ks : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (sa : Int) (als : Nat) (kks : AllocationKind) (sl sr : Bytes) (v : Int) (m' : Nat) (se : Int)
    (hS : pre[ks]? = some ⟨(sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr).toArray, sa, als, kks, true, ()⟩)
    (has : LocalAddr sa 1 (sl.length + 1 + sr.length)) (hm' : m' ≤ sr.length) (hle : sl.length + 1 + sr.length < TWO_POW_63)
    (hse : sa + sl.length + (m' + 1) = se) (hv0 : 0 ≤ v) (hv1 : v < 128)
    (N : Nat) (hN : m' + 1 ≤ N) (hN2 : 8 * N + 16 ≤ VEC_BYTES_MAX) (hslot : RetSlot pre r raddr 24 8) (hr : LocalAddr raddr 8 24) (hkr : ks ≠ r)
    (x0 x1 : Int) (h0 : LocalAddr x0 8 24) (h1 : LocalAddr x1 8 16) (acc : List Access) (c : Nat) :
    Reaches o (fun m => ∃ cap, 4 ≤ cap ∧ cap ≤ 2 * N + 4 ∧ FromStart prog gp fp vp ns pre k ks cf callers nb ub r raddr out (sa + sl.length + 1) se cap v m) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes ks (sa + sl.length) ++ ptrBytes ks se).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (FromIterChars.Vec_from_iter ns) 22 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hal4 : ElemAlign 4 := .inr (.inr (.inl rfl))
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  obtain ⟨-, has1, has2⟩ := id has
  have hse' : sa + sl.length + 1 + (m' : Int) = se := by omega
  have hasL : LocalAddr sa 1 (sl ++ (AbstractByte.Init (UInt8.ofNat (v.toNat % 256)) none : AbstractByte BasicProvenance) :: sr).length := by
    rw [List.length_append, List.length_cons, show sl.length + (sr.length + 1) = sl.length + 1 + sr.length by omega]; exact has
  obtain ⟨u, hu⟩ : ∃ u, (m' + 3) / 4 = u := ⟨_, rfl⟩
  have hu1 : u ≤ m' + 1 := by omega
  minirust_sealed
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [CharsNext.Chars_next]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsNext_ascii_summary o prog gp fp vp ns.CharsNext h_CharsNext p_CharsNext p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (pre.length + 1) x1 .Stack ks sa als kks sl sr v m'
    simp only [hse] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [u32Bytes_ascii hv0 hv1] at ⊢
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [CharsSizeHint.Chars_size_hint]
    have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
      charsSizeHint_summary o prog gp fp vp ns.CharsSizeHint h_CharsSizeHint p_CharsSizeHint m' (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ (pre.length + 1) x1 .Stack ks sa als kks (sl ++ .Init (UInt8.ofNat (v.toNat % 256)) none :: sr) (sa + sl.length + 1)
    simp only [hse', hu] at hC
    minirust_call2 hC entering 2
    clear hC
    simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    by_cases hu4 : u + 1 < 4
    · -- the capacity 4
      minirust_steps_to [VecWithCapacity.Vec_with_capacity]
      have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
        vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity 4 4 (by decide) (by decide) hal4 h_VecWithCapacity p_VecWithCapacity 4 (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁
      minirust_call_h hC entering 2
      clear hC
      obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
      clear hfr
      have hcn : (((4 : Nat) : Int) * (4 : Int)).toNat = 4 * 4 := by omega
      rw [hcn] at hpost
      have hd0 : Array.replicate (4 * 4) (AbstractByte.Uninit : AbstractByte BasicProvenance) = (List.replicate (4 * 4) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray := by rw [List.toArray_replicate]
      rw [hd0] at hpost
      clear hd0
      minirust_split_new hcj hpost hkn
      have hjj := ‹junk = _›
      subst hjj
      obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
      subst hkn
      simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_store
      simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      refine Reaches.here (M := BasicMemory) ?_
      refine ⟨4, by omega, by omega, _, _, _, kbn, an, List.replicate (4 * 4) .Uninit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, List.length_replicate, ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        | (minirust_lookup; rw [u32Bytes_ascii hv0 hv1]; try rfl; done)
    · -- the capacity `u + 1`
      minirust_steps_to [VecWithCapacity.Vec_with_capacity]
      have hC := fun p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁ =>
        vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity 4 4 (by decide) (by decide) hal4 h_VecWithCapacity p_VecWithCapacity ((u + 1 : Nat) : Int) (by omega) (by omega) p₁ k₁ r₁ s₁ y0 y1 acc₁ cf₁ cs₁ nb₁ ub₁ c₁ o₁
      minirust_call_h hC entering 2
      clear hC
      obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
      clear hfr
      have hcn : (((4 : Nat) : Int) * ((u + 1 : Nat) : Int)).toNat = 4 * (u + 1 : Nat) := by omega
      rw [hcn] at hpost
      have hd0 : Array.replicate (4 * (u + 1 : Nat)) (AbstractByte.Uninit : AbstractByte BasicProvenance) = (List.replicate (4 * (u + 1 : Nat)) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray := by rw [List.toArray_replicate]
      rw [hd0] at hpost
      clear hd0
      minirust_split_new hcj hpost hkn
      have hjj := ‹junk = _›
      subst hjj
      obtain ⟨kbn, hkbn⟩ : ∃ x, x = kn := ⟨_, rfl⟩
      subst hkn
      simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_store
      simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      refine Reaches.here (M := BasicMemory) ?_
      refine ⟨u + 1, by omega, by omega, _, _, _, kbn, an, List.replicate (4 * (u + 1 : Nat)) .Uninit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, List.length_replicate, ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        | (minirust_lookup; rw [u32Bytes_ascii hv0 hv1]; try rfl; done)

end MiniRust.Library
