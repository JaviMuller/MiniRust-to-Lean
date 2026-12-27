import W30979.Bundle

/-! W3-0979: `range(a, e, 2)` and `range(a, e, -2)`. -/

namespace MiniRust.VGTest.W30979
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
-- the same list of byte lemmas closes every case
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `range(a, e, 2)`: the elements of `(a..e).step_by(2)`. -/
theorem range_up (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Range.Names) (hb : Range.Body prog ns) (hp : Range.Ptrs fp ns)
    (nsF : StepForEach.Names) (nsH : StepSizeHint.Names)
    (hbF : StepForEach.Body prog nsF) (hpF : StepForEach.Ptrs fp nsF) (hbH : StepSizeHint.Body prog nsH) (hpH : StepSizeHint.Ptrs fp nsH)
    (hn1 : nsH.StepBy_size_hint = ns.Collect.FromIterNested.Map_size_hint) (hn2 : nsH.StepBy_size_hint = ns.Collect.FromIterNested.ExtendTrusted.Map_size_hint)
    (hn3 : nsF.StepBy_for_each = ns.Collect.FromIterNested.ExtendTrusted.Map_for_each)
    (a e : Int) (ha : I64 a) (he : I64 e) (hcs : 8 * stepCount a e 1 ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      Reaches o (NewVec prog gp fp vp pre r raddr (upList a e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes 2).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := Range.translation_range ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3
  subst hk
  minirust_open hb hp
  delta Range.c0 Range.c1 Range.c2 Range.c3 Range.c4 Range.c5 Range.c6 Range.c7 Range.c8 Range.c9 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hS := collectStep_summary o prog gp fp vp ns.Collect nsF nsH h_Collect p_Collect hbF hpF hbH hpH hn1 hn2 hn3 a e ha he 1 (by omega)
  have hZ := collectStep_zero_summary o prog gp fp vp ns.Collect nsF nsH h_Collect p_Collect hbF hpF hbH hpH hn1 hn2 hn3 a e ha he 1 (by omega)
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨he0, he1⟩ := I64.bounds he
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [RangeStepBy.Range_step_by]
  minirust_call' (rangeStepBy o prog gp fp vp ns.RangeStepBy h_RangeStepBy p_RangeStepBy a e ha he 1 (by omega)) entering 3
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, stepBytes, revBytes, incBytes, ite_true, ite_false, Bool.false_eq_true] at ⊢
  minirust_steps_to [Collect.Map_collect]
  rcases Int.lt_or_le a e with hae | hae
  · minirust_call_h (hS _ hae hcs) entering 2
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine .inr ⟨kn, an, _, stepCount a e 1, ((List.range (stepCount a e 1)).flatMap fun i => i64Bytes (stepElem a 1 i)), by omega, ⟨by rw [stepCount, ite_eq_left hae]; omega, upList_length a e, Nat.le_refl _, by omega, by rw [upList_data, i64Data_length, upList_length],
      by rw [upList_data, ← upList_length a e, ← i64Data_length, List.take_length]⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost
  · minirust_call' (hZ _ hae) entering 2
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine .inl ⟨by rw [upList, stepCount, ite_eq_right (by omega)]; rfl, ?_⟩
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

/-- `range(a, e, -2)`: the elements of `(e + 1..=a).rev().step_by(2)`. -/
theorem range_down (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Range.Names) (hb : Range.Body prog ns) (hp : Range.Ptrs fp ns)
    (nsN : RevStepNext.Names) (nsH : RevStepSizeHint.Names)
    (hbN : RevStepNext.Body prog nsN) (hpN : RevStepNext.Ptrs fp nsN) (hbH : RevStepSizeHint.Body prog nsH) (hpH : RevStepSizeHint.Ptrs fp nsH)
    (hn1 : nsN.StepBy_next = ns.CollectNext.FromIterNext.StepBy_next) (hn2 : nsN.StepBy_next = ns.CollectNext.FromIterNext.ExtendNext.StepBy_next)
    (hn3 : nsH.StepBy_size_hint = ns.CollectNext.FromIterNext.StepBy_size_hint)
    (a e : Int) (ha : I64 a) (he : I64 e) (he' : I64 (e + 1)) (hcs : 8 * max 4 (downCount (e + 1) a) ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      Reaches o (NewVec prog gp fp vp pre r raddr (downList a e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes (-2)).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := Range.translation_range ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3
  subst hk
  minirust_open hb hp
  delta Range.c0 Range.c1 Range.c2 Range.c3 Range.c4 Range.c5 Range.c6 Range.c7 Range.c8 Range.c9 at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hS := collectRevStep_summary o prog gp fp vp ns.CollectNext nsN nsH h_CollectNext p_CollectNext hbN hpN hbH hpH hn1 hn2 hn3 (e + 1) a he' ha 1 (by omega)
  have hZ := collectRevStep_zero_summary o prog gp fp vp ns.CollectNext nsN nsH h_CollectNext p_CollectNext hbN hpN hbH hpH hn1 hn2 hn3 (e + 1) a he' ha 1 (by omega)
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨he0, he1⟩ := I64.bounds he
  obtain ⟨hf0, hf1⟩ := I64.bounds he'
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [RangeInclusiveNew.RangeInclusive_new]
  minirust_call' (rangeInclusiveNewI64_summary o prog gp fp vp ns.RangeInclusiveNew h_RangeInclusiveNew p_RangeInclusiveNew (e + 1) a he' ha) entering 3
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, stepBytes, revBytes, incBytes, ite_true, ite_false, Bool.false_eq_true] at ⊢
  minirust_steps_to [RangeInclusiveRev.RangeInclusive_rev]
  minirust_call' (rangeInclusiveRev_summary o prog gp fp vp ns.RangeInclusiveRev h_RangeInclusiveRev p_RangeInclusiveRev (e + 1) a he' ha) entering 2
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, stepBytes, revBytes, incBytes, ite_true, ite_false, Bool.false_eq_true] at ⊢
  minirust_steps_to [RevStepBy.Rev_step_by]
  minirust_call' (revStepBy_summary o prog gp fp vp ns.RevStepBy h_RevStepBy p_RevStepBy (e + 1) a he' ha 1 (by omega)) entering 3
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, stepBytes, revBytes, incBytes, ite_true, ite_false, Bool.false_eq_true] at ⊢
  minirust_steps_to [CollectNext.StepBy_collect]
  rcases Int.lt_or_le a (e + 1) with hae | hae
  · minirust_call' (hZ _ hae) entering 2
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine .inl ⟨by rw [downList, downCount, ite_eq_right (by omega)]; rfl, ?_⟩
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts
  · obtain ⟨m, hm⟩ : ∃ m : Nat, m = (a - (e + 1)).toNat / (1 + 1) := ⟨_, rfl⟩
    have hdc : downCount (e + 1) a = 1 + m := by rw [downCount, ite_eq_left hae, hm]
    rw [hdc] at hcs
    obtain ⟨cap, hcap⟩ : ∃ cap : Nat, cap = max 4 (m + 1) := ⟨_, rfl⟩
    replace hS := fun pre => hS pre hae m cap hm hcap (by omega)
    obtain ⟨n, hn⟩ : ∃ n : Nat, n = 1 + m := ⟨_, rfl⟩
    simp only [← hn] at hS
    obtain ⟨hbn, hbc⟩ : n ≤ cap ∧ 8 * cap ≤ 9223372036854775800 := by omega
    have hF : Unit → _ := fun _ => And.intro hm (And.intro hcap (And.intro hn (And.intro hdc hcs)))
    clear hm hcap hn hdc hcs
    minirust_call_h (hS) entering 2
    obtain ⟨kn, an, hkn, ⟨ha0', ha1', ha2', hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    minirust_fresh hfr
    simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    obtain ⟨hm, hcap, hn, hdc, hcs⟩ := hF ()
    subst hn
    subst hcap
    refine .inr ⟨kn, an, max 4 (m + 1), 1 + m, elemsI64 (revElem a 1) 0 (1 + m) ++ List.replicate (8 * (max 4 (m + 1) - (1 + m))) .Uninit, by omega, ⟨by omega, by rw [downList_length, hdc], by omega, by omega,
      by rw [downList_data hdc, List.length_append, i64Data_length, downList_length, hdc, List.length_replicate]; omega,
      by rw [downList_data hdc]; exact List.take_left' (by rw [i64Data_length, downList_length, hdc])⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · minirust_call_junk hcj
    · minirust_lookup_close hpost


end MiniRust.VGTest.W30979
