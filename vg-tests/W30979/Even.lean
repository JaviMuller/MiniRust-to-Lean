import W30979.Bundle

/-! W3-0979: `even` from what `range` does. -/

namespace MiniRust.VGTest.W30979
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
-- the same list of byte lemmas closes every case
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `range(deb, stop, ±2)`, as `even` calls it. -/
theorem even_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Even.Names) (hb : Even.Body prog ns) (hp : Even.Ptrs fp ns) (s e : Int) (hs : I64 s) (he : I64 e)
    (hS1 : ∀ xs st, (s < e ∧ st = 2 ∨ e ≤ s ∧ st = -2) → xs = evenList s e →
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      Reaches o (NewVec prog gp fp vp pre r raddr xs cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes (debOf s)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes st).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := Range.translation_range ns.Range
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c))
    (hfit : s % 2 = 0 ∨ I64 (s + 1)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (NewVec prog gp fp vp pre r raddr (evenList s e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes s).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := Even.translation_even ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨11⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  obtain ⟨hs0, hs1⟩ := I64.bounds hs
  obtain ⟨he0, he1⟩ := I64.bounds he
  obtain ⟨w, hw⟩ : ∃ w : Int, s.tmod 2 = w := ⟨_, rfl⟩
  have hw2 : w = 0 ↔ s % 2 = 0 := by rw [← hw]; exact (Int.dvd_iff_tmod_eq_zero).symm.trans (Int.dvd_iff_emod_eq_zero)
  have hw3 : -2 < w ∧ w < 2 := by rw [← hw]; exact ⟨Int.lt_tmod_of_pos _ (by decide), Int.tmod_lt_of_pos _ (by decide)⟩
  obtain ⟨ht0, ht1⟩ : -9223372036854775808 ≤ s.tdiv 2 ∧ s.tdiv 2 ≤ 9223372036854775807 := by
    have ht := Int.mul_tdiv_add_tmod s 2
    omega
  rw [I64_iff] at hfit
  generalize hxs : evenList s e = xs at *
  minirust_facts
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  rcases Int.lt_or_le s e with hse | hse
  · by_cases h2' : s % 2 = 0
    · have hw0 := hw2.2 h2'
      have hd : debOf s = s := by rw [debOf]; rw [ite_eq_left h2']
      rw [hd] at hS1
      clear hfit
      have hmc : s = -9223372036854775808 ∨ s ≠ -9223372036854775808 := by omega
      rcases hmc with rfl | hmin
      all_goals
        minirust_steps_to [Range.translation_range]
        minirust_call_h (hS1 xs (2) (by omega) rfl) entering 4
        rcases hexit with ⟨hnil, hexit⟩ | ⟨kn, an, cap, n, d, hkn, hcap, ⟨ha0', ha1', ha2', hfr⟩, hexit⟩
        · obtain ⟨junk, accs, chs, hcj, rfl⟩ := hexit
          have hnoheap := CallExit.junk_noHeap hcj
          (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
          minirust_run 24
          refine Reaches.here (M := BasicMemory) ?_
          refine .inl ⟨rfl, ?_⟩
          unfold CallExit
          refine ⟨_, _, _, ?_, rfl⟩
          minirust_junk_parts
        · obtain ⟨junk, accs, chs, hcj, hpost, rfl⟩ := hexit
          simp only [List.length_append, List.length_cons, List.length_nil] at hkn
          minirust_fresh hfr
          obtain ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩ := hcap
          (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
          minirust_run 24
          refine Reaches.here (M := BasicMemory) ?_
          refine .inr ⟨kn, an, cap, n, d, by omega, ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
          unfold CallExitH
          refine ⟨_, _, _, ?_, ?_, rfl⟩
          · minirust_call_junk hcj
          · minirust_lookup_close hpost
    · have hw0 := fun h => h2' (hw2.1 h)
      have hd : debOf s = s + 1 := by rw [debOf]; rw [ite_eq_right h2']
      rw [hd] at hS1
      replace hfit := hfit.resolve_left h2'
      obtain ⟨hf0, hf1⟩ := hfit
      have hmin : s ≠ -9223372036854775808 := by omega
      minirust_steps_to [Range.translation_range]
      minirust_call_h (hS1 xs (2) (by omega) rfl) entering 4
      rcases hexit with ⟨hnil, hexit⟩ | ⟨kn, an, cap, n, d, hkn, hcap, ⟨ha0', ha1', ha2', hfr⟩, hexit⟩
      · obtain ⟨junk, accs, chs, hcj, rfl⟩ := hexit
        have hnoheap := CallExit.junk_noHeap hcj
        (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        refine .inl ⟨rfl, ?_⟩
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts
      · obtain ⟨junk, accs, chs, hcj, hpost, rfl⟩ := hexit
        simp only [List.length_append, List.length_cons, List.length_nil] at hkn
        minirust_fresh hfr
        obtain ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩ := hcap
        (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        refine .inr ⟨kn, an, cap, n, d, by omega, ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
        unfold CallExitH
        refine ⟨_, _, _, ?_, ?_, rfl⟩
        · minirust_call_junk hcj
        · minirust_lookup_close hpost
  · by_cases h2' : s % 2 = 0
    · have hw0 := hw2.2 h2'
      have hd : debOf s = s := by rw [debOf]; rw [ite_eq_left h2']
      rw [hd] at hS1
      clear hfit
      have hmc : (s = -9223372036854775808 ∧ e = -9223372036854775808) ∨ s ≠ -9223372036854775808 := by omega
      rcases hmc with ⟨rfl, rfl⟩ | hmin
      all_goals
        minirust_steps_to [Range.translation_range]
        minirust_call_h (hS1 xs (-2) (by omega) rfl) entering 4
        rcases hexit with ⟨hnil, hexit⟩ | ⟨kn, an, cap, n, d, hkn, hcap, ⟨ha0', ha1', ha2', hfr⟩, hexit⟩
        · obtain ⟨junk, accs, chs, hcj, rfl⟩ := hexit
          have hnoheap := CallExit.junk_noHeap hcj
          (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
          minirust_run 24
          refine Reaches.here (M := BasicMemory) ?_
          refine .inl ⟨rfl, ?_⟩
          unfold CallExit
          refine ⟨_, _, _, ?_, rfl⟩
          minirust_junk_parts
        · obtain ⟨junk, accs, chs, hcj, hpost, rfl⟩ := hexit
          simp only [List.length_append, List.length_cons, List.length_nil] at hkn
          minirust_fresh hfr
          obtain ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩ := hcap
          (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
          minirust_run 24
          refine Reaches.here (M := BasicMemory) ?_
          refine .inr ⟨kn, an, cap, n, d, by omega, ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
          unfold CallExitH
          refine ⟨_, _, _, ?_, ?_, rfl⟩
          · minirust_call_junk hcj
          · minirust_lookup_close hpost
    · have hw0 := fun h => h2' (hw2.1 h)
      have hd : debOf s = s + 1 := by rw [debOf]; rw [ite_eq_right h2']
      rw [hd] at hS1
      replace hfit := hfit.resolve_left h2'
      obtain ⟨hf0, hf1⟩ := hfit
      have hmin : s ≠ -9223372036854775808 := by omega
      minirust_steps_to [Range.translation_range]
      minirust_call_h (hS1 xs (-2) (by omega) rfl) entering 4
      rcases hexit with ⟨hnil, hexit⟩ | ⟨kn, an, cap, n, d, hkn, hcap, ⟨ha0', ha1', ha2', hfr⟩, hexit⟩
      · obtain ⟨junk, accs, chs, hcj, rfl⟩ := hexit
        have hnoheap := CallExit.junk_noHeap hcj
        (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        refine .inl ⟨rfl, ?_⟩
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts
      · obtain ⟨junk, accs, chs, hcj, hpost, rfl⟩ := hexit
        simp only [List.length_append, List.length_cons, List.length_nil] at hkn
        minirust_fresh hfr
        obtain ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩ := hcap
        (simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢)
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        refine .inr ⟨kn, an, cap, n, d, by omega, ⟨hcp, hcn, hcn2, hc62, hdl, hdt⟩, ⟨ha0', ha1', ha2', hfr⟩, ?_⟩
        unfold CallExitH
        refine ⟨_, _, _, ?_, ?_, rfl⟩
        · minirust_call_junk hcj
        · minirust_lookup_close hpost


end MiniRust.VGTest.W30979
