import MiniRustStd.Memory.UncheckedLayout
import MiniRustStd.Iter.RangeStepNext
import MiniRustStd.Memory.BytesSplit
/-!
# `(s..e).step_by(k)`

For `Range<u64>` and `Range<usize>`, and their `into_iter`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps] Int.zero_tdiv Int.zero_tmod

/-- **`(s..e).step_by(d + 1)`** for `u64`: the first element, the number of elements `⌈(e - s) / (d + 1)⌉`, the step less one. -/
theorem rangeStepByU64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeStepByU64.Names) (hb : RangeStepByU64.Body prog ns) (hp : RangeStepByU64.Ptrs fp ns) (s e d : Nat) (hs : s < U64_MOD) (he : e < U64_MOD) (hd : d + 1 < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (stepU64Bytes s ((e - s + d) / (d + 1)) d true) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes s ++ u64Bytes e, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes (d + 1 : Nat), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeStepByU64.Range_step_by ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    minirust_open hb hp
    obtain ⟨dd, hds, hrl, hR⟩ := hslot.elim
    obtain ⟨dd⟩ := dd
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, rfl⟩ := Bytes.thirtytwo (by simpa using hds)
    -- the numbers that `div_ceil` computes
    have hq : ∀ n : Nat, ((n : Int)).tdiv ((d : Int) + 1) = (n / (d + 1) : Nat) ∧ ((n : Int)).tmod ((d : Int) + 1) = (n % (d + 1) : Nat) := fun n =>
      ⟨by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl, by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; rfl⟩
    have hceil : ∀ q r n : Nat, (d + 1) * q + r = n → r < d + 1 → (n + d) / (d + 1) = (if r = 0 then q else q + 1) ∧ q + r ≤ n := by
      intro q r n h hr
      have h1 : (q + 1) * (d + 1) = q * (d + 1) + (d + 1) := Nat.succ_mul ..
      have h2 : (q + 1 + 1) * (d + 1) = (q + 1) * (d + 1) + (d + 1) := Nat.succ_mul ..
      have h3 : q ≤ q * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      rw [Nat.mul_comm] at h
      rw [h1] at h2
      refine ⟨?_, by omega⟩
      split
      · refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · rw [h1]; omega
      · refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [h1]; omega
        · rw [h2]; omega
    rcases Nat.lt_or_ge s e with hse | hse
    · obtain ⟨n, hn⟩ : ∃ n : Nat, n = e - s := ⟨_, rfl⟩
      obtain ⟨hq1, hq2⟩ := hq n
      rw [show ((n : Nat) : Int) = (e : Int) - s by omega] at hq1 hq2
      have hml := Nat.mod_lt n (show 0 < d + 1 by omega)
      obtain ⟨hc, hqn⟩ := hceil _ _ n (Nat.div_add_mod n (d + 1)) hml
      rw [← hn, hc]
      clear hc hceil hq
      generalize n / (d + 1) = q at *
      generalize n % (d + 1) = m at *
      -- equations with a variable on one side are rewrite rules for the executor
      obtain ⟨qi, hqi⟩ : ∃ qi : Int, qi = (q : Int) := ⟨_, rfl⟩
      obtain ⟨mi, hmi⟩ : ∃ mi : Int, mi = (m : Int) := ⟨_, rfl⟩
      rw [← hqi] at hq1
      rw [← hmi] at hq2
      have hcq : ((q : Nat) : Int) = qi := hqi.symm
      have hcq1 : ((q + 1 : Nat) : Int) = qi + 1 := by push_cast; rw [hqi]
      obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ : 0 ≤ qi ∧ 0 ≤ mi ∧ qi + mi ≤ e - s ∧ mi ≤ d ∧ qi < U64_MOD ∧ mi < U64_MOD := by omega
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [if_pos hm]
        have hm' : mi = 0 := by omega
        minirust_facts
        simp only [callFrame2, soloMachine, stepU64Bytes, hcq, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        clear hcq hcq1 hqi hmi hqn hml hm hn
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
          on_goal 1 => minirust_junk_parts
      · rw [if_neg (by omega)]
        have hm' : 0 < mi := by omega
        have hb7 : qi + 1 < U64_MOD := by omega
        minirust_facts
        simp only [callFrame2, soloMachine, stepU64Bytes, hcq1, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        clear hcq hcq1 hqi hmi hqn hml hm hn
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
          on_goal 1 => minirust_junk_parts
    · obtain ⟨hq1, hq2⟩ := hq 0
      rw [show (e - s + d) / (d + 1) = 0 from Nat.div_eq_of_lt (by omega)]
      rw [Nat.zero_div] at hq1
      rw [Nat.zero_mod] at hq2
      clear hq hceil
      minirust_facts
      simp only [callFrame2, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine] at ⊢)
          first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
        on_goal 1 => minirust_junk_parts

/-- **`(s..e).step_by(d + 1)`** for `usize`: the first element, the number of elements `⌈(e - s) / (d + 1)⌉`, the step less one. -/
theorem rangeStepByUsize_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeStepByUsize.Names) (hb : RangeStepByUsize.Body prog ns) (hp : RangeStepByUsize.Ptrs fp ns) (s e d : Nat) (hs : s < U64_MOD) (he : e < U64_MOD) (hd : d + 1 < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (stepU64Bytes s ((e - s + d) / (d + 1)) d true) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes s ++ u64Bytes e, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes (d + 1 : Nat), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeStepByUsize.Range_step_by ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    minirust_open hb hp
    obtain ⟨dd, hds, hrl, hR⟩ := hslot.elim
    obtain ⟨dd⟩ := dd
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, rfl⟩ := Bytes.thirtytwo (by simpa using hds)
    -- the numbers that `div_ceil` computes
    have hq : ∀ n : Nat, ((n : Int)).tdiv ((d : Int) + 1) = (n / (d + 1) : Nat) ∧ ((n : Int)).tmod ((d : Int) + 1) = (n % (d + 1) : Nat) := fun n =>
      ⟨by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl, by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; rfl⟩
    have hceil : ∀ q r n : Nat, (d + 1) * q + r = n → r < d + 1 → (n + d) / (d + 1) = (if r = 0 then q else q + 1) ∧ q + r ≤ n := by
      intro q r n h hr
      have h1 : (q + 1) * (d + 1) = q * (d + 1) + (d + 1) := Nat.succ_mul ..
      have h2 : (q + 1 + 1) * (d + 1) = (q + 1) * (d + 1) + (d + 1) := Nat.succ_mul ..
      have h3 : q ≤ q * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      rw [Nat.mul_comm] at h
      rw [h1] at h2
      refine ⟨?_, by omega⟩
      split
      · refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · rw [h1]; omega
      · refine Nat.div_eq_of_lt_le ?_ ?_
        · rw [h1]; omega
        · rw [h2]; omega
    rcases Nat.lt_or_ge s e with hse | hse
    · obtain ⟨n, hn⟩ : ∃ n : Nat, n = e - s := ⟨_, rfl⟩
      obtain ⟨hq1, hq2⟩ := hq n
      rw [show ((n : Nat) : Int) = (e : Int) - s by omega] at hq1 hq2
      have hml := Nat.mod_lt n (show 0 < d + 1 by omega)
      obtain ⟨hc, hqn⟩ := hceil _ _ n (Nat.div_add_mod n (d + 1)) hml
      rw [← hn, hc]
      clear hc hceil hq
      generalize n / (d + 1) = q at *
      generalize n % (d + 1) = m at *
      -- equations with a variable on one side are rewrite rules for the executor
      obtain ⟨qi, hqi⟩ : ∃ qi : Int, qi = (q : Int) := ⟨_, rfl⟩
      obtain ⟨mi, hmi⟩ : ∃ mi : Int, mi = (m : Int) := ⟨_, rfl⟩
      rw [← hqi] at hq1
      rw [← hmi] at hq2
      have hcq : ((q : Nat) : Int) = qi := hqi.symm
      have hcq1 : ((q + 1 : Nat) : Int) = qi + 1 := by push_cast; rw [hqi]
      obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ : 0 ≤ qi ∧ 0 ≤ mi ∧ qi + mi ≤ e - s ∧ mi ≤ d ∧ qi < U64_MOD ∧ mi < U64_MOD := by omega
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [if_pos hm]
        have hm' : mi = 0 := by omega
        minirust_facts
        simp only [callFrame2, soloMachine, stepU64Bytes, hcq, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        clear hcq hcq1 hqi hmi hqn hml hm hn
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
          on_goal 1 => minirust_junk_parts
      · rw [if_neg (by omega)]
        have hm' : 0 < mi := by omega
        have hb7 : qi + 1 < U64_MOD := by omega
        minirust_facts
        simp only [callFrame2, soloMachine, stepU64Bytes, hcq1, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        clear hcq hcq1 hqi hmi hqn hml hm hn
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
          on_goal 1 => minirust_junk_parts
    · obtain ⟨hq1, hq2⟩ := hq 0
      rw [show (e - s + d) / (d + 1) = 0 from Nat.div_eq_of_lt (by omega)]
      rw [Nat.zero_div] at hq1
      rw [Nat.zero_mod] at hq2
      clear hq hceil
      minirust_facts
      simp only [callFrame2, soloMachine, stepU64Bytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine] at ⊢)
          first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
        on_goal 1 => minirust_junk_parts

/-- **`<Rev<Range<u64>> as IntoIterator>::into_iter`**: the identity (`usize` is the same type). -/
theorem revIntoIterU64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Tuple [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] ⟨16, 8, none⟩ none)] 16 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s e : Int),
      pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 16 →
      0 ≤ s → s < U64_MOD → 0 ≤ e → e < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes s ++ u64Bytes e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes s ++ u64Bytes e, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Tuple [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] ⟨16, 8, none⟩ none)] 16 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out s e hk hslot hr h0 h1 g0 g1 g2 g3
    subst hk
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    minirust_facts
    simp only [callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
    minirust_run 24 then minirust_exit

/-- **`<StepBy<Range<u64>> as IntoIterator>::into_iter`**: the identity (`usize` is the same type). -/
theorem stepByIntoIterU64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterIntoIter.Names) (hb : IterIntoIter.Body prog ns [(0, Ty.Tuple [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] ⟨16, 8, none⟩ none), (16, Ty.Int { signed := .Unsigned, size := 8 }), (24, Ty.Bool)] 32 8) (hp : IterIntoIter.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (s n d : Nat) (b : Bool),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 32 →
      s < U64_MOD → n < U64_MOD → d < U64_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (stepU64Bytes s n d b) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨stepU64Bytes s n d b, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IterIntoIter.Range_into_iter ns [(0, Ty.Tuple [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })] ⟨16, 8, none⟩ none), (16, Ty.Int { signed := .Unsigned, size := 8 }), (24, Ty.Bool)] 32 8) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out s n d b hk hslot hr h0 h1 g0 g1 g2
    subst hk
    minirust_open hb hp
    obtain ⟨bs, hbs, hrl, hR, hR'⟩ := hslot.elim_bytes
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ := Bytes.thirtytwo hbs
    rcases b with _ | _
    all_goals
      minirust_facts
      simp only [stepU64Bytes, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, i32Bytes, List.map_cons, List.map_nil, ptrBytes, u64Bytes, vecPtr, vecPtrAt, vecAddr, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, if_true, if_false, Bool.false_eq_true] at ⊢
      minirust_run 24 then minirust_exit

end MiniRust.Library
