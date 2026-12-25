import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Memory.BytesSplit
import MiniRustStd.Iter.RevStepNextDefs
import MiniRustStd.Iter.StepBySizeHint
import MiniRustStd.Bundles.Next
/-!
# `(lo..=hi).rev().step_by(k)` and its `size_hint`

The constructors `RangeInclusive::new`, `rev` and `step_by`, and the lower bound that `collect` asks for.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps] ite_wrap_emod

attribute [local minirust_simps] ite_wrap_emod_byte

attribute [local minirust_simps] emod_split_byte

attribute [local minirust_simps] Int.zero_tdiv Int.emod_eq_of_lt

attribute [local minirust_simps] toNat_behind_field_field

attribute [local minirust_simps ↓] decode_signed64_unsigned

attribute [local minirust_simps ↓] decode_signed64_natCast

/-- **`size_hint` of `(lo..=hi).rev().step_by(d + 1)`** after the first element. -/
theorem revSizeHint (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepSizeHint.Names) (hb : RevStepSizeHint.Body prog ns) (hp : RevStepSizeHint.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (x : Bool) (d : Nat) (hd : d + 1 < U64_MOD) (hr : hi - lo + 1 < U64_MOD) (m : Nat)
    (hm : m = if x = true ∨ hi < lo then 0 else (hi - lo + 1).toNat / (d + 1)) (pre : List Allocation) :
    RefCallIn o prog gp fp vp ns.StepBy_size_hint 40 8 hintV (revBytes lo hi x d false) pre (hintBytes m) := by
  minirust_sealed
    minirust_open hb hp
    refine ⟨⟨_, by constructor <;> assumption⟩, RevStepSizeHint.StepBy_size_hint ns, _, _, _, rfl, by assumption, ?_⟩
    intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr0 h0 h1
    have hrk := hrl.2
    obtain ⟨hX, hdl, hax⟩ := hX
    replace hX := getElem?_append_of_some (l₂ := L2) hX
    clear hrl hkl
    generalize pre ++ L ++ L2 = pre at *
    subst hk
    dsimp only [hintV] at *
    have hpl : (revBytes lo hi x d false).length = 40 := by simp [revBytes, i64Bytes, i64LE, u64Bytes]
    rw [hpl] at hax
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    rcases x with _ | _
    · rcases Int.lt_or_le hi lo with hse | hse
      · obtain rfl : m = 0 := by rw [hm, if_pos (Or.inr hse)]
        simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
        minirust_facts
        simp only [revBytes, hintBytes, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, hintBytes, revBytes, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            (try minirust_simp)
            (try with_reducible rfl)
            done
          on_goal 1 => minirust_junk_parts
      · obtain ⟨w, hw⟩ : ∃ w : Nat, (w : Int) = hi - lo + 1 := ⟨(hi - lo + 1).toNat, by omega⟩
        have hc : m = w / (d + 1) := by rw [hm, if_neg (by simp; omega), show (hi - lo + 1).toNat = w by omega]
        have hq : w / (d + 1) ≤ w := Nat.div_le_self _ _
        have hq1 : ((hi - lo + 1) : Int).tdiv (d + 1) = (w / (d + 1) : Nat) := by
          rw [← hw, Int.natCast_ediv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
        have hq2 : ((hi - lo + 1) : Int) / (d + 1) = (w / (d + 1) : Nat) := by rw [← hw, Int.natCast_ediv]; rfl
        rw [hc]
        generalize w / (d + 1) = q at *
        obtain ⟨qi, hqi⟩ : ∃ qi : Int, qi = (q : Int) := ⟨_, rfl⟩
        rw [← hqi] at hq1 hq2
        have hcq : ((q : Nat) : Int) = qi := hqi.symm
        simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
        minirust_facts
        simp only [revBytes, hintBytes, hcq, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        obtain ⟨hqb, hqb1, hqb2⟩ : 0 ≤ qi ∧ qi ≤ hi - lo + 1 ∧ qi < U64_MOD := by omega
        clear hcq hqi hq hc hw
        minirust_walk_to []
        all_goals
          (try simp only [hq1, hq2] at ⊢)
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine, hintBytes, revBytes, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
            (try minirust_simp)
            (try with_reducible rfl)
            done
          on_goal 1 => minirust_junk_parts
    · obtain rfl : m = 0 := by rw [hm, if_pos (Or.inl rfl)]
      simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [revBytes, hintBytes, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine, hintBytes, revBytes, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts

/-- The bytes of `lo..=hi`, with whether it is exhausted. -/
def incBytes (lo hi : Int) (x : Bool) : Bytes := i64Bytes lo ++ (i64Bytes hi ++ (.Init (if x then 1 else 0) none :: List.replicate 7 .Uninit))

/-- **`RangeInclusive::<i64>::new(lo, hi)`** (`lo..=hi`). -/
theorem rangeInclusiveNewI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNew.Names) (hb : RangeInclusiveNew.Body prog ns .Signed) (hp : RangeInclusiveNew.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (incBytes lo hi false).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes lo).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes hi).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeInclusiveNew.RangeInclusive_new ns .Signed) 1 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
    minirust_facts
    simp only [incBytes, revBytes, if_true, if_false, Bool.false_eq_true, callFrame2, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`(lo..=hi).rev()`**: the range. -/
theorem rangeInclusiveRev_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveRev.Names) (hb : RangeInclusiveRev.Body prog ns) (hp : RangeInclusiveRev.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 24 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (incBytes lo hi false).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(incBytes lo hi false).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveRev.RangeInclusive_rev ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
    subst hk
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
    minirust_facts
    simp only [incBytes, revBytes, if_true, if_false, Bool.false_eq_true, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`(lo..=hi).rev().step_by(n)`**, `0 < n`: the step less one is stored, and that no element was taken yet. -/
theorem revStepBy_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepBy.Names) (hb : RevStepBy.Body prog ns) (hp : RevStepBy.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 24 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (revBytes lo hi false d true).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(incBytes lo hi false).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes (d + 1 : Nat), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RevStepBy.Rev_step_by ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    minirust_open hb hp
    obtain ⟨dd, hds, hrl, hR⟩ := hslot.elim
    obtain ⟨dd⟩ := dd
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, rfl⟩ := Bytes.forty (by simpa using hds)
    have hcq : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by push_cast; rfl
    minirust_facts
    simp only [incBytes, revBytes, if_true, if_false, Bool.false_eq_true, hcq, callFrame2, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

end MiniRust.Library
