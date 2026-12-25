import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Iter.RevStepNextDefs
import MiniRustStd.Bundles.Next
import MiniRustStd.Common
import MiniRustStd.Iter.RangeNthI64
/-!
# `next` of `(lo..=hi).rev().step_by(k)`: no element left
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps] toNat_field_field

-- `partial_cmp`'s `Rel Cmp` is decided from the hypotheses

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

attribute [local minirust_simps ↓] decode_signed64_unsigned

attribute [local minirust_simps ↓] decode_signed64_natCast

attribute [local minirust_simps] emod_sub_self

attribute [local minirust_simps] emod_emod_self

/-- A later `next` that passes the start of the range: `None`. -/
theorem revNext_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepNext.Names) (hb : RevStepNext.Body prog ns) (hp : RevStepNext.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (hh : hi - d < lo) (hle : lo ≤ hi) (pre : List Allocation) :
    NextTo o prog gp fp vp ns.StepBy_next 40 8 optI64V (revBytes lo hi false d false) pre noneI64 (revBytes lo lo true d false) := by
  minirust_sealed
    minirust_open hb hp
    refine ⟨by simp [revBytes, i64Bytes, i64LE, u64Bytes], ⟨_, by constructor <;> assumption⟩, RevStepNext.StepBy_next ns, _, _, _, rfl, by assumption, ?_⟩
    intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd hk hrl hslot hr h0 h1 hke hker hX hae hal
    clear hrl hke
    generalize pre ++ L = pre at *
    subst hk
    have hpl : ∀ (hi : Int) (x b : Bool), (revBytes lo hi x d b).length = 40 := fun hi x b => by simp [revBytes, i64Bytes, i64LE, u64Bytes]
    rw [hpl] at hal
    clear hpl
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    dsimp only [optI64V] at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : ke < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    rcases Int.lt_or_le (d : Int) TWO_POW_63 with hdn | hdn <;> rcases Int.lt_or_le (hi - d) (I64_MIN) with hdm | hdm
    all_goals
      simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [revBytes, someI64, noneI64, if_true, if_false, Bool.false_eq_true, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [someI64, noneI64, revBytes, soloMachine, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts

/-- `next` of an exhausted range: `None`. -/
theorem revNext_exhausted (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepNext.Names) (hb : RevStepNext.Body prog ns) (hp : RevStepNext.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (first : Bool) (pre : List Allocation) :
    NextTo o prog gp fp vp ns.StepBy_next 40 8 optI64V (revBytes lo hi true d first) pre noneI64 (revBytes lo hi true d false) := by
  minirust_sealed
    minirust_open hb hp
    refine ⟨by simp [revBytes, i64Bytes, i64LE, u64Bytes], ⟨_, by constructor <;> assumption⟩, RevStepNext.StepBy_next ns, _, _, _, rfl, by assumption, ?_⟩
    intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd hk hrl hslot hr h0 h1 hke hker hX hae hal
    clear hrl hke
    generalize pre ++ L = pre at *
    subst hk
    have hpl : ∀ (hi : Int) (x b : Bool), (revBytes lo hi x d b).length = 40 := fun hi x b => by simp [revBytes, i64Bytes, i64LE, u64Bytes]
    rw [hpl] at hal
    clear hpl
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    dsimp only [optI64V] at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : ke < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    rcases first with _ | _
    all_goals
      simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [revBytes, someI64, noneI64, if_true, if_false, Bool.false_eq_true, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine] at ⊢)
          first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
        on_goal 1 => minirust_junk_parts

/-- `next` of an empty range: `None`. -/
theorem revNext_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepNext.Names) (hb : RevStepNext.Body prog ns) (hp : RevStepNext.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (first : Bool) (hh : hi < lo) (pre : List Allocation) :
    NextTo o prog gp fp vp ns.StepBy_next 40 8 optI64V (revBytes lo hi false d first) pre noneI64 (revBytes lo hi false d false) := by
  minirust_sealed
    minirust_open hb hp
    refine ⟨by simp [revBytes, i64Bytes, i64LE, u64Bytes], ⟨_, by constructor <;> assumption⟩, RevStepNext.StepBy_next ns, _, _, _, rfl, by assumption, ?_⟩
    intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd hk hrl hslot hr h0 h1 hke hker hX hae hal
    clear hrl hke
    generalize pre ++ L = pre at *
    subst hk
    have hpl : ∀ (hi : Int) (x b : Bool), (revBytes lo hi x d b).length = 40 := fun hi x b => by simp [revBytes, i64Bytes, i64LE, u64Bytes]
    rw [hpl] at hal
    clear hpl
    obtain ⟨hlo0, hlo1⟩ := I64.bounds hlo
    obtain ⟨hhi0, hhi1⟩ := I64.bounds hhi
    dsimp only [optI64V] at *
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
    have hkxl : ke < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    rcases first with _ | _
    all_goals
      simp only [revBytes, if_true, if_false, Bool.false_eq_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
      minirust_facts
      simp only [revBytes, someI64, noneI64, if_true, if_false, Bool.false_eq_true, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24 then
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts

end MiniRust.Library
