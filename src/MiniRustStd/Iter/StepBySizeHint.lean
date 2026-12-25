import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Iter.StepByFold
import MiniRustStd.Iter.MapAdaptor
/-!
# `(a..e).step_by(k)` and its `size_hint`

The number of elements is `stepCount`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps ↓] decode_signed64_unsigned

attribute [local minirust_simps ↓] decode_signed64_natCast

/-- A signed difference that wrapped around, as an unsigned number. -/
@[local minirust_simps] theorem ite_wrap_emod (P : Prop) [Decidable P] (x : Int) : (if P then x - U64_MOD else x) % U64_MOD = x % U64_MOD := by
  split <;> omega

@[local minirust_simps] theorem ite_wrap_emod_byte (P : Prop) [Decidable P] (x : Int) : (if P then x - U64_MOD else x) % 256 = x % 256 := by
  split <;> omega

@[local minirust_simps] theorem emod_split_byte (x : Int) : x % U64_MOD / 256 * 256 + x % 256 = x % U64_MOD := by omega

attribute [local minirust_simps] Int.zero_tdiv Int.emod_eq_of_lt

/-- The offset of a field of a field of a value behind `n` bytes. -/
@[local minirust_simps] theorem toNat_behind_field_field (a : Int) (n : Nat) (b c : Int) :
    (a + n + b + c - a).toNat = (a + n + (b + c) - a).toNat := by congr 1; omega

/-- The number of elements of `(a..e).step_by(d + 1)`. -/
def stepCount (a e : Int) (d : Nat) : Nat := if a < e then 1 + ((e - a).toNat - 1) / (d + 1) else 0

/-- **`<StepBy<Range<i64>> as Iterator>::size_hint`** before the first element: the number of elements, exactly. -/
theorem stepSizeHint (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepSizeHint.Names) (hb : StepSizeHint.Body prog ns) (hp : StepSizeHint.Ptrs fp ns)
    (a e : Int) (ha : I64 a) (he : I64 e) (d : Nat) (hd : d + 1 < U64_MOD) (pre : List Allocation) :
    RefCallIn o prog gp fp vp ns.StepBy_size_hint 32 8 hintV (stepBytes a e d true) pre (hintBytes (stepCount a e d)) := by
  minirust_sealed
    minirust_open hb hp
    minirust_open h_RangeSizeHintI64 p_RangeSizeHintI64
    refine ⟨⟨_, by constructor <;> assumption⟩, StepSizeHint.StepBy_size_hint ns, _, _, _, rfl, by assumption, ?_⟩
    intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
    have hrk := hrl.2
    obtain ⟨hX, hdl, hax⟩ := hX
    replace hX := getElem?_append_of_some (l₂ := L2) hX
    clear hrl hkl
    generalize pre ++ L ++ L2 = pre at *
    subst hk
    dsimp only [hintV] at *
    have hpl : (stepBytes a e d true).length = 32 := by simp [stepBytes, i64Bytes, i64LE, u64Bytes]
    rw [hpl] at hax
    obtain ⟨ha0, ha1⟩ := I64.bounds ha
    obtain ⟨he0, he1⟩ := I64.bounds he
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [stepBytes, if_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
    rcases Int.lt_or_le a e with hse | hse
    · obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = e - a - 1 := ⟨(e - a - 1).toNat, by omega⟩
      have hc : stepCount a e d = 1 + m / (d + 1) := by rw [stepCount, if_pos hse, show (e - a).toNat - 1 = m by omega]
      have hq : m / (d + 1) ≤ m := Nat.div_le_self _ _
      have hq1 : ((e - a - 1) : Int).tdiv (d + 1) = (m / (d + 1) : Nat) := by
        rw [← hm, Int.natCast_ediv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
      have hq2 : ((e - a - 1) : Int) / (d + 1) = (m / (d + 1) : Nat) := by rw [← hm, Int.natCast_ediv]; rfl
      rw [hc]
      generalize m / (d + 1) = q at *
      obtain ⟨qi, hqi⟩ : ∃ qi : Int, qi = (q : Int) := ⟨_, rfl⟩
      rw [← hqi] at hq1 hq2
      have hcq : ((1 + q : Nat) : Int) = 1 + qi := by push_cast; rw [hqi]
      minirust_facts
      simp only [hintBytes, hcq, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      obtain ⟨hqb, hqb1, hqb2⟩ : 0 ≤ qi ∧ qi ≤ e - a - 1 ∧ qi < U64_MAX := by omega
      clear hcq hqi hq hc hm
      minirust_walk_to []
      all_goals
        (try simp only [hq1, hq2] at ⊢)
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine, hintBytes, stepBytes, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts
    · have hc : stepCount a e d = 0 := by rw [stepCount, if_neg (by omega)]
      rw [hc]
      minirust_facts
      simp only [hintBytes, callFrame1, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine, hintBytes, stepBytes, if_true, if_false, Bool.false_eq_true, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
          (try minirust_simp)
          (try with_reducible rfl)
          done
        on_goal 1 => minirust_junk_parts

/-- **`(s..e).step_by(n)`**, `0 < n`: the step less one is stored, and that no element was taken yet. -/
theorem rangeStepBy (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeStepBy.Names) (hb : RangeStepBy.Body prog ns) (hp : RangeStepBy.Ptrs fp ns)
    (s e : Int) (hs : I64 s) (he : I64 e) (d : Nat) (hd : d + 1 < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 32 8 → LocalAddr raddr 8 32 → LocalAddr x0 8 32 → LocalAddr x1 8 16 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (stepBytes s e d true).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 32 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes s ++ i64Bytes e).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes (d + 1 : Nat), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (RangeStepBy.Range_step_by ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
    subst hk
    obtain ⟨hs0, hs1⟩ := I64.bounds hs
    obtain ⟨he0, he1⟩ := I64.bounds he
    minirust_open hb hp
    obtain ⟨dd, hds, hrl, hR⟩ := hslot.elim
    obtain ⟨dd⟩ := dd
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, rfl⟩ := Bytes.thirtytwo (by simpa using hds)
    have hcq : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by push_cast; rfl
    minirust_facts
    simp only [stepBytes, if_true, hcq, callFrame2, soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

end MiniRust.Library
