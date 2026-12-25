import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitGt0A
import SB0002.SplitTactic

/-! SB-0002: no left child, `i` above the weight. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

noncomputable def spl_gt0_3 : Stage spl_gt0_2.1 := by
  stage =>
    stage_intro spl_gt0_2
    replace own := Own.front own (es := [_, _])
    try simp only [List.cons_append, List.nil_append] at own
    try clear t12
    try clear t1
    try clear t2
    try clear t3
    own_call2 own hNl 2
    obtain ⟨-, -, hX⟩ := Own.freed own
    have hkn : kr < _ := krl
    minirust_call' sBr entering 2
    check_ok
    replace own := hX _ (by assumption)
    clear hX hkr hkr'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try rw [hNl]
    name_set2 kr hNl own
    rw [← hNl]
    obtain ⟨v1, t1⟩ := Own.typed own ((rt.split j).1) _ o1 (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own ((rt.split j).2) _ o2 (by own_has)
    have t12 := pair_typedH' t1 t2 (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12


theorem spl_gt0_4e : spl_gt0_3.1 := by
  stage_intro spl_gt0_3
  minirust_steps_to_block 43 2
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  replace own := Own.front own (es := [_, _])
  try simp only [List.cons_append, List.nil_append] at own
  own_mem2 own hNl
  apply At43.intro (t1 := (rt.split j).1) (t2 := (rt.split j).2) (v := v) (f86 := true) (f87 := false) (f89 := false) (f90 := true) (f92 := true) (pv := pv) (cap := cap) (n := n) (w := w) (pl := none) (pr := some (kr, ar)) (B := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) (hA := hA) (hAl := by first | exact hNl | rfl) (o1 := o1) (o2 := o2)
  case h =>
    simp only [splMemB, splFr, soloMachine]
    rfl
  case own =>
    refine Own.cong own rfl ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, vecHdr, hpv, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, u64Bytes]
    try rfl
  case h1 => simp only [nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
  case h0 => rfl
  case e86 => rfl
  case e87 => rfl
  case e89 => rfl
  case e90 => rfl
  case e92 => rfl
  case hF => exact .right0 _ _
  case hB => constructor <;> rfl
  case hJ => no_stack

/-- The theorem. -/
theorem spl_gt0 : spl_gt0_G := by
  stages spl_gt0_1 spl_gt0_2 spl_gt0_3 end spl_gt0_4e

end MiniRust.VGTest.SB0002
