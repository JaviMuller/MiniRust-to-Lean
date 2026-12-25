import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitGt1A
import SB0002.SplitTactic

/-! SB-0002: two children, `i` above the weight. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

noncomputable def spl_gt1_5 : Stage spl_gt1_4.1 := by
  stage =>
    stage_intro spl_gt1_4
    own_call2 own hNl 3
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := [_, _]) own
    minirust_call_h (sK _ _ _ _ q1 q2 q3) entering 3
    check_ok
    obtain ⟨_, _, M, acc2, c2, rfl, hL, rfl⟩ := hexit
    obtain ⟨X', J2, rfl, ⟨_, hS⟩, nJ2, own'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 own hkl hkl' sK
    try clear t12
    try clear t1
    try clear t2
    try clear t3
    norm_exit at hS
    segs2 hS caller hP
    try rw [hNl]
    replace hNl := by first | exact hP.1.trans hNl | exact hP.1
    rw [← hNl]
    clear hP
    have own := own'
    clear own'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try simp only [List.cons_append, List.nil_append] at own
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, hx⟩ := bytes48 (Own.len48 own (lt.cat (rt.split j).1) _ (by own_has))
    subst hx
    try simp only [List.cons_append, List.nil_append] at own ⊢
    obtain ⟨hkl, hkl'⟩ := Own.cellAt own (k := kl) (by own_has) (by omega)
    obtain ⟨v1, t1⟩ := Own.typed own (lt.cat (rt.split j).1) _ hOc (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own ((rt.split j).2) _ o2 (by own_has)
    have t12 := pair_typedH' t1 t2 (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12
    minirust_steps_to [BoxDrop.Box_drop]


noncomputable def spl_gt1_6 : Stage spl_gt1_5.1 := by
  stage =>
    stage_intro spl_gt1_5
    replace own := Own.front own (es := [_, _])
    try simp only [List.cons_append, List.nil_append] at own
    try clear t12
    try clear t1
    try clear t2
    try clear t3
    own_call2 own hNl 2
    obtain ⟨-, -, hX⟩ := Own.freed own
    have hkn : kl < _ := kll
    minirust_call' sBl entering 2
    check_ok
    replace own := hX _ (by assumption)
    clear hX hkl hkl'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try rw [hNl]
    name_set2 kl hNl own
    rw [← hNl]
    obtain ⟨v1, t1⟩ := Own.typed own (lt.cat (rt.split j).1) _ hOc (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own ((rt.split j).2) _ o2 (by own_has)
    have t12 := pair_typedH' t1 t2 (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12


theorem spl_gt1_7e : spl_gt1_6.1 := by
  stage_intro spl_gt1_6
  minirust_steps_to_block 43 2
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  replace own := Own.front own (es := [_, _])
  try simp only [List.cons_append, List.nil_append] at own
  own_mem2 own hNl
  apply At43.intro (t1 := (lt.cat (rt.split j).1)) (t2 := (rt.split j).2) (v := v) (f86 := true) (f87 := false) (f89 := false) (f90 := true) (f92 := false) (pv := pv) (cap := cap) (n := n) (w := w) (pl := some (kl, al)) (pr := some (kr, ar)) (B := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) (hA := hA) (hAl := by first | exact hNl | rfl) (o1 := hOc) (o2 := o2)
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
  case hF => exact .right1 _ _ _ _ hal
  case hB => constructor <;> rfl
  case hJ => no_stack

/-- The theorem. -/
theorem spl_gt1 : spl_gt1_G := by
  stages spl_gt1_1 spl_gt1_2 spl_gt1_3 spl_gt1_4 spl_gt1_5 spl_gt1_6 end spl_gt1_7e

end MiniRust.VGTest.SB0002
