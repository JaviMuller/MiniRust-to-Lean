import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitLeafA
import SB0002.SplitTactic

/-! SB-0002: a leaf. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

noncomputable def spl_leaf_4 : Stage spl_leaf_3.1 := by
  stage =>
    stage_intro spl_leaf_3
    own_call2 own hNl 4
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := []) own
    obtain rfl : _ = [] := q1
    obtain ⟨_, hvR⟩ := Own.has own (e := (vecR v, _)) (by own_has)
    minirust_call_h (sU2 _ _ hvR ) entering 4
    check_ok
    obtain ⟨_, _, M, acc2, c2, rfl, hL, rfl⟩ := hexit
    obtain ⟨X', J2, rfl, ⟨_, hS⟩, nJ2, own'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q2 q3 q4 own hvR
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
    rw [hv2] at own
    obtain ⟨cap2, pv2, hu2, ho2⟩ := Own.hdr own (v.drop i) _ (by own_has)
    subst hu2
    generalize hm2 : ((v.drop i).length : Int) = n2 at own ho2 ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hpv2⟩ := vecPtr_eight pv2
    have sM2 := leaf_summary o prog gp fp vp nL nN bL pL bN pN eN' ho2
    obtain ⟨cc2, cd2, -, -, ce2, cf2⟩ := ho2
    simp only [nodeB, optPtrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, vecHdr, hpv, ptrBytes, List.append_nil, List.length_append, List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat, Nat.cast_ofNat, Int.add_zero, hpv2] at own sM2 ⊢
    obtain ⟨vw2, tw2⟩ := Own.vecTyped own (v.drop i) _ (by own_has)
    try clear tw1
    obtain ⟨vw1, tw1⟩ := Own.vecTyped own (v.take i) _ (by own_has)
    replace own := Own.leaf' own hm2
    replace own := Own.front own (es := [_])
    try simp only [List.cons_append, List.nil_append] at own
    replace own := Own.leaf' own hm1
    simp only [optPtrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, vecHdr, hpv, ptrBytes, List.append_nil, List.length_append, List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat, Nat.cast_ofNat, Int.add_zero] at own
    have o1 : Ok (T.leaf (v.take i)) := ok_leaf (by rw [List.length_take]; omega)
    have o2 : Ok (T.leaf (v.drop i)) := ok_leaf (by rw [List.length_drop]; omega)
    obtain ⟨v1, t1⟩ := Own.typed own (T.leaf (v.take i)) _ o1 (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own (T.leaf (v.drop i)) _ o2 (by own_has)
    have t12 := pair_typedH' t1 t2 (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12
    minirust_steps_to [Leaf.Rope_make_leaf]


noncomputable def spl_leaf_5 : Stage spl_leaf_4.1 := by
  stage =>
    stage_intro spl_leaf_4
    minirust_call' sM1 entering 2
    check_ok
    try norm_goal
    simp only [soloMachine]
    minirust_steps_to [Leaf.Rope_make_leaf]


noncomputable def spl_leaf_6 : Stage spl_leaf_5.1 := by
  stage =>
    stage_intro spl_leaf_5
    minirust_call' sM2 entering 2
    check_ok
    try norm_goal
    simp only [soloMachine]


theorem spl_leaf_7e : spl_leaf_6.1 := by
  stage_intro spl_leaf_6
  minirust_steps_to_block 43 2
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  replace own := Own.front own (es := [_, _])
  try simp only [List.cons_append, List.nil_append] at own
  own_mem2 own hNl
  apply At43.intro (t1 := (T.leaf (v.take i))) (t2 := (T.leaf (v.drop i))) (v := v) (f86 := true) (f87 := true) (f89 := true) (f90 := true) (f92 := true) (pv := pv) (cap := cap) (n := n) (w := n) (pl := none) (pr := none) (B := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) (hA := hA) (hAl := by first | exact hNl | rfl) (o1 := o1) (o2 := o2)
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
  case hF => exact .leaf
  case hB => constructor <;> rfl
  case hJ => no_stack

/-- The theorem. -/
theorem spl_leaf : spl_leaf_G := by
  stages spl_leaf_1 spl_leaf_2 spl_leaf_3 spl_leaf_4 spl_leaf_5 spl_leaf_6 end spl_leaf_7e

end MiniRust.VGTest.SB0002
