import SB0002.Glue
import MiniRustTools.Speed.Stage

/-! SB-0002: `Rope::delete`, up to its return. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

open Lean Elab Tactic Meta in
/-- Clears the facts that the return does not need: all but ownership, the slots of the caller and the stack facts. -/
local elab "keep_own" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut gone := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let ty := (← instantiateMVars d.type).consumeMData
    let keep := [``Own, ``PLift, ``NoStack, ``Seg, ``RetSlot, ``LocalAddr, ``Ok, ``T.Wf].any (ty.isAppOf ·)
    unless keep || [`hrl, `hR0, `hR].contains d.userName do gone := gone.push d.fvarId
  g.tryClearMany gone

/-- The statement of `del_summary`. -/
def del_G : Prop :=
  ∀ {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Del.Names} (hb : Del.Body prog ns) (hp : Del.Ptrs fp ns)
    {nC : Clo.Names} (bC : Clo.Body prog nC) (pC : Clo.Ptrs fp nC) (eC : nC.Rope_clone = ns.Rope_clone) (hC : ∀ t, Ok t → Clones o prog gp fp vp nC t)
    {nS : Spl.Names} (bS : Spl.Body prog nS) (pS : Spl.Ptrs fp nS) (eS : nS.Rope_split = ns.Rope_split) (hS : ∀ t, Ok t → t.str.length < TWO_POW_31 → Splits o prog gp fp vp (Spl.Rope_split nS) t)
    {nK : Cat.Names} (bK : Cat.Body prog nK) (pK : Cat.Ptrs fp nK) (eK : nK.Rope_concat = ns.Rope_concat)
    (hK : ∀ a b, Ok a → Ok b → Concats o prog gp fp vp nK a b)
    {nO nB nV : FnName} (hG : RopeGlue o prog gp fp vp ns.ptr_drop_in_place nO nB nV), DelSummary o prog gp fp vp ns 13

/-- `delete` up to its return. -/
noncomputable def del_1 : Stage del_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nC bC pC eC hC nS bS pS eS hS nK bK pK eK hK nO nB nV hG
    intro t i n hW hlt hin pre kx ax kd b ids hX hax hT k r raddr x0 x1 x2 x3 acc cf callers nb ub ch out hk hkr hslot hr h0 h1 h2 h3
    subst hk
    have hO : Ok t := ⟨hW, by omega⟩
    have hO1 := (hO.split (i := i) (by omega)).1
    have hO2 := (hO.split (i := i) (by omega)).2
    have hl2 : (t.split i).2.str.length = t.str.length - i := by rw [(hW.split (i := i) (by omega)).2.2.2, List.length_drop]
    have hO3 := (hO2.split (i := n) (by omega)).1
    have hO4 := (hO2.split (i := n) (by omega)).2
    have hO5 : Ok ((t.split i).1.cat ((t.split i).2.split n).2) := by
      have h := hW.del hin
      refine ⟨h.1, ?_⟩
      have := h.2
      rw [T.del] at this
      rw [this, List.length_append, List.length_take, List.length_drop]; omega
    have sC := fun L => hC t hO (pre ++ L) b ids
    have sS1 := hS t hO hlt i (by omega)
    have sS2 := hS (t.split i).2 hO2 (by omega) n (by omega)
    have sK := hK (t.split i).1 ((t.split i).2.split n).2 hO1 hO4
    have hbl := ropeR_length hT
    clear hC hS hK
    have fC := bC.Rope_clone; have qC := pC.Rope_clone; rw [eC] at fC qC
    have fS := bS.Rope_split; have qS := pS.Rope_split; rw [eS] at fS qS
    have fK := bK.Rope_concat; have qK := pK.Rope_concat; rw [eK] at fK qK
    clear bC pC bS pS bK pK
    minirust_open hb hp
    have hkx := List.lt_length_of_getElem?_some hX
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, hrl, hR, hR'⟩ := slot48 hslot
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, rfl⟩ := bytes48 hbl
    have hR0 := hR
    have hi0 : (0 : Int) ≤ i := by omega
    have hi1 : (i : Int) < TWO_POW_63 := by omega
    have hn0 : (0 : Int) ≤ n := by omega
    have hn1 : (n : Int) < TWO_POW_63 := by omega
    generalize (i : Int) = I at *
    generalize (n : Int) = N at *
    minirust_facts
    simp only [splitFrame, u64Bytes, List.toList_toArray] at sS1 sS2
    simp only [callFrame3, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_walk_to [Clo.Rope_clone]
    minirust_call_h (fun k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' => sC _ k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd (ropeR_append hT _)) entering 2
    check_ok
    obtain ⟨bs, _, M, acc1, c1, rfl, hL, rfl⟩ := hexit
    have o := Own.after (((Own.step (Own.nothing pre) (Y := _) (fun i hi => ?hk1) ?hs1))) ?hr1 (x := ?x1) ?hx1 ?hx2 rfl hL
    case hs1 => (refine SameHeap.trans (Y := pre ++ []) (by rw [List.append_nil]; exact .refl _) ?_; same_heap)
    case hk1 => exact List.getElem?_append_left hi
    case hr1 => omega
    case hx1 => minirust_lookup; rfl
    case hx2 => rfl
    obtain ⟨J1, rfl, nJ1, -⟩ := hL.fresh
    clear hL sC hT
    norm_exit at o
    norm_goal
    simp only [soloMachine]
    obtain ⟨vt, tt⟩ := Own.typed o t bs hO List.mem_cons_self
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, rfl⟩ := bytes48 (Own.len48 o t bs List.mem_cons_self)
    minirust_steps_to [Spl.Rope_split]
    (try have hPe := hPl.down)
    own_call o 3
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := [(ropeR t, _)]) (fs := []) o
    minirust_call_h (sS1 _ _ _ q1 q2 q3) entering 3
    check_ok
    obtain ⟨_, _, M, acc2, c2, ⟨u1, u2, rfl, rfl⟩, hL, rfl⟩ := hexit
    clear tt
    obtain ⟨X', J2, rfl, ⟨_, hS⟩, nJ2, o'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 o
    (try clear hPe)
    norm_exit at hS
    seg_split hS caller hP
    have hR := Seg.slot hP hR rfl
    have hPl := PLift.up hP.1
    have o := o'
    clear o' hP
    norm_exit at o
    norm_goal
    simp only [soloMachine]
    obtain ⟨v1, t1⟩ := Own.typed o (t.split i).1 u1 hO1 List.mem_cons_self
    obtain ⟨v2, t2⟩ := Own.typed o (t.split i).2 u2 hO2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have l1 := Own.len48 o (t.split i).1 u1 List.mem_cons_self
    have l2 := Own.len48 o (t.split i).2 u2 (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨v12, t12⟩ := pair_typedH t1 t2 l1 l2
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, z36, z37, z38, z39, z40, z41, z42, z43, z44, z45, z46, z47, rfl⟩ := bytes48 l1
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, rfl⟩ := bytes48 l2
    simp only [List.cons_append, List.nil_append] at t12 o ⊢
    minirust_steps_to [Spl.Rope_split]
    replace o := Own.front o (es := [(ropeR (t.split i).1, _)]) (fs := [])
    (try have hPe := hPl.down)
    own_call o 3
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := [(ropeR (t.split i).2, _)]) (fs := [(ropeR (t.split i).1, _)]) o
    minirust_call_h (sS2 _ _ _ q1 q2 q3) entering 3
    check_ok
    obtain ⟨_, _, M, acc3, c3, ⟨u3, u4, rfl, rfl⟩, hL, rfl⟩ := hexit
    clear t1 t2 t12
    obtain ⟨X', J3, rfl, ⟨_, hS⟩, nJ3, o'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 o
    (try clear hPe)
    norm_exit at hS
    seg_split hS caller hP
    have hR := Seg.slot hP hR rfl
    replace hPl := PLift.up (hP.1.trans hPl.down)
    have o := o'
    clear o' hP
    norm_exit at o
    norm_goal
    simp only [soloMachine]
    obtain ⟨v1, t1⟩ := Own.typed o (t.split i).1 _ hO1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨v3, t3⟩ := Own.typed o ((t.split i).2.split n).1 u3 hO3 List.mem_cons_self
    obtain ⟨v4, t4⟩ := Own.typed o ((t.split i).2.split n).2 u4 hO4 (List.mem_cons_of_mem _ List.mem_cons_self)
    have l3 := Own.len48 o ((t.split i).2.split n).1 u3 List.mem_cons_self
    have l4 := Own.len48 o ((t.split i).2.split n).2 u4 (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨v34, t34⟩ := pair_typedH t3 t4 l3 l4
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, rfl⟩ := bytes48 l3
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, rfl⟩ := bytes48 l4
    simp only [List.cons_append, List.nil_append] at t34 o ⊢
    minirust_steps_to_block 3 8
    (try have hPe := hPl.down)
    own_here o
    (try clear hPe)
    have hPe := hPl.down
    glue_at o (hG.rope _) 12 0 with M hD hS hO
    clear hPe o t1 t3 t4 t34
    obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hD
    replace hc1 := hc1 []
    simp only [List.append_nil, Nat.cast_zero, Int.add_zero] at hc1
    simp only [FnIn, FnAt, Map.get?] at hf1 hp1
    minirust_facts
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    check_ok
    clear hc1
    seg_split hS caller hP
    have hR := Seg.slot hP hR rfl
    replace hPl := PLift.up (hP.1.trans hPl.down)
    clear hP
    norm_goal
    (try simp only [soloMachine])
    have o := hO _ (by assumption)
    norm_exit at o
    obtain ⟨v1, t1⟩ := Own.typed o (t.split i).1 _ hO1 (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨v4, t4⟩ := Own.typed o ((t.split i).2.split n).2 _ hO4 List.mem_cons_self
    minirust_steps_to [Cat.Rope_concat]
    replace o := Own.front o (es := [(ropeR ((t.split i).2.split n).2, _)]) (fs := [])
    (try have hPe := hPl.down)
    own_call o 3
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := [(ropeR (t.split i).1, _), (ropeR ((t.split i).2.split n).2, _)]) (fs := []) o
    minirust_call_h (sK _ _ _ _ q1 q2 q3) entering 3
    check_ok
    obtain ⟨bs, _, M, acc5, c5, rfl, hL, rfl⟩ := hexit
    clear t1 t4
    obtain ⟨X', J5, rfl, ⟨_, hS⟩, nJ5, o'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 o
    (try clear hPe)
    norm_exit at hS
    seg_split hS caller hP
    have hR := Seg.slot hP hR rfl
    replace hPl := PLift.up (hP.1.trans hPl.down)
    have o := o'
    clear o' hP
    norm_exit at o
    norm_goal
    simp only [soloMachine]
    obtain ⟨v5, t5⟩ := Own.typed o _ bs hO5 List.mem_cons_self
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47, rfl⟩ := bytes48 (Own.len48 o _ bs List.mem_cons_self)
    minirust_facts
    hide_own o
    minirust_run 60
    show_own o
    keep_own

end MiniRust.VGTest.SB0002
