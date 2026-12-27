import SB0023.Mer

/-! # SB-0023: `merge`, equal ranks -/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Field
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mer_eq {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Mer.Names} (hb : Mer.Body prog ns) (hp : Mer.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hX : VecIndex0To o prog gp fp vp ns.Vec_index 40)
    (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR) (t : Tr) (ts : List Tr) (u : Tr) (us : List Tr)
    (hL : Takes2 o prog gp fp vp ns.translation_link treeTy treeTy treeTy 40 40 40 (treeV t) (treeV u) (fun bs es => es = [(treeV (link t u), bs)]))
    (hS : Takes2 o prog gp fp vp ns.translation_ins_tree vecTy treeTy vecTy 24 40 24 (treeV (link t u)) (forestV (merge ts us))
      (fun bs es => es = [(forestV (insTree (link t u) (merge ts us)), bs)])) (hlt : t.rank = u.rank) (ih : MerTakes o prog gp fp vp ns ts us) :
    MerTakes o prog gp fp vp ns (t :: ts) (u :: us) := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [show merge (t :: ts) (u :: us) = insTree (link t u) (merge ts us) by rw [merge, ite_eq_right (by omega), ite_eq_right (by omega)]]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨⟨qX, hqX⟩, lsX, blX, stX, hfX, hX⟩ := hX
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  obtain ⟨⟨qL, hqL⟩, lsL, blL, stL, hfL, hL⟩ := hL
  obtain ⟨⟨qS, hqS⟩, lsS, blS, stS, hfS, hS⟩ := hS
  unfold MerTakes at ih
  generalize link t u = V at *
  generalize merge ts us = M0 at *
  have hM1 := hM t ts
  have hM2 := hM u us
  clear hM
  obtain ⟨rt, xt, kt⟩ := t
  obtain ⟨ru, xu, ku⟩ := u
  simp only [Tr.rank] at hlt
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE hqX hfX hqM hfM hqL hfL hqS hfS
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE1 := hE _ _ _ _ hv
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hE2 := hE _ _ _ _ hv
  clear hE hv
  obtain ⟨k1, a1, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, R1, d1, e1, hA1, hK1, hl1, rt1, a11, a12, a13⟩ := forest_head (o.has List.mem_cons_self)
  obtain ⟨k2, a2, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, R2, d2, e2, hA2, hK2, hl2, ru1, a21, a22, a23⟩ := forest_head (o.has (List.mem_cons_of_mem _ List.mem_cons_self))
  have hX1 := fun L => hX (pre ++ L) _ _ _ _ _ (hA1.append L) (Nat.succ_pos _)
  have hX2 := fun L => hX (pre ++ L) _ _ _ _ _ (hA2.append L) (Nat.succ_pos _)
  clear hX hA1 hA2
  subst e1 e2
  have hkl1 := (List.getElem?_eq_some_iff.mp hK1).1
  have hkl2 := (List.getElem?_eq_some_iff.mp hK2).1
  have hK1' : ∀ h : k1 < pre.length, pre[k1] = _ := fun h => (List.getElem?_eq_some_iff.mp hK1).2
  have hK2' : ∀ h : k2 < pre.length, pre[k2] = _ := fun h => (List.getElem?_eq_some_iff.mp hK2).2
  name24 (o.has List.mem_cons_self) with t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  have rt0 : (0 : Int) ≤ rt := by omega
  have ru0 : (0 : Int) ≤ ru := by omega
  have hlt1 : (rt : Int) = ru := by omega
  clear hlt
  generalize (rt : Int) = Rt at *
  generalize (ru : Int) = Ru at *
  bytes_norm at t1 t2 o hE1 hE2 hK1 hK2 hK1' hK2' hX1 hX2 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE2 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  minirust_call' (hX1 _) entering 3
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  minirust_call' (hX2 _) entering 3
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  minirust_call' (hX2 _) entering 3
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  minirust_call' (hX1 _) entering 3
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  own_argsL 3 [(forestV (.node rt xt kt :: ts), _)] [(forestV (.node ru xu ku :: us), _)]
  minirust_call_h (hM1 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs w
  clear hK1 hK2 hK1' hK2' hkl1 hkl2
  name40 (o.has List.mem_cons_self) with t3
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  bytes_norm at t3 t4 o ⊢
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_, _]) (fs := [])
  own_argsL 3 [(forestV (.node ru xu ku :: us), _)] [(treeV (.node rt xt kt), _), (forestV ts, _)]
  minirust_call_h (hM2 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs2 w2
  name40 (o.has List.mem_cons_self) with t5
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t6
  bytes_norm at t5 t6 o ⊢
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_, _]) (fs := [_])
  own_args 3 [(treeV (.node rt xt kt), _), (treeV (.node ru xu ku), _)] [(forestV us, _), (forestV ts, _)]
  minirust_call_h (hL _ _ _ _ q1 q2 q3) entering 3
  own_back bs3
  name40 (o.has List.mem_cons_self) with t7
  bytes_norm at t7 o ⊢
  own_rec [Mer.translation_merge]
  replace o := Own.front o (es := [_]) (fs := [_])
  replace o := Own.front o (es := [_, _]) (fs := [])
  own_args 3 [(forestV ts, _), (forestV us, _)] [(treeV V, _)]
  minirust_call_h (ih _ _ _ _ q1 q2 q3) entering 3
  own_back bs4
  name24 (o.has List.mem_cons_self) with t8
  bytes_norm at t8 o ⊢
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_]) (fs := [])
  own_args 3 [(treeV V, _), (forestV M0, _)] []
  minirust_call_h (hS _ _ _ _ q1 q2 q3) entering 3
  own_back bs5
  name24 (o.has List.mem_cons_self) with t9
  bytes_norm at t9 o ⊢
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
