import SB0023.Ins

/-! # SB-0023: `ins_tree` where the first tree of the forest has no larger rank: linked and inserted into the rest -/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ins_ge {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names} (hb : Ins.Body prog ns) (hp : Ins.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR) (t u : Tr) (ts : List Tr)
    (hL : Takes2 o prog gp fp vp ns.translation_link treeTy treeTy treeTy 40 40 40 (treeV t) (treeV u) (fun bs es => es = [(treeV (link t u), bs)]))
    (hge : ¬ t.rank < u.rank) (ih : InsTakes o prog gp fp vp ns (link t u) ts) : InsTakes o prog gp fp vp ns t (u :: ts) := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  have hit : insTree t (u :: ts) = insTree (link t u) ts := by rw [insTree, ite_eq_right hge]
  rw [hit]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  obtain ⟨⟨qL, hqL⟩, lsL, blL, stL, hfL, hL⟩ := hL
  generalize link t u = V at *
  obtain ⟨rt, xt, kt⟩ := t
  obtain ⟨ru, xu, ku⟩ := u
  simp only [Tr.rank] at hge
  have hM1 := hM (.node ru xu ku) ts
  clear hM hit
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE hqM hfM hqL hfL
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE1 := hE _ _ _ _ hv
  clear hE hv
  name_node (o.has List.mem_cons_self) with rt1 t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  have rt0 : (0 : Int) ≤ rt := by omega
  have hge' : (ru : Int) ≤ rt := by omega
  clear hge
  generalize (rt : Int) = Rt at *
  bytes_norm at t1 t2 o hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_]) (fs := [])
  own_argsL 3 [(forestV (.node ru xu ku :: ts), _)] [(treeV (.node rt xt kt), _)]
  minirust_call_h (hM1 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs w
  name_node (o.has List.mem_cons_self) with ru1 t3
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  have ru0 : (0 : Int) ≤ ru := by omega
  generalize (ru : Int) = Ru at *
  bytes_norm at t3 t4 o ⊢
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_, _]) (fs := [])
  own_args 3 [(treeV (.node rt xt kt), _), (treeV (.node ru xu ku), _)] [(forestV ts, _)]
  minirust_call_h (hL _ _ _ _ q1 q2 q3) entering 3
  own_back bs2
  name40 (o.has List.mem_cons_self) with t5
  bytes_norm at t5 o ⊢
  own_rec [Ins.translation_ins_tree]
  own_args 3 [(treeV V, _), (forestV ts, _)] []
  minirust_call_h (ih _ _ _ _ q1 q2 q3) entering 3
  own_back bs3
  name24 (o.has List.mem_cons_self) with t6
  bytes_norm at t6 o ⊢
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
