import SB0023.Min

/-! # SB-0023: `get_min_rest`, another tree has the least root -/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem min_gt {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Min.Names} (hb : Min.Body prog ns) (hp : Min.Ptrs fp ns)
    (hL : VecLenTo o prog gp fp vp ns.Vec_len 40 trR) (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (t u : Tr) (ts : List Tr) (hC : ClonesOwned o prog gp fp vp ns.Vec_clone (u :: ts))
    (hI : VecInsert0To o prog gp fp vp ns.Vec_insert treeTy 40 trR) (hm : (getMinRest (u :: ts)).2.length ≤ NODES)
    (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV (u :: ts)))
    (hn : ts.length < NODES)
    (hle : ¬ t.root ≤ (getMinRest (u :: ts)).1.root) (ih : MinTakes o prog gp fp vp ns (u :: ts)) :
    MinTakes o prog gp fp vp ns (t :: u :: ts) := by
  intro pre c b1 hH hN hh k r raddr x0 x1 acc cf callers nb ub ch out hk hslot hr h0 h1
  subst hk
  rw [getMinRest, ite_eq_right hle]
  obtain ⟨⟨qL, hqL⟩, lsL, blL, stL, hfL, hL⟩ := hL
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨⟨qC, hqC⟩, lsC, blC, stC, hfC, hC⟩ := hC
  obtain ⟨⟨qI, hqI⟩, lsI, blI, stI, hfI, hI⟩ := hI
  unfold MinTakes at ih
  generalize getMinRest (u :: ts) = P at *
  obtain ⟨⟨rm, xm, km⟩, tm⟩ := P
  obtain ⟨rt, xt, kt⟩ := t
  simp only [Tr.root] at hle
  dsimp only at hm ih ⊢
  own_init
  have hM1 := hM (.node rt xt kt) (u :: ts)
  have hI1 := hI (.node rt xt kt) tm (by unfold growCap minCap; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; omega)
  clear hI hm
  clear hM
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, hrl, hR, hR'⟩ := hslot.elim64
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqL hfL hqM hfM hqE hfE hqC hfC hqI hfI
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hL1 := hL _ _ _ _ hv
  have hE1 := hE _ _ _ _ hv
  clear hL hE hv
  name24 (o.has List.mem_cons_self) with t1
  have hlen : PLift (((.node rt xt kt :: u :: ts : List Tr).length : Int) = ts.length + 2) := ⟨by simp only [List.length_cons]; omega⟩
  rw [hlen.down] at hL1
  clear hlen
  have hlt : (ts.length : Int) + 2 < 18446744073709551616 := by omega
  have hge : (0 : Int) ≤ ts.length := by omega
  clear hn
  generalize (ts.length : Int) = Ln at *
  bytes_norm at t1 o hL1 hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hL1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  own_argsL 3 [(forestV (.node rt xt kt :: u :: ts), _)] []
  minirust_call_h (hM1 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs w
  name_root o with hr1 hx1 t3
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  obtain ⟨hx1, hx1'⟩ := hx1
  have hr0 : (0 : Int) ≤ rt := by omega
  generalize (rt : Int) = Rt at *
  bytes_norm at t3 t4 o ⊢
  own_to [MiniRust.refFn]
  own_args 2 [] [(treeV (.node rt xt kt), _), (forestV (u :: ts), _)]
  have hq := q1
  simp only [Holds] at hq
  subst hq
  minirust_call_h (hC _ _ (o.has (List.mem_cons_of_mem _ List.mem_cons_self))) entering 2
  own_back bs2
  name24 (o.has List.mem_cons_self) with t5
  bytes_norm at t5 o ⊢
  own_rec [Min.translation_get_min_rest]
  own_args 2 [(forestV (u :: ts), _)] [(treeV (.node rt xt kt), _), (forestV (u :: ts), _)]
  minirust_call_h (ih _ _ _ q1 q2 q3) entering 2
  own_back bs3
  obtain ⟨b3, b4, rfl, o'⟩ := own_unpair o
  clear o
  have o := o'
  clear o'
  name_root o with hr2 hx2 t6
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t7
  obtain ⟨hx2, hx2'⟩ := hx2
  obtain ⟨_, tp⟩ := pair_typed t6 t7 rfl rfl
  have hr3 : (0 : Int) ≤ rm := by omega
  generalize (rm : Int) = Rm at *
  bytes_norm at t6 t7 tp o ⊢
  own_to [MiniRust.fn3]
  replace o := Own.front o (es := [_]) (fs := [_, _])
  replace o := Own.front o (es := [_, _]) (fs := [_])
  replace o := Own.front o (es := [_]) (fs := [_, _])
  own_argsL 4 [(forestV tm, _), (treeV (.node rt xt kt), _)] [(treeV (.node rm xm km), _), (forestV (u :: ts), _)]
  minirust_call_h (hI1 _ _ _ _ q1 q2 q3) entering 4
  own_back_insert w2
  name24 (o.has List.mem_cons_self) with t8
  bytes_norm at t8 o ⊢
  obtain ⟨_, tq⟩ := pair_typed t6 t8 rfl rfl
  bytes_norm at tq ⊢
  replace o := Own.front o (es := [_, _]) (fs := [])
  own_drop hD 1 at 24 0
  replace o := Own.front o (es := [_]) (fs := [])
  replace o := own_pair o
  bytes_norm at o ⊢
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
