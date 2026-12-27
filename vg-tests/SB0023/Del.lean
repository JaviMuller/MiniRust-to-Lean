import SB0023.Min

/-!
# SB-0023: `del_min`

`get_min_rest`, then `itrev` of the children of the tree it took out, then `merge` with the rest.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000


minirust_generic_library Del from "program.json" fn 3 leaving 4, 5, 6, 7, 8

theorem del_takes {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Del.Names} (hb : Del.Body prog ns) (hp : Del.Ptrs fp ns)
    {nV : VecNew.Names} (bV : VecNew.Body prog nV 8) (pV : VecNew.Ptrs fp nV) (eV : nV.Vec_new = ns.Vec_new) (ts : List Tr)
    (hG : Takes1 o prog gp fp vp ns.translation_get_min_rest pairTy vecTy 64 24 (forestV ts) (fun bs es => es = [(pairV (getMinRest ts).1 (getMinRest ts).2, bs)]))
    (hI : Takes2 o prog gp fp vp ns.translation_itrev vecTy vecTy vecTy 24 24 24 (forestV (getMinRest ts).1.kids) (forestV [])
      (fun bs es => es = [(forestV (itrev (getMinRest ts).1.kids []), bs)]))
    (hM : Takes2 o prog gp fp vp ns.translation_merge vecTy vecTy vecTy 24 24 24 (forestV (itrev (getMinRest ts).1.kids [])) (forestV (getMinRest ts).2)
      (fun bs es => es = [(forestV (merge (itrev (getMinRest ts).1.kids []) (getMinRest ts).2), bs)])) :
    Takes1At o prog gp fp vp (Del.translation_del_min ns) 12 24 24 (forestV ts) (fun bs es => es = [(forestV (delMin ts), bs)]) := by
  intro pre c b1 hH hN hh k r raddr x0 x1 acc cf callers nb ub ch out hk hslot hr h0 h1
  subst hk
  rw [delMin]
  obtain ⟨⟨qG, hqG⟩, lsG, blG, stG, hfG, hG⟩ := hG
  obtain ⟨⟨qI, hqI⟩, lsI, blI, stI, hfI, hI⟩ := hI
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  have fV := bV.Vec_new; have qV := pV.Vec_new; rw [eV] at fV qV
  have sV := vecNew_summary o prog gp fp vp nV 8 bV pV (by simp [ElemAlign])
  clear bV pV
  generalize getMinRest ts = P at *
  obtain ⟨⟨rm, xm, km⟩, tm⟩ := P
  simp only [Tr.kids] at hI hM ⊢
  generalize itrev km [] = K at *
  generalize merge K tm = Q at *
  own_init
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqG hfG hqI hfI hqM hfM fV qV
  minirust_open hb hp
  name24 (o.has List.mem_cons_self) with t1
  bytes_norm at t1 o ⊢
  own_to [MiniRust.refFn]
  own_args 2 [(forestV ts, _)] []
  minirust_call_h (hG _ _ _ q1 q2 q3) entering 2
  own_back bs
  obtain ⟨b3, b4, rfl, o'⟩ := own_unpair o
  clear o
  have o := o'
  clear o'
  obtain ⟨_, t2⟩ := tree_typed (o.has List.mem_cons_self)
  obtain ⟨_, rfl, hl, hr1, -, _, t3⟩ := own_bytes o List.mem_cons_self
  replace o := own_kids hl o
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := bytes24 hl
  clear hl
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  obtain ⟨_, tp⟩ := pair_typed t2 t4 rfl rfl
  have hr0 : (0 : Int) ≤ rm := by omega
  generalize (rm : Int) = Rm at *
  bytes_norm at t2 t3 t4 tp o ⊢
  own_to [VecNew.Vec_new]
  minirust_call' sV entering 1
  norm_goal
  replace o := own_new o
  bytes_norm at o ⊢
  obtain ⟨_, t5⟩ := forest_typed (o.has List.mem_cons_self)
  own_to [MiniRust.fn2]
  replace o := Own.front o (es := [_]) (fs := [_])
  own_args 3 [(forestV km, _), (forestV [], _)] [(forestV tm, _)]
  minirust_call_h (hI _ _ _ _ q1 q2 q3) entering 3
  own_back bs2
  name24 (o.has List.mem_cons_self) with t6
  bytes_norm at t6 o ⊢
  own_to [MiniRust.fn2]
  own_args 3 [(forestV K, _), (forestV tm, _)] []
  minirust_call_h (hM _ _ _ _ q1 q2 q3) entering 3
  own_back bs3
  name24 (o.has List.mem_cons_self) with t7
  bytes_norm at t7 o ⊢
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
