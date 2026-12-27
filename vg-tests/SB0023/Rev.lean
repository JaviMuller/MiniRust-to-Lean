import SB0023.Tactic

/-!
# SB-0023: `itrev`

`itrev xs ys` moves the trees of `xs` one by one to the front of `ys`.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Rev from "program.json" fn 7 leaving 4, 12, 13, 15

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`itrev xs ys`**. -/
abbrev RevTakes (ns : Rev.Names) (xs ys : List Tr) : Prop :=
  Takes2At o prog gp fp vp (Rev.translation_itrev ns) 13 24 24 24 (forestV xs) (forestV ys) (fun bs es => es = [(forestV (itrev xs ys), bs)])

end

theorem rev_nil {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Rev.Names} (hb : Rev.Body prog ns) (hp : Rev.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) (ys : List Tr) :
    RevTakes o prog gp fp vp ns [] ys := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [itrev]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hE1 := hE _ _ _ _ hv
  clear hE hv
  name24 (o.has List.mem_cons_self) with t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  bytes_norm at t1 t2 o hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_drop hD 1 at 2 6
  own_run 60
  own_end

theorem rev_cons {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Rev.Names} (hb : Rev.Body prog ns) (hp : Rev.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR)
    (hI : VecInsert0To o prog gp fp vp ns.Vec_insert treeTy 40 trR) (x : Tr) (xs ys : List Tr) (hn : ys.length ≤ NODES)
    (ih : RevTakes o prog gp fp vp ns xs (x :: ys)) : RevTakes o prog gp fp vp ns (x :: xs) ys := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [itrev]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  obtain ⟨⟨qI, hqI⟩, lsI, blI, stI, hfI, hI⟩ := hI
  have hI1 := hI x ys (by unfold growCap minCap; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; omega)
  have hM1 := hM x xs
  clear hI hM hn
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE hqM hfM hqI hfI
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hE1 := hE _ _ _ _ hv
  clear hE hv
  name24 (o.has List.mem_cons_self) with t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  bytes_norm at t1 t2 o hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  own_argsL 3 [(forestV (x :: xs), _)] [(forestV ys, _)]
  minirust_call_h (hM1 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs w
  name40 (o.has List.mem_cons_self) with t3
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  bytes_norm at t3 t4 o ⊢
  own_to [MiniRust.fn3]
  replace o := Own.front o (es := [_, _]) (fs := [])
  own_argsL 4 [(forestV ys, _), (treeV x, _)] [(forestV xs, _)]
  minirust_call_h (hI1 _ _ _ _ q1 q2 q3) entering 4
  own_back_insert w2
  name24 (o.has List.mem_cons_self) with t5
  bytes_norm at t5 o ⊢
  own_rec [Rev.translation_itrev]
  replace o := Own.front o (es := [_]) (fs := [])
  own_args 3 [(forestV xs, _), (forestV (x :: ys), _)] []
  minirust_call_h (ih _ _ _ _ q1 q2 q3) entering 3
  own_back bs3
  name24 (o.has List.mem_cons_self) with t6
  bytes_norm at t6 o ⊢
  own_run 60
  own_end

/-- **`itrev`**. -/
theorem rev_takes {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Rev.Names} (hb : Rev.Body prog ns) (hp : Rev.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR)
    (hI : VecInsert0To o prog gp fp vp ns.Vec_insert treeTy 40 trR) (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) :
    ∀ xs ys : List Tr, xs.length + ys.length ≤ NODES → RevTakes o prog gp fp vp ns xs ys
  | [], ys, _ => rev_nil hb hp hE hD ys
  | x :: xs, ys, h => by
    rw [List.length_cons] at h
    exact rev_cons hb hp hE hM hI x xs ys (by omega) (rev_takes hb hp hE hM hI hD xs (x :: ys) (by rw [List.length_cons]; omega))

end MiniRust.VGTest.SB0023
