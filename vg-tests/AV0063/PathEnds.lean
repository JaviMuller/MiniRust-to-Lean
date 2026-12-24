import AV0063.Rotations

/-! AV-0063, a case of `splay`'s summary: the search ends at the root: an empty tree, `x` at the root, no child on `x`'s side. -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem splay_empty (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x) : SplayAt o prog gp fp vp ns x .empty := by
  have e : splay x .empty = .empty := by rw [splay.eq_def]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hM := Moved.refl hT
  obtain ⟨rfl, rfl⟩ := treeAt_empty hT
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, optPtrBytes_none, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to []
  tree_return hM

theorem splay_found (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {l r' : BinTree} : SplayAt o prog gp fp vp ns x (.node x l r') := by
  have e : splay x (.node x l r') = .node x l r' := by rw [splay.eq_def]; simp only [ite_true]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hM := Moved.refl hT
  have rids := tree_slot hT hR
  obtain ⟨kt, at_, pl, pr, il, ir, rfl, rfl, hT0, hbt, hv, hTl, hTr⟩ := treeAt_node hT
  obtain ⟨hv0, hv1⟩ := I64.bounds hv
  have hrt : kt ≠ r := fun h => rids (by simp [h])
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := optPtrBytes_eight pr
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pl
  bytes_at [hq, hp'] at hT0
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, optPtrBytes_none, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_to []
  tree_return hM

theorem splay_l_empty (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v : Int} {r' : BinTree} (hvw : x < v) : SplayAt o prog gp fp vp ns x (.node v .empty r') := by
  have e : splay x (.node v .empty r') = (.node v .empty r') := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show x < v by omega, show ¬ v < x by omega, ite_true, ite_false]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hM := Moved.refl hT
  have rids := tree_slot hT hR
  obtain ⟨kt, at_, pl, pr, il, ir, rfl, rfl, hT0, hbt, hv, hTl, hTr⟩ := treeAt_node hT
  obtain ⟨hv0, hv1⟩ := I64.bounds hv
  have hrt : kt ≠ r := fun h => rids (by simp [h])
  obtain ⟨rfl, rfl⟩ := treeAt_empty hTl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := optPtrBytes_eight pr
  have sN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) none
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v) (optPtrBytes pr)
  bytes_at [hq] at hT0 sN
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, optPtrBytes_none, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [OptBoxIsNone.Option_is_none] sN entering 2
  clear sN
  minirust_walk_to []
  tree_return hM

theorem splay_r_empty (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v : Int} {r' : BinTree} (hvw : v < x) : SplayAt o prog gp fp vp ns x (.node v r' .empty) := by
  have e : splay x (.node v r' .empty) = (.node v r' .empty) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, ite_true, ite_false]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hM := Moved.refl hT
  have rids := tree_slot hT hR
  obtain ⟨kt, at_, pr, pl, ir, il, rfl, rfl, hT0, hbt, hv, hTr, hTl⟩ := treeAt_node hT
  obtain ⟨hv0, hv1⟩ := I64.bounds hv
  have hrt : kt ≠ r := fun h => rids (by simp [h])
  obtain ⟨rfl, rfl⟩ := treeAt_empty hTl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := optPtrBytes_eight pr
  have sN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) none
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
  bytes_at [hq] at hT0 sN
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, optPtrBytes_none, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [OptBoxIsNone.Option_is_none] sN entering 2
  clear sN
  minirust_walk_to []
  tree_return hM

end MiniRust.VGTest.AV0063
