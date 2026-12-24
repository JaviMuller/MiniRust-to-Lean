import AV0063.Rotations

/-! AV-0063, a case of `splay`'s summary: `x` is at the root's child: one rotation. -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem splay_l_eq (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : x < v) (hxw : x = w) :
    SplayAt o prog gp fp vp ns x (.node v (.node w a b) r') := by
  have e : splay x (.node v (.node w a b) r') = rotR (.node v (.node w a b) r') := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show x < v by omega, show ¬ v < x by omega, show ¬ x < w by omega, show ¬ w < x by omega, ite_true, ite_false]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have rids := tree_slot hT hR
  obtain ⟨kt, at_, pl, pr, il, ir, rfl, rfl, hT0, hbt, hv, hTl, hTr⟩ := treeAt_node hT
  obtain ⟨hv0, hv1⟩ := I64.bounds hv
  obtain ⟨kl, al, pa, pb, ia, ib, rfl, rfl, hL0, hbl, hw, hTa, hTb⟩ := treeAt_node hTl
  obtain ⟨hw0, hw1⟩ := I64.bounds hw
  have hrt : kt ≠ r := fun h => rids (by simp [h])
  have hrl' : kl ≠ r := fun h => rids (by simp [h])
  have ntl : kt ≠ kl := by rintro rfl; simp at hN
  have nta : kt ∉ ia := fun h => by simp [h] at hN
  have ntb : kt ∉ ib := fun h => by simp [h] at hN
  have rna : r ∉ ia := fun h => rids (by simp [h])
  have rnb : r ∉ ib := fun h => rids (by simp [h])
  have hNl : (kl :: (ia ++ ib)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.cons_append, List.mem_append, List.mem_cons] at hN ⊢; tauto
  have nla : kl ∉ ia := fun h => (List.nodup_cons.mp hNl).1 (by simp [h])
  have nlb : kl ∉ ib := fun h => (List.nodup_cons.mp hNl).1 (by simp [h])
  have hNa : ia.Nodup := by simp only [List.nodup_cons, List.nodup_append] at hNl; tauto
  have hNb : ib.Nodup := by simp only [List.nodup_cons, List.nodup_append] at hNl; tauto
  have bT : BoxTarget 24 pre (some (kl, al)) := boxTarget_of_treeAt hTl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := optPtrBytes_eight pr
  have hM := Moved.refl hT
  have sN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v) (optPtrBytes pr)
  have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsRef_summary o prog gp fp vp ns.OptBoxAsRef _ h_OptBoxAsRef p_OptBoxAsRef (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v) (optPtrBytes pr)
  have sU := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefUnwrap_summary o prog gp fp vp ns.OptRefUnwrap _ h_OptRefUnwrap p_OptRefUnwrap (by decide) kt (at_ + 8)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (treeBytes v (some (kl, al)) pr) at_ 8 .Heap
  have sz2 : at_ + 8 + (Splay.c2 : Int) ≤ at_ + 24 := by show at_ + 8 + ((8 : Nat) : Int) ≤ at_ + 24; omega
  have bx2 : BoxAddr (at_ + 8) Splay.c2 := by obtain ⟨g1, g2, g3⟩ := id hbt; show BoxAddr (at_ + 8) 8; exact ⟨by omega, by omega, by omega⟩
  bytes_at [hq] at hT0 sN sR sU
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pb
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, hn'⟩ := optPtrBytes_eight pa
  bytes_at [hp', hn'] at hL0
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [OptBoxIsNone.Option_is_none] sN entering 2
  clear sN
  as_aux_lemma =>
    minirust_walk_at [OptBoxAsRef.Option_as_ref] sR entering 2
    clear sR
    as_aux_lemma =>
      minirust_walk_at [OptRefUnwrap.Option_unwrap] sU entering 2
      clear sU
      have sZ := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
        optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (kl, al))
          pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v) (optPtrBytes pr)
      bytes_at [hq] at sZ
      tree_go
      as_aux_lemma =>
        minirust_walk_at [OptBoxIsNone.Option_is_none] sZ entering 2
        clear sZ
        as_aux_lemma =>
          minirust_walk_to [RotR.translation_rotate_right]
          obtain ⟨-, -, ids1, hT1, hq1⟩ := id hM
          tree_call (rotate_right_tree o prog gp fp vp ns.RotR h_RotR p_RotR (TreeAt.append _ hT1) (hq1.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT1) entering 2 as P1 q1 hF
          have hG := hM.trans' hq1 hF
          simp only [rotR] at hG
          obtain ⟨k1, a1, pl1, pr1, il1, ir1, rfl, m1, G1, hb1, hv1, hTl1, hTr1, hp1⟩ := hG.root
          obtain ⟨hv10, hv11⟩ := I64.bounds hv1
          have nr1 : k1 ≠ r := fun h => rids (h ▸ m1)
          have R1 := hG.2.1 r rids
          have L1 := hG.1.symm
          rw [hR] at R1
          obtain ⟨c10, c11, c12, c13, c14, c15, c16, c17, hc1⟩ := optPtrBytes_eight pr1
          bytes_at [hc1] at G1
          rw [L1] at ⊢
          tree_go
          as_aux_lemma =>
            tree_return hG

theorem splay_r_eq (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : v < x) (hxw : x = w) :
    SplayAt o prog gp fp vp ns x (.node v r' (.node w b a)) := by
  have e : splay x (.node v r' (.node w b a)) = rotL (.node v r' (.node w b a)) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, show ¬ x < w by omega, show ¬ w < x by omega, ite_true, ite_false]
  intro pt ids pre hT hN k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  rw [e]
  minirust_open hb hp
  minirust_only [Splay.translation_splay, Splay.ptr_drop_in_place]
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have rids := tree_slot hT hR
  obtain ⟨kt, at_, pr, pl, ir, il, rfl, rfl, hT0, hbt, hv, hTr, hTl⟩ := treeAt_node hT
  obtain ⟨hv0, hv1⟩ := I64.bounds hv
  obtain ⟨kl, al, pb, pa, ib, ia, rfl, rfl, hL0, hbl, hw, hTb, hTa⟩ := treeAt_node hTl
  obtain ⟨hw0, hw1⟩ := I64.bounds hw
  have hrt : kt ≠ r := fun h => rids (by simp [h])
  have hrl' : kl ≠ r := fun h => rids (by simp [h])
  have ntl : kt ≠ kl := by rintro rfl; simp at hN
  have nta : kt ∉ ia := fun h => by simp [h] at hN
  have ntb : kt ∉ ib := fun h => by simp [h] at hN
  have rna : r ∉ ia := fun h => rids (by simp [h])
  have rnb : r ∉ ib := fun h => rids (by simp [h])
  have hNl : (kl :: (ib ++ ia)).Nodup := by
    simp only [List.nodup_cons, List.nodup_append, List.cons_append, List.mem_append, List.mem_cons] at hN ⊢; tauto
  have nla : kl ∉ ia := fun h => (List.nodup_cons.mp hNl).1 (by simp [h])
  have nlb : kl ∉ ib := fun h => (List.nodup_cons.mp hNl).1 (by simp [h])
  have hNa : ia.Nodup := by simp only [List.nodup_cons, List.nodup_append] at hNl; tauto
  have hNb : ib.Nodup := by simp only [List.nodup_cons, List.nodup_append] at hNl; tauto
  have bT : BoxTarget 24 pre (some (kl, al)) := boxTarget_of_treeAt hTl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := optPtrBytes_eight pr
  have hM := Moved.refl hT
  have sN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
  have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsRef_summary o prog gp fp vp ns.OptBoxAsRef _ h_OptBoxAsRef p_OptBoxAsRef (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
  have sU := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefUnwrap_summary o prog gp fp vp ns.OptRefUnwrap _ h_OptRefUnwrap p_OptRefUnwrap (by decide) kt (at_ + 16)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (treeBytes v pr (some (kl, al))) at_ 8 .Heap
  have sz2 : at_ + 16 + (Splay.c2 : Int) ≤ at_ + 24 := by show at_ + 16 + ((8 : Nat) : Int) ≤ at_ + 24; omega
  have bx2 : BoxAddr (at_ + 16) Splay.c2 := by obtain ⟨g1, g2, g3⟩ := id hbt; show BoxAddr (at_ + 16) 8; exact ⟨by omega, by omega, by omega⟩
  bytes_at [hq] at hT0 sN sR sU
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pb
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, hn'⟩ := optPtrBytes_eight pa
  bytes_at [hp', hn'] at hL0
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes_some, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [OptBoxIsNone.Option_is_none] sN entering 2
  clear sN
  as_aux_lemma =>
    minirust_walk_at [OptBoxAsRef.Option_as_ref] sR entering 2
    clear sR
    as_aux_lemma =>
      minirust_walk_at [OptRefUnwrap.Option_unwrap] sU entering 2
      clear sU
      have sZ := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
        optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (kl, al))
          pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
      bytes_at [hq] at sZ
      tree_go
      as_aux_lemma =>
        minirust_walk_at [OptBoxIsNone.Option_is_none] sZ entering 2
        clear sZ
        as_aux_lemma =>
          minirust_walk_to [RotL.translation_rotate_left]
          obtain ⟨-, -, ids1, hT1, hq1⟩ := id hM
          tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT1) (hq1.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT1) entering 2 as P1 q1 hF
          have hG := hM.trans' hq1 hF
          simp only [rotL] at hG
          obtain ⟨k1, a1, pr1, pl1, ir1, il1, rfl, m1, G1, hb1, hv1, hTr1, hTl1, hp1⟩ := hG.root
          obtain ⟨hv10, hv11⟩ := I64.bounds hv1
          have nr1 : k1 ≠ r := fun h => rids (h ▸ m1)
          have R1 := hG.2.1 r rids
          have L1 := hG.1.symm
          rw [hR] at R1
          obtain ⟨c10, c11, c12, c13, c14, c15, c16, c17, hc1⟩ := optPtrBytes_eight pr1
          bytes_at [hc1] at G1
          rw [L1] at ⊢
          tree_go
          as_aux_lemma =>
            tree_return hG

end MiniRust.VGTest.AV0063
