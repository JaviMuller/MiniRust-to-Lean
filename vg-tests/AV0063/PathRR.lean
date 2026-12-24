import AV0063.Rotations

/-! AV-0063, a case of `splay`'s summary: `x` is on the right of the right child: two rotations to the left. The grandchild on the path is empty (`…e`) or a node (`…n`). -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem splay_rre (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : v < x) (hxw : w < x) (ih : SplayAt o prog gp fp vp ns x .empty) :
    SplayAt o prog gp fp vp ns x (.node v r' (.node w b .empty)) := by
  have e : splay x (.node v r' (.node w b .empty)) = rotL (rotL (.node v r' (.node w b .empty))) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, show w < x by omega, show ¬ x < w by omega, ite_true, ite_false, splay]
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
  obtain ⟨rfl, rfl⟩ := treeAt_empty hTa
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pb
  have hset : ∀ P q, Moved pre [] .empty P q → Moved (pre.set kl (nodeA w pb none al)) [] .empty P q := fun P q h => by rw [List.set_of_getElem?_eq hL0]; exact h
  have rel := fun P q (h : Moved pre [] .empty P q) => lift_r hT0 hbt hv hTr hN (relink_r hL0 hbl hw hTb hNl (hset _ _ h))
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
  have sM := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsMut_summary o prog gp fp vp ns.OptBoxAsMut _ h_OptBoxAsMut p_OptBoxAsMut (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
  have sV := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefMutUnwrap_summary o prog gp fp vp ns.OptRefMutUnwrap _ h_OptRefMutUnwrap p_OptRefMutUnwrap (by decide) kt (at_ + 16)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (treeBytes v pr (some (kl, al))) at_ 8 .Heap
  have sz4 : at_ + 16 + (Splay.c4 : Int) ≤ at_ + 24 := by show at_ + 16 + ((8 : Nat) : Int) ≤ at_ + 24; omega
  have bx4 : BoxAddr (at_ + 16) Splay.c4 := by obtain ⟨g1, g2, g3⟩ := id hbt; show BoxAddr (at_ + 16) 8; exact ⟨by omega, by omega, by omega⟩
  have sT := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) none
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w ++ optPtrBytes pb) []
  bytes_at [hq, hp'] at hT0 hL0 sN sR sU sM sV sT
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
      as_aux_lemma =>
        minirust_walk_at [OptBoxAsMut.Option_as_mut] sM entering 2
        clear sM
        as_aux_lemma =>
          minirust_walk_at [OptRefMutUnwrap.Option_unwrap] sV entering 2
          clear sV
          as_aux_lemma =>
            minirust_walk_at [OptBoxTake.Option_take] sT entering 2
            clear sT
            as_aux_lemma =>
              minirust_walk_to [Splay.translation_splay]
              tree_call (ih _ _ _ (TreeAt.append _ hTa) List.nodup_nil), (TreeAt.lt hTa) entering 3 as P1 q1 hM1
              simp only [splay] at hM1
              have L1 : pre.length = P1.length := hM1.1.symm
              have T1 := hM1.2.1 kt nta
              rw [hT0] at T1
              have K1 := hM1.2.1 kl nla
              rw [hL0] at K1
              have R1 := hM1.2.1 r rna
              rw [hR] at R1
              have hM2 := rel _ _ hM1
              obtain ⟨rfl, -⟩ := treeAt_empty hM1.2.2.choose_spec.1
              clear hT0 hL0 hR'
              bytes_at [hq, hp'] at hM2
              rw [List.set_of_getElem?_eq (l := P1) (i := kl)] at hM2
              on_goal 2 => exact K1
              simp only [List.append_nil, List.nil_append, List.cons_append] at rids
              rw [L1] at ⊢
              tree_go
              as_aux_lemma =>
                minirust_walk_to [RotL.translation_rotate_left]
                obtain ⟨-, -, ids2, hT2, hq2⟩ := id hM2
                tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT2) (hq2.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT2) entering 2 as P2 q2 hM3
                have hM4 := hM2.trans' hq2 hM3
                simp only [rotL] at hM4
                obtain ⟨k2, a2, pr2, pl2, ir2, il2, rfl, m2, G2, hb2, hv2, hTr2, hTl2, hp2⟩ := hM4.root
                obtain ⟨hv20, hv21⟩ := I64.bounds hv2
                have nr2 : k2 ≠ r := fun h => rids (h ▸ m2)
                have R2 := hM4.2.1 r rids
                have L2 := hM4.1.symm
                rw [hR] at R2
                obtain ⟨c20, c21, c22, c23, c24, c25, c26, c27, hc2⟩ := optPtrBytes_eight pr2
                obtain ⟨rfl, -⟩ := treeAt_empty hTl2
                have sZ := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                  optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) none
                    pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' k2 a2 8 .Heap (i64Bytes w ++ optPtrBytes pr2) []
                bytes_at [hc2] at sZ G2
                rw [← L1, L2] at ⊢
                clear L1
                tree_go
                as_aux_lemma =>
                  minirust_walk_at [OptBoxIsNone.Option_is_none] sZ entering 2
                  clear sZ
                  as_aux_lemma =>
                    tree_return hM4

theorem splay_rrn (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : v < x) (hxw : w < x) (ih : SplayAt o prog gp fp vp ns x (.node u a1 a2)) :
    SplayAt o prog gp fp vp ns x (.node v r' (.node w b (.node u a1 a2))) := by
  have e : splay x (.node v r' (.node w b (.node u a1 a2))) = rotL (rotL (.node v r' (.node w b (splay x (.node u a1 a2))))) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, show w < x by omega, show ¬ x < w by omega, ite_true, ite_false]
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
  obtain ⟨u', c1, c2, hs⟩ := splay_node x u a1 a2
  rw [hs]
  have ba : BoxTarget 24 pre pa := boxTarget_of_treeAt hTa
  obtain ⟨ka, aa, pa1, pa2, ia1, ia2, rfl, hia, hA0, hba, hu, -, -⟩ := treeAt_node hTa
  have nka : kl ≠ ka := fun h => nla (by rw [hia, h]; exact List.mem_cons_self)
  have nkr : ka ≠ r := fun h => rna (by rw [hia, ← h]; exact List.mem_cons_self)
  have nkt : kt ≠ ka := fun h => nta (by rw [hia, h]; exact List.mem_cons_self)
  clear hia
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pb
  have hTa' : ∀ X, TreeAt (pre.set kl X) (some (ka, aa)) _ ia := fun X => TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact nla hi)) hTa
  have rel := fun X P q (h : Moved (pre.set kl X) ia (.node u' c1 c2) P q) => lift_r hT0 hbt hv hTr hN (relink_r hL0 hbl hw hTb hNl h)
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
  have sM := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsMut_summary o prog gp fp vp ns.OptBoxAsMut _ h_OptBoxAsMut p_OptBoxAsMut (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
  have sV := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefMutUnwrap_summary o prog gp fp vp ns.OptRefMutUnwrap _ h_OptRefMutUnwrap p_OptRefMutUnwrap (by decide) kt (at_ + 16)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (treeBytes v pr (some (kl, al))) at_ 8 .Heap
  have sz4 : at_ + 16 + (Splay.c4 : Int) ≤ at_ + 24 := by show at_ + 16 + ((8 : Nat) : Int) ≤ at_ + 24; omega
  have bx4 : BoxAddr (at_ + 16) Splay.c4 := by obtain ⟨g1, g2, g3⟩ := id hbt; show BoxAddr (at_ + 16) 8; exact ⟨by omega, by omega, by omega⟩
  have sT := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) (some (ka, aa))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w ++ optPtrBytes pb) []
  bytes_at [hq, hp'] at hT0 hL0 sN sR sU sM sV sT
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
      as_aux_lemma =>
        minirust_walk_at [OptBoxAsMut.Option_as_mut] sM entering 2
        clear sM
        as_aux_lemma =>
          minirust_walk_at [OptRefMutUnwrap.Option_unwrap] sV entering 2
          clear sV
          as_aux_lemma =>
            minirust_walk_at [OptBoxTake.Option_take] sT entering 2
            clear sT
            as_aux_lemma =>
              minirust_walk_to [Splay.translation_splay]
              tree_call (ih _ _ _ (TreeAt.append _ (hTa' _)) hNa), (fun i hi => by rw [List.length_set]; exact TreeAt.lt hTa i hi) entering 3 as P1 q1 hM1
              rw [hs] at hM1
              have L1 : pre.length = P1.length := by rw [hM1.1, List.length_set]
              have T1 := hM1.2.1 kt nta
              rw [List.getElem?_set_ne (Ne.symm ntl), hT0] at T1
              have K1 := hM1.2.1 kl nla
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hL0).1] at K1
              have R1 := hM1.2.1 r rna
              rw [List.getElem?_set_ne hrl', hR] at R1
              have hM2 := rel _ _ _ hM1
              obtain ⟨k1, a1, -, -, -, -, rfl, m1, -, -, -, -, -, -⟩ := hM1.root
              have nk1 : kl ≠ k1 := hM1.ne nla
              have nt1 : kt ≠ k1 := hM1.ne nta
              have nr1 : k1 ≠ r := fun h => rna (h ▸ m1)
              have bQ : BoxTarget 24 P1 (some (k1, a1)) := hM1.target
              obtain ⟨hbx, bd, bk, hbd, hBB⟩ := id bQ
              clear hT0 hL0 hR'
              bytes_at [hq, hp'] at hM2
              rw [L1] at ⊢
              tree_go
              as_aux_lemma =>
                minirust_walk_to [RotL.translation_rotate_left]
                obtain ⟨-, -, ids2, hT2, hq2⟩ := id hM2
                tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT2) (hq2.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT2) entering 2 as P2 q2 hM3
                have hM4 := hM2.trans' hq2 hM3
                simp only [rotL] at hM4
                obtain ⟨k2, a2, pr2, pl2, ir2, il2, rfl, m2, G2, hb2, hv2, hTr2, hTl2, hp2⟩ := hM4.root
                obtain ⟨hv20, hv21⟩ := I64.bounds hv2
                have nr2 : k2 ≠ r := fun h => rids (h ▸ m2)
                have R2 := hM4.2.1 r rids
                have L2 := hM4.1.symm
                rw [hR] at R2
                obtain ⟨c20, c21, c22, c23, c24, c25, c26, c27, hc2⟩ := optPtrBytes_eight pr2
                have bP : BoxTarget 24 P2 pl2 := boxTarget_of_treeAt hTl2
                obtain ⟨k3, a3, _, _, _, _, rfl, -, -, -, -, -, -⟩ := treeAt_node hTl2
                have sZ := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                  optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (k3, a3))
                    pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' k2 a2 8 .Heap (i64Bytes w ++ optPtrBytes pr2) []
                bytes_at [hc2] at sZ G2
                rw [← L1, L2] at ⊢
                clear L1
                tree_go
                as_aux_lemma =>
                  minirust_walk_at [OptBoxIsNone.Option_is_none] sZ entering 2
                  clear sZ
                  as_aux_lemma =>
                    minirust_walk_to [RotL.translation_rotate_left]
                    obtain ⟨-, -, ids3, hT3, hq3⟩ := id hM4
                    tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT3) (hq3.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT3) entering 2 as P3 q3 hF
                    have hG := hM4.trans' hq3 hF
                    simp only [rotL] at hG
                    obtain ⟨k3, a3, pr3, pl3, ir3, il3, rfl, m3, G3, hb3, hv3, hTr3, hTl3, hp3⟩ := hG.root
                    obtain ⟨hv30, hv31⟩ := I64.bounds hv3
                    have nr3 : k3 ≠ r := fun h => rids (h ▸ m3)
                    have R3 := hG.2.1 r rids
                    have L3 := hG.1.symm
                    rw [hR] at R3
                    obtain ⟨c30, c31, c32, c33, c34, c35, c36, c37, hc3⟩ := optPtrBytes_eight pr3
                    bytes_at [hc3] at G3
                    rw [← L2, L3] at ⊢
                    clear L2
                    tree_go
                    as_aux_lemma =>
                      tree_return hG

end MiniRust.VGTest.AV0063
