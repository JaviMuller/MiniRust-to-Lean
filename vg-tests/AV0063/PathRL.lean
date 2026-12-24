import AV0063.Rotations

/-! AV-0063, a case of `splay`'s summary: `x` is on the left of the right child: a rotation of the child to the right, then one of the root to the left. The grandchild on the path is empty (`…e`) or a node (`…n`). -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem splay_rle (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : v < x) (hxw : x < w) (ih : SplayAt o prog gp fp vp ns x .empty) :
    SplayAt o prog gp fp vp ns x (.node v r' (.node w .empty a)) := by
  have e : splay x (.node v r' (.node w .empty a)) = rotL (.node v r' (rotR (.node w .empty a))) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, show x < w by omega, show ¬ w < x by omega, ite_true, ite_false, splay]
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
  obtain ⟨rfl, rfl⟩ := treeAt_empty hTb
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pa
  have hset : ∀ P q, Moved pre [] .empty P q → Moved (pre.set kl (nodeA w none pa al)) [] .empty P q := fun P q h => by rw [List.set_of_getElem?_eq hL0]; exact h
  have rel := fun P q (h : Moved pre [] .empty P q) => relink_l hL0 hbl hw hTa hNl (hset _ _ h)
  have rel' := fun P t h => lift_r (P := P) (t := t) hT0 hbt hv hTr hN h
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
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w) (optPtrBytes pa)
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
              tree_call (ih _ _ _ (TreeAt.append _ hTb) List.nodup_nil), (TreeAt.lt hTb) entering 3 as P1 q1 hM1
              simp only [splay] at hM1
              have L1 : pre.length = P1.length := hM1.1.symm
              have T1 := hM1.2.1 kt ntb
              rw [hT0] at T1
              have K1 := hM1.2.1 kl nlb
              rw [hL0] at K1
              have R1 := hM1.2.1 r rnb
              rw [hR] at R1
              have hM2 := rel _ _ hM1
              obtain ⟨rfl, -⟩ := treeAt_empty hM1.2.2.choose_spec.1
              clear hT0 hL0 hR'
              have hM5 := rel' _ _ hM2
              bytes_at [hq, hp'] at hM5
              rw [List.set_of_getElem?_eq (l := P1) (i := kl)] at hM5
              on_goal 2 => exact K1
              simp only [List.append_nil, List.nil_append, List.cons_append] at rids
              have sS := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                optBoxIsSome_summary o prog gp fp vp ns.OptBoxIsSome _ h_OptBoxIsSome p_OptBoxIsSome (by decide) none
                  pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w) (optPtrBytes pa)
              bytes_at [hp'] at sS
              rw [L1] at ⊢
              tree_go
              as_aux_lemma =>
                minirust_walk_at [OptBoxIsSome.Option_is_some] sS entering 2
                clear sS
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
                    obtain ⟨-, -, ids2, hT2, hq2⟩ := id hM5
                    tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT2) (hq2.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT2) entering 2 as P2 q2 hF
                    have hG := hM5.trans' hq2 hF
                    simp only [rotL] at hG
                    obtain ⟨k2, a2, pr2, pl2, ir2, il2, rfl, m2, G2, hb2, hv2, hTr2, hTl2, hp2⟩ := hG.root
                    obtain ⟨hv20, hv21⟩ := I64.bounds hv2
                    have nr2 : k2 ≠ r := fun h => rids (h ▸ m2)
                    have R2 := hG.2.1 r rids
                    have L2 := hG.1.symm
                    rw [hR] at R2
                    obtain ⟨c20, c21, c22, c23, c24, c25, c26, c27, hc2⟩ := optPtrBytes_eight pr2
                    bytes_at [hc2] at G2
                    rw [← L1, L2] at ⊢
                    clear L1
                    tree_go
                    as_aux_lemma =>
                      tree_return hG

theorem splay_rln (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (hb : Splay.Body prog ns) (hp : Splay.Ptrs fp ns) (x : Int) (hx : MiniRust.I64 x)
    {v w u : Int} {a a1 a2 b r' : BinTree} (hvw : v < x) (hxw : x < w) (ih : SplayAt o prog gp fp vp ns x (.node u a1 a2)) :
    SplayAt o prog gp fp vp ns x (.node v r' (.node w (.node u a1 a2) a)) := by
  have e : splay x (.node v r' (.node w (.node u a1 a2) a)) = rotL (.node v r' (rotR (.node w (splay x (.node u a1 a2)) a))) := by
    rw [splay.eq_def]; simp only [show ¬ v = x by omega, show v < x by omega, show ¬ x < v by omega, show x < w by omega, show ¬ w < x by omega, ite_true, ite_false]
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
  have bb : BoxTarget 24 pre pb := boxTarget_of_treeAt hTb
  obtain ⟨ka, aa, pa1, pa2, ia1, ia2, rfl, hia, hA0, hba, hu, -, -⟩ := treeAt_node hTb
  have nka : kl ≠ ka := fun h => nlb (by rw [hia, h]; exact List.mem_cons_self)
  have nkr : ka ≠ r := fun h => rnb (by rw [hia, ← h]; exact List.mem_cons_self)
  have nkt : kt ≠ ka := fun h => ntb (by rw [hia, h]; exact List.mem_cons_self)
  clear hia
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hp'⟩ := optPtrBytes_eight pa
  have hTb' : ∀ X, TreeAt (pre.set kl X) (some (ka, aa)) _ ib := fun X => TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact nlb hi)) hTb
  have rel := fun X P q (h : Moved (pre.set kl X) ib (.node u' c1 c2) P q) => relink_l hL0 hbl hw hTa hNl h
  have rel' := fun X P q t h => relink_r (X := X) (P := P) (q := q) (t := t) hT0 hbt hv hTr hN h
  have ntil : kt ∉ kl :: (ib ++ ia) := by simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨ntl, by tauto⟩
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
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w) (optPtrBytes pa)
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
              tree_call (ih _ _ _ (TreeAt.append _ (hTb' _)) hNb), (fun i hi => by rw [List.length_set]; exact TreeAt.lt hTb i hi) entering 3 as P1 q1 hM1
              rw [hs] at hM1
              have L1 : pre.length = P1.length := by rw [hM1.1, List.length_set]
              have T1 := hM1.2.1 kt ntb
              rw [List.getElem?_set_ne (Ne.symm ntl), hT0] at T1
              have K1 := hM1.2.1 kl nlb
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hL0).1] at K1
              have R1 := hM1.2.1 r rnb
              rw [List.getElem?_set_ne hrl', hR] at R1
              have hM2 := rel _ _ _ hM1
              obtain ⟨k1, a1, -, -, -, -, rfl, m1, -, -, -, -, -, -⟩ := hM1.root
              have nk1 : kl ≠ k1 := hM1.ne nlb
              have nt1 : kt ≠ k1 := hM1.ne ntb
              have nr1 : k1 ≠ r := fun h => rnb (h ▸ m1)
              have bQ : BoxTarget 24 P1 (some (k1, a1)) := hM1.target
              obtain ⟨hbx, bd, bk, hbd, hBB⟩ := id bQ
              clear hT0 hL0 hR'
              bytes_at [hq, hp'] at hM2
              have sS := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                optBoxIsSome_summary o prog gp fp vp ns.OptBoxIsSome _ h_OptBoxIsSome p_OptBoxIsSome (by decide) (some (k1, a1))
                  pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al 8 .Heap (i64Bytes w) (optPtrBytes pa)
              have sT2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) (some (kl, al))
                  pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
              have sW := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                optBoxUnwrap_summary o prog gp fp vp ns.OptBoxUnwrap _ h_OptBoxUnwrap p_OptBoxUnwrap (by decide) kl al
                  pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' 
              bytes_at [hq, hp'] at sS sT2 sW
              rw [L1] at ⊢
              tree_go
              as_aux_lemma =>
                minirust_walk_at [OptBoxIsSome.Option_is_some] sS entering 2
                clear sS
                as_aux_lemma =>
                  minirust_walk_at [OptBoxTake.Option_take] sT2 entering 2
                  clear sT2
                  as_aux_lemma =>
                    minirust_walk_at [OptBoxUnwrap.Option_unwrap] sW entering 2
                    clear sW
                    as_aux_lemma =>
                      minirust_walk_to [RotR.translation_rotate_right]
                      obtain ⟨-, -, ids2, hT2, hq2⟩ := id hM2
                      have nt2 : kt ∉ ids2 := fun h => ntil (hq2.subset h)
                      have hT2' : ∀ X, TreeAt (List.set _ kt X) _ _ ids2 := fun X => TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact nt2 hi)) hT2
                      tree_call (rotate_right_tree o prog gp fp vp ns.RotR h_RotR p_RotR (TreeAt.append _ (hT2' _)) (hq2.nodup_iff.mpr hNl)), (TreeAt.lt (hT2' _)) entering 2 as P2 q2 hM3
                      simp only [rotR] at hM3
                      have T2 := hM3.2.1 kt nt2
                      rw [List.getElem?_set_self (by rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp T1).1)] at T2
                      have hM5 := rel' _ _ _ _ (hM2.trans_set hq2 hM3)
                      bytes_at [hq] at hM5
                      obtain ⟨k2, a2, -, -, -, -, rfl, m2, -, -, -, -, -, -⟩ := hM3.root
                      have nt2' : kt ≠ k2 := hM3.ne nt2
                      have rn2 : r ∉ ids2 := fun h => rids (List.mem_cons_of_mem _ (List.mem_append.mpr (by have := hq2.subset h; tauto)))
                      have nr2 : k2 ≠ r := fun h => rn2 (h ▸ m2)
                      have bP : BoxTarget 24 P2 (some (k2, a2)) := hM3.target
                      obtain ⟨hbx2, bd2, bk2, hbd2, hBB2⟩ := id bP
                      have R2 := hM3.2.1 r rn2
                      rw [List.getElem?_set_ne hrt, List.getElem?_set_ne hrl', R1] at R2
                      have L2 : P1.length = P2.length := by rw [hM3.1, List.length_set, List.length_set]
                      rw [L2] at ⊢
                      tree_go
                      have sZ := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
                        optBoxIsNone_summary o prog gp fp vp ns.OptBoxIsNone _ h_OptBoxIsNone p_OptBoxIsNone (by decide) (some (k2, a2))
                          pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kt at_ 8 .Heap (i64Bytes v ++ optPtrBytes pr) []
                      bytes_at [hq] at sZ
                      tree_go
                      as_aux_lemma =>
                        minirust_walk_at [OptBoxIsNone.Option_is_none] sZ entering 2
                        clear sZ
                        as_aux_lemma =>
                          minirust_walk_to [RotL.translation_rotate_left]
                          obtain ⟨-, -, ids4, hT4, hq4⟩ := id hM5
                          tree_call (rotate_left_tree o prog gp fp vp ns.RotL h_RotL p_RotL (TreeAt.append _ hT4) (hq4.nodup_iff.mpr (by first | exact hN | simpa only [List.append_nil, List.cons_append] using hN))), (TreeAt.lt hT4) entering 2 as P4 q4 hF
                          have hG := hM5.trans' hq4 hF
                          simp only [rotL] at hG
                          obtain ⟨k4, a4, pr4, pl4, ir4, il4, rfl, m4, G4, hb4, hv4, hTr4, hTl4, hp4⟩ := hG.root
                          obtain ⟨hv40, hv41⟩ := I64.bounds hv4
                          have nr4 : k4 ≠ r := fun h => rids (h ▸ m4)
                          have R4 := hG.2.1 r rids
                          have L4 := hG.1.symm
                          rw [hR] at R4
                          obtain ⟨c40, c41, c42, c43, c44, c45, c46, c47, hc4⟩ := optPtrBytes_eight pr4
                          bytes_at [hc4] at G4
                          rw [← L2, ← L1, L4] at ⊢
                          clear L2 L1
                          tree_go
                          as_aux_lemma =>
                            tree_return hG

end MiniRust.VGTest.AV0063
