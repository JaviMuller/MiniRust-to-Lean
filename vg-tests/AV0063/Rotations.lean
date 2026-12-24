import AV0063.Defs

/-! AV-0063: the two rotations. Each relinks two nodes. -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **Summary of `rotate_right(h)`**, `h` the node at `kh` whose left child is the node `x` at `kx`: `x` is returned, with `h` as
its right child, and `x`'s former right child `b` is `h`'s left child. -/
theorem rotate_right_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RotR.Names) (hb : RotR.Body prog ns) (hp : RotR.Ptrs fp ns)
    (vh vx : Int) (a b c : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String) (kh kx : Nat) (ah ax : Int),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kh]? = some (nodeA vh (some (kx, ax)) c ah) → BoxAddr ah 24 →
      pre[kx]? = some (nodeA vx a b ax) → BoxAddr ax 24 → kh ≠ kx →
      BoxTarget 24 pre b → (∀ p, b = some p → kh ≠ p.1 ∧ kx ≠ p.1) →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kh (nodeA vh b c ah)).set kx (nodeA vx a (some (kh, ah)) ax)) r raddr 8 (ptrBytes kx ax).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotR.translation_rotate_right ns) 17 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kh kx ah ax hk hslot hr h0 h1 hH hh hX hx hhx hB hBn
  subst hk
  minirust_open hb hp
  minirust_only [RotR.translation_rotate_right, RotR.ptr_drop_in_place]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hrh : kh ≠ r := fun h => by rw [← h, hH] at hR; simp at hR
  have hrx : kx ≠ r := fun h => by rw [← h, hX] at hR; simp at hR
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ := optPtrBytes_eight a
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := optPtrBytes_eight c
  have s1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) (some (kx, ax))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kh ah 8 .Heap (i64Bytes vh) (optPtrBytes c)
  have s2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxUnwrap_summary o prog gp fp vp ns.OptBoxUnwrap _ h_OptBoxUnwrap p_OptBoxUnwrap (by decide) kx ax
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have s3 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) b
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 .Heap (i64Bytes vx ++ optPtrBytes a) []
  have e : (((pre.set kh (nodeA vh none c ah)).set kx (nodeA vx a none ax)).set kh (nodeA vh b c ah)).set kx (nodeA vx a (some (kh, ah)) ax) =
      (pre.set kh (nodeA vh b c ah)).set kx (nodeA vx a (some (kh, ah)) ax) := by
    rw [List.set_comm _ _ hhx, List.set_set, List.set_comm _ _ hhx.symm, List.set_set]
  rw [← e]
  clear e hslot
  simp only [nodeA, treeBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, ha, hc, optPtrBytes_some, optPtrBytes_none, ptrBytes,
    List.replicate_succ, List.replicate_zero,
    List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat] at *
  rcases b with _ | ⟨kb, ab⟩
  · clear hB hBn
    minirust_facts
    simp only [soloMachine, callFrame1, optPtrBytes_none, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at *
    minirust_walk_at [OptBoxTake.Option_take] s1 entering 2
    minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
    minirust_walk_at [OptBoxTake.Option_take] s3 entering 2
    minirust_walk_to []
    minirust_return_any
  · obtain ⟨hbx, bd, bk, hbd, hBB⟩ := hB
    obtain ⟨hhb, hxb⟩ := hBn _ rfl
    clear hBn
    minirust_facts
    simp only [soloMachine, callFrame1, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at *
    minirust_walk_at [OptBoxTake.Option_take] s1 entering 2
    minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
    minirust_walk_at [OptBoxTake.Option_take] s3 entering 2
    minirust_walk_to []
    minirust_return_any

/-- **Summary of `rotate_left(h)`**, `h` the node at `kh` whose right child is the node `x` at `kx`: `x` is returned, with `h` as
its left child, and `x`'s former left child `b` is `h`'s right child. -/
theorem rotate_left_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RotL.Names) (hb : RotL.Body prog ns) (hp : RotL.Ptrs fp ns)
    (vh vx : Int) (a b c : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String) (kh kx : Nat) (ah ax : Int),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kh]? = some (nodeA vh a (some (kx, ax)) ah) → BoxAddr ah 24 →
      pre[kx]? = some (nodeA vx b c ax) → BoxAddr ax 24 → kh ≠ kx →
      BoxTarget 24 pre b → (∀ p, b = some p → kh ≠ p.1 ∧ kx ≠ p.1) →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kh (nodeA vh a b ah)).set kx (nodeA vx (some (kh, ah)) c ax)) r raddr 8 (ptrBytes kx ax).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotL.translation_rotate_left ns) 17 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kh kx ah ax hk hslot hr h0 h1 hH hh hX hx hhx hB hBn
  subst hk
  minirust_open hb hp
  minirust_only [RotL.translation_rotate_left, RotL.ptr_drop_in_place]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hrh : kh ≠ r := fun h => by rw [← h, hH] at hR; simp at hR
  have hrx : kx ≠ r := fun h => by rw [← h, hX] at hR; simp at hR
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ := optPtrBytes_eight a
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := optPtrBytes_eight c
  have s1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) (some (kx, ax))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kh ah 8 .Heap (i64Bytes vh ++ optPtrBytes a) []
  have s2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxUnwrap_summary o prog gp fp vp ns.OptBoxUnwrap _ h_OptBoxUnwrap p_OptBoxUnwrap (by decide) kx ax
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have s3 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxTake_summary o prog gp fp vp ns.OptBoxTake _ h_OptBoxTake p_OptBoxTake (by decide) b
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 .Heap (i64Bytes vx) (optPtrBytes c)
  have e : (((pre.set kh (nodeA vh a none ah)).set kx (nodeA vx none c ax)).set kh (nodeA vh a b ah)).set kx (nodeA vx (some (kh, ah)) c ax) =
      (pre.set kh (nodeA vh a b ah)).set kx (nodeA vx (some (kh, ah)) c ax) := by
    rw [List.set_comm _ _ hhx, List.set_set, List.set_comm _ _ hhx.symm, List.set_set]
  rw [← e]
  clear e hslot
  simp only [nodeA, treeBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, ha, hc, optPtrBytes_some, optPtrBytes_none, ptrBytes,
    List.replicate_succ, List.replicate_zero,
    List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat] at *
  rcases b with _ | ⟨kb, ab⟩
  · clear hB hBn
    minirust_facts
    simp only [soloMachine, callFrame1, optPtrBytes_none, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at *
    minirust_walk_at [OptBoxTake.Option_take] s1 entering 2
    minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
    minirust_walk_at [OptBoxTake.Option_take] s3 entering 2
    minirust_walk_to []
    minirust_return_any
  · obtain ⟨hbx, bd, bk, hbd, hBB⟩ := hB
    obtain ⟨hhb, hxb⟩ := hBn _ rfl
    clear hBn
    minirust_facts
    simp only [soloMachine, callFrame1, optPtrBytes_some, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at *
    minirust_walk_at [OptBoxTake.Option_take] s1 entering 2
    minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
    minirust_walk_at [OptBoxTake.Option_take] s3 entering 2
    minirust_walk_to []
    minirust_return_any

/-- The rotation of a tree in memory. -/
theorem rotate_right_tree (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RotR.Names) (hb : RotR.Body prog ns) (hp : RotR.Ptrs fp ns)
    {vh vx : Int} {ta tb tc : BinTree} {pre : List Allocation} {kh : Nat} {ah : Int} {ids : List Nat}
    (hT : TreeAt pre (some (kh, ah)) (.node vh (.node vx ta tb) tc) ids) (hN : ids.Nodup) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      Reaches o (fun m => ∃ A q, Moved pre ids (rotR (.node vh (.node vx ta tb) tc)) A q ∧
          CallExit prog gp fp vp A r raddr 8 (optPtrBytes q).toArray cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotR.translation_rotate_right ns) 17 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro k r raddr x0 x1 acc cf callers nb ub n out hk hslot hr h0 h1
  obtain ⟨_, _, pl, pc, il, ic, hp1, rfl, hH, hh, hvh, hl, hTc⟩ := treeAt_node hT
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp1)
  obtain ⟨kx, ax, pa, pb, ia, ib, rfl, rfl, hX, hx, hvx, hTa, hTb⟩ := treeAt_node hl
  have hhx : kh ≠ kx := by rintro rfl; simp at hN
  have hha : kh ∉ ia := fun h => by simp [h] at hN
  have hhb : kh ∉ ib := fun h => by simp [h] at hN
  have hhc : kh ∉ ic := fun h => by simp [h] at hN
  have hxa : kx ∉ ia := fun h => by simp [h] at hN
  have hxb : kx ∉ ib := fun h => by simp [h] at hN
  have hxc : kx ∉ ic := fun h => by simp [h] at hN
  refine Reaches.mono (rotate_right_summary o prog gp fp vp ns hb hp vh vx pa pb pc pre k r raddr x0 x1 acc cf callers nb ub n out kh kx ah ax
    hk hslot hr h0 h1 hH hh hX hx hhx (boxTarget_of_treeAt hTb) (fun p hp => ?_)) (fun m h => ?_) (fun _ _ h => h)
  · have := root_mem hTb p hp
    exact ⟨fun e => hhb (e ▸ this), fun e => hxb (e ▸ this)⟩
  · refine ⟨_, some (kx, ax), ⟨by simp only [List.length_set], fun i hi => ?_, kx :: (ia ++ (kh :: (ib ++ ic))), ?_, ?_⟩, h⟩
    · simp only [List.mem_cons, List.mem_append, not_or, List.cons_append] at hi
      rw [List.getElem?_set_ne (Ne.symm hi.2.1), List.getElem?_set_ne (Ne.symm hi.1)]
    · have hlh := (List.getElem?_eq_some_iff.mp hH).1
      have hlx := (List.getElem?_eq_some_iff.mp hX).1
      refine treeAt_relink (by rw [List.length_set]; exact hlx) hx hvx ?_ (treeAt_relink hlh hh hvh hTb hTc hhb ?_) hxa ?_
      · exact TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact hha hi)) hTa
      · exact hhc
      · simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨fun e => hhx e.symm, hxb, hxc⟩
    · have h1 := (List.perm_middle (a := kh) (l₁ := ia) (l₂ := ib ++ ic)).cons kx
      simpa [List.append_assoc] using h1.trans (List.Perm.swap kh kx _)

/-- The rotation of a tree in memory. -/
theorem rotate_left_tree (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RotL.Names) (hb : RotL.Body prog ns) (hp : RotL.Ptrs fp ns)
    {vh vx : Int} {ta tb tc : BinTree} {pre : List Allocation} {kh : Nat} {ah : Int} {ids : List Nat}
    (hT : TreeAt pre (some (kh, ah)) (.node vh ta (.node vx tb tc)) ids) (hN : ids.Nodup) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      Reaches o (fun m => ∃ A q, Moved pre ids (rotL (.node vh ta (.node vx tb tc))) A q ∧
          CallExit prog gp fp vp A r raddr 8 (optPtrBytes q).toArray cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotL.translation_rotate_left ns) 17 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro k r raddr x0 x1 acc cf callers nb ub n out hk hslot hr h0 h1
  obtain ⟨_, _, pa, pr, ia, ir, hp1, rfl, hH, hh, hvh, hTa, hrr⟩ := treeAt_node hT
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp1)
  obtain ⟨kx, ax, pb, pc, ib, ic, rfl, rfl, hX, hx, hvx, hTb, hTc⟩ := treeAt_node hrr
  have hN' := hN
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at hN'
  obtain ⟨⟨hha, hhx, hhb, hhc⟩, -, ⟨⟨hxb, hxc⟩, -⟩, hd⟩ := hN'
  have hxa : kx ∉ ia := fun h => hd _ h _ (Or.inl rfl) rfl
  refine Reaches.mono (rotate_left_summary o prog gp fp vp ns hb hp vh vx pa pb pc pre k r raddr x0 x1 acc cf callers nb ub n out kh kx ah ax
    hk hslot hr h0 h1 hH hh hX hx hhx (boxTarget_of_treeAt hTb) (fun p hp => ?_)) (fun m h => ?_) (fun _ _ h => h)
  · have := root_mem hTb p hp
    exact ⟨fun e => hhb (e ▸ this), fun e => hxb (e ▸ this)⟩
  · refine ⟨_, some (kx, ax), ⟨by simp only [List.length_set], fun i hi => ?_, kx :: ((kh :: (ia ++ ib)) ++ ic), ?_, ?_⟩, h⟩
    · simp only [List.mem_cons, List.mem_append, not_or] at hi
      rw [List.getElem?_set_ne (Ne.symm hi.2.2.1), List.getElem?_set_ne (Ne.symm hi.1)]
    · have hlh := (List.getElem?_eq_some_iff.mp hH).1
      have hlx := (List.getElem?_eq_some_iff.mp hX).1
      refine treeAt_relink (by rw [List.length_set]; exact hlx) hx hvx (treeAt_relink hlh hh hvh hTa hTb hha hhb) ?_ ?_ hxc
      · exact TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact hhc hi)) hTc
      · simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨fun e => hhx e.symm, hxa, hxb⟩
    · have h1 := (List.perm_middle (a := kx) (l₁ := ia) (l₂ := ib ++ ic)).symm.cons kh
      simpa [List.append_assoc] using (List.Perm.swap kh kx _).trans h1

end MiniRust.VGTest.AV0063
