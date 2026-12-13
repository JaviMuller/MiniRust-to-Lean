import MiniRustLean.Library.DropList
import MiniRustLean.Library.Tree
import MiniRustLean.Library.GlobalDealloc

/-!
# The drop of a `Box<Tree>` tree, in every program

`drop_in_place::<Option<Box<Tree>>>` (bundle `DropOptTree`, fn 17, with the shims for
`Box<Tree>` and `Tree`, fns 37 and 34) drops the left subtree, then the right one, then frees the
node with `<Box<Tree> as Drop>::drop` (bundle `BoxDropTree`, fn 59, through
`Global::deallocate`). `dropOptTree_summary` is proved by induction on the tree (`TreeAt`,
`Proof/Heap.lean`): every node of the tree is dead afterwards (`killAll` of its footprint) and
nothing else changes, as `dropOptNode_summary` (`Library/DropList.lean`) for a list.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

-- `<Box<Tree> as Drop>::drop(&mut self)`: the layout, then `Global::deallocate` (fns 59, 57).
minirust_library BoxDropTree from "rust/lib.json" fn 59 uses GlobalDeallocate

/-- `<Box<Tree> as Drop>::drop`'s frame right after the `Call` (block 10 is its start block). -/
def boxDropTreeFrame (ns : BoxDropTree.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := BoxDropTree.Box_drop ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨10⟩
    next_stmt := 0
    extra := () }

/-- **`<Box<Tree> as Drop>::drop(&mut self)`** with `self` pointing to a box (offset `dl.length` of
allocation `kx`) whose target is the live heap allocation `kn` of 24 bytes: returns `()` with `kn`
dead and everything else unchanged. -/
theorem boxDropTree_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxDropTree.Names) (hb : BoxDropTree.Body prog ns) (hp : BoxDropTree.Ptrs fp ns)
    (kn : Nat) (an : Int) (dn : List (AbstractByte BasicProvenance)) (hdn : dn.length = 24) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r → kx ≠ kn →
      pre[kn]? = some ⟨dn.toArray, an, 8, .Heap, true, ()⟩ → BoxAddr an 24 →
      Reaches o (CallExit prog gp fp vp (pre.set kn ⟨dn.toArray, an, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxDropTreeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr' hr'' h0' h0''
    h1 h1' h1'' hX hdl hax hrk hxn hN han
  subst hk
  have hD := hb.GlobalDeallocate; have pD := hp.GlobalDeallocate
  have := hD.Global_deallocate; have := pD.Global_deallocate
  revert hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hD pD
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length,
      pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  have hnr : kn ≠ r := by rintro rfl; rw [hR] at hN; simp at hN
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨hn0, hn1, hn2⟩ := han
  simp only [soloMachine, boxDropTreeFrame, ptrBytes] at hX hX' ⊢
  minirust_steps_to [GlobalDeallocate.Global_deallocate]
  minirust_call_h (globalDeallocate_summary o prog gp fp vp ns.GlobalDeallocate hD pD kn an dn 24
    hdn (by omega) (by omega)) entering 4
  unfold CallExit at hexit
  obtain ⟨junk, accs, chs, hjunk, rfl⟩ := hexit
  simp only [soloMachine] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_set_of_getElem? _ _ _ _ _ hnr.symm hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simpa using hjunk


/-- A tree is untouched by killing allocations outside its footprint. -/
theorem TreeAt.killAll {allocs : List Allocation} {ks : List Nat} :
    ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
      TreeAt allocs p t ids → (∀ k ∈ ids, k ∉ ks) → TreeAt (killAll allocs ks) p t ids
  | none, .empty, _, h, _ => h
  | some (k, a), .node v l r, _, ⟨pl, pr, il, ir, hids, hn, ha, hv, hl, hr⟩, hd => by
    subst hids
    refine ⟨pl, pr, il, ir, rfl, killAll_getElem?_some (hd k (by simp)) hn, ha, hv,
      TreeAt.killAll hl (fun j hj => hd j (by simp [hj])),
      TreeAt.killAll hr (fun j hj => hd j (by simp [hj]))⟩
  | none, .node _ _ _, _, h, _ => h.elim
  | some _, .empty, _, h, _ => h.elim

attribute [local minirust_simps] length_killAll treeBytes_length i64Bytes_length

/-! ## The drop -/

-- `drop_in_place::<Option<Box<Tree>>>` and the shims it recurses through (fns 17, 37, 34).
minirust_library DropOptTree from "rust/lib.json" fn 17 uses BoxDropTree

/-- `drop_in_place::<Option<Box<Tree>>>`'s frame right after the `Call` (block 3 is its start
block); it returns into the dangling zero-sized place `⟨1, none⟩`. -/
def dropOptTreeFrame (ns : DropOptTree.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := DropOptTree.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<Option<Box<Tree>>>(p)`** with `p` pointing to an option (offset
`dl.length` of allocation `kx`) at the root of the tree `t` with nodes `ids` (`TreeAt pre nx t
ids`, the nodes distinct and not `kx`): returns with every node dead and nothing else
changed. -/
theorem dropOptTree_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptTree.Names) (hb : DropOptTree.Body prog ns) (hp : DropOptTree.Ptrs fp ns) :
    ∀ (t : BinTree) (ids : List Nat) (nx : Option (Nat × Int))
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      TreeAt pre nx t ids → ids.Nodup → kx ∉ ids →
      Reaches o (CallExitZ prog gp fp vp (killAll pre ids) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropOptTreeFrame ns k x0 x1 nb ub :: cf :: callers) out c) := by
  have hB := hb.BoxDropTree; have pB := hp.BoxDropTree
  have := hB.Box_drop; have := pB.Box_drop
  revert hB pB
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hB pB t
  induction t with
  | empty =>
    intro ids nx kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk
      h0' h0'' h1 h1' h1'' hX hdl hax hT hnd hkx
    subst hk
    rcases nx with _ | ⟨kn, an⟩
    swap
    · exact hT.elim
    obtain rfl : ids = [] := hT
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hX' : ∀ hh : kx < pre.length,
        pre[kx] = ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
    obtain ⟨hx0, hx1, hx2⟩ := hax
    simp only [soloMachine, dropOptTreeFrame, ptrBytes, optPtrBytes, List.replicate_succ,
      List.replicate_zero, killAll_nil] at hX hX' ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      simp)
  | node v l r ihl ihr =>
    intro ids nx kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk
      h0' h0'' h1 h1' h1'' hX hdl hax hT hnd hkx
    subst hk
    rcases nx with _ | ⟨kn, an⟩
    · exact hT.elim
    obtain ⟨pl, pr, il, ir, rfl, hN, han, hv, hL, hR⟩ := hT
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd
    obtain ⟨⟨hkn_il, hkn_ir⟩, hndl, hndr, hdisj⟩ := hnd
    simp only [List.mem_cons, List.mem_append, not_or] at hkx
    obtain ⟨hxn, hkx_il, hkx_ir⟩ := hkx
    have hltl := TreeAt.lt hL
    have hltr := TreeAt.lt hR
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    -- the node as the right child's caller sees it (`dl` the value and the left pointer)
    have hNr : pre[kn]? = some ⟨(i64Bytes v ++ optPtrBytes pl ++ optPtrBytes pr ++ []).toArray,
        an, 8, .Heap, true, ()⟩ := by
      rw [hN, treeBytes, List.append_nil]
    -- after the left subtree's drop, and after both
    have hR1 : TreeAt (killAll pre il) pr r ir :=
      TreeAt.killAll hR (fun j hj hjl => hdisj j hjl j hj rfl)
    have hX1 := killAll_getElem?_some hkx_il hX
    have hN1 := killAll_getElem?_some hkn_il hN
    have hX2 := killAll_getElem?_some hkx_ir hX1
    have hN2 := killAll_getElem?_some hkn_ir hN1
    obtain ⟨hx0, hx1, hx2⟩ := hax
    obtain ⟨hn0, hn1, hn2⟩ := han
    have hX' : ∀ hh : kx < pre.length,
        pre[kx] = ⟨(dl ++ optPtrBytes (some (kn, an)) ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
    have hN' : ∀ hh : kn < pre.length,
        pre[kn] = ⟨(treeBytes v pl pr).toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
    have hN1' : ∀ hh : kn < (killAll pre il).length,
        (killAll pre il)[kn] = ⟨(treeBytes v pl pr).toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN1)
    have hN2' : ∀ hh : kn < (killAll (killAll pre il) ir).length,
        (killAll (killAll pre il) ir)[kn] = ⟨(treeBytes v pl pr).toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN2)
    simp only [optPtrBytes_some] at hX hX' hX1 hX2
    simp only [soloMachine, dropOptTreeFrame, ptrBytes] at hX hX' hX1 hX2 ⊢
    have hX1' : ∀ hh : kx < (killAll pre il).length, (killAll pre il)[kx] = _ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX1)
    have hX2' : ∀ hh : kx < (killAll (killAll pre il) ir).length,
        (killAll (killAll pre il) ir)[kx] = _ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX2)
    -- into `drop_in_place::<Box<Tree>>` and `drop_in_place::<Tree>`, up to the left child's drop
    minirust_steps_to [DropOptTree.ptr_drop_in_place_37]
    minirust_steps_to_top [DropOptTree.ptr_drop_in_place]
    rw [show an + 8 = an + ↑(i64Bytes v).length by
      simp only [i64Bytes_length]; omega]
    have hbl : BoxAddr an ((i64Bytes v).length + 8 + (optPtrBytes pr).length) := by
      simp only [i64Bytes_length, optPtrBytes_length]; exact ⟨hn0, hn1, by omega⟩
    minirust_call' (ihl il pl kn an .Heap (i64Bytes v) (optPtrBytes pr)) entering 2
    simp only [soloMachine] at ⊢
    rw [killAll_append _ hltl]
    -- the right child's drop
    minirust_steps_to_top [DropOptTree.ptr_drop_in_place]
    rw [show an + 16 = an + ↑(i64Bytes v ++ optPtrBytes pl).length by
      simp only [List.length_append, i64Bytes_length, optPtrBytes_length]; omega]
    have hbr : BoxAddr an ((i64Bytes v ++ optPtrBytes pl).length + 8 +
        ([] : List (AbstractByte BasicProvenance)).length) := by
      simp only [List.length_append, i64Bytes_length, optPtrBytes_length, List.length_nil]
      exact ⟨hn0, hn1, by omega⟩
    have hdlr : (i64Bytes v ++ optPtrBytes pl).length % 8 = 0 := by
      simp only [List.length_append, i64Bytes_length, optPtrBytes_length]
    minirust_call' (ihr ir pr kn an .Heap (i64Bytes v ++ optPtrBytes pl) []) entering 2
    simp only [soloMachine] at ⊢
    rw [killAll_append _ (fun j hj => by simp only [length_killAll]; exact hltr j hj)]
    -- the node: `Box::drop`
    minirust_steps_to [BoxDropTree.Box_drop]
    minirust_call' (boxDropTree_summary o prog gp fp vp ns.BoxDropTree hB pB kn an
      (treeBytes v pl pr) (treeBytes_length _ _ _)) entering 2
    simp only [soloMachine] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      simp only [killAll]
      rw [killAll_append_ids, List.modify_of_getElem? _ hN2]
      refine ⟨_, _, _, ?_, rfl⟩
      -- the junk: this frame's dead locals and the junk of the three calls
      simp
      rintro a (ha | ha | ha) <;> solve_by_elim)

end MiniRust.Library
