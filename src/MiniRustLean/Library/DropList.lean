import MiniRustLean.Library.BoxDrop

/-!
# Dropping a list, `drop_in_place::<Option<Box<Node>>>`, in every program

The drop glue of `Option<Box<Node>>` (fn 14 of `rust/lib.json`) recurses through
`drop_in_place::<Box<Node>>` (fn 13: the node's fields first, then `Box::drop`) and
`drop_in_place::<Node>` (fn 30: the `next` field). `dropOptNode_summary` states it for the list
`ListAt pre nx xs ids` behind an option at any offset of any allocation, by induction on `xs`:
the tail by the induction hypothesis, the head node by `boxDropNode_summary`
(`Library/BoxDrop.lean`); afterwards every node is dead (`killAll pre ids`) and nothing else
changes.

The general parts (`killAll`, `CallExitZ`, `minirust_steps_to_top`, `minirust_call'`) are in
`Proof/Drop.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

-- `drop_in_place::<Option<Box<Node>>>` and the shims it recurses through (fns 14, 13, 30).
minirust_library DropOptNode from "rust/lib.json" fn 14 uses BoxDropNode

/-- `drop_in_place::<Option<Box<Node>>>`'s frame right after the `Call` (block 3 is its start
block); it returns into the dangling zero-sized place `⟨1, none⟩`. -/
def dropOptNodeFrame (ns : DropOptNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := DropOptNode.ptr_drop_in_place ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`drop_in_place::<Option<Box<Node>>>(p)`** with `p` pointing to an option (offset
`dl.length` of allocation `kx`) at the head of the list `xs` with nodes `ids`
(`ListAt pre nx xs ids`, the nodes distinct and not `kx`): returns with every node dead and
nothing else changed. -/
theorem dropOptNode_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropOptNode.Names) (hb : DropOptNode.Body prog ns) (hp : DropOptNode.Ptrs fp ns) :
    ∀ (xs : List Int) (ids : List Nat) (nx : Option (Nat × Int))
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      ListAt pre nx xs ids → ids.Nodup → kx ∉ ids →
      Reaches o (CallExitZ prog gp fp vp (killAll pre ids) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropOptNodeFrame ns k x0 x1 nb ub :: cf :: callers) out c) := by
  have hB := hb.BoxDropNode; have pB := hp.BoxDropNode
  have := hB.Box_drop; have := pB.Box_drop
  revert hB pB
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hB pB xs
  induction xs with
  | nil =>
    intro ids nx kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk
      h0' h0'' h1 h1' h1'' hX hdl hax hL hnd hkx
    subst hk
    rcases nx with _ | ⟨kn, an⟩
    swap
    · obtain ⟨_, _, _, h, _⟩ := ListAt.some_iff.mp hL
      exact absurd h (List.cons_ne_nil _ _).symm
    obtain ⟨-, rfl⟩ := ListAt.nil_iff.mp hL
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hX' : ∀ hh : kx < pre.length,
        pre[kx] = ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
    obtain ⟨hx0, hx1, hx2⟩ := hax
    simp only [soloMachine, dropOptNodeFrame, ptrBytes, optPtrBytes, List.replicate_succ,
      List.replicate_zero, killAll_nil] at hX hX' ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      simp)
  | cons x xs ih =>
    intro ids nx kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk
      h0' h0'' h1 h1' h1'' hX hdl hax hL hnd hkx
    subst hk
    rcases nx with _ | ⟨kn, an⟩
    · exact absurd (ListAt.nil_iff.mp hL).1 (List.cons_ne_nil _ _)
    obtain ⟨x', xs', ks, hxs, rfl, nx', hN, han, hI, hT⟩ := ListAt.some_iff.mp hL
    obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
    simp only [List.nodup_cons] at hnd
    obtain ⟨hkn_ks, hnd⟩ := hnd
    simp only [List.mem_cons, not_or] at hkx
    obtain ⟨hxn, hkx⟩ := hkx
    have hlt := ListAt.lt hT
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    have hN0 : pre[kn]? = some ⟨(i64Bytes x ++ optPtrBytes nx' ++ []).toArray, an, 8, .Heap, true, ()⟩ := by
      rw [hN, listNode, List.append_nil]
    obtain ⟨hx0, hx1, hx2⟩ := hax
    obtain ⟨hn0, hn1, hn2⟩ := han
    have hX2 : (killAll pre ks)[kx]? = some ⟨(dl ++ optPtrBytes (some (kn, an)) ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      killAll_getElem?_some hkx hX
    have hN2 : (killAll pre ks)[kn]? = some ⟨(listNode x nx').toArray, an, 8, .Heap, true, ()⟩ :=
      killAll_getElem?_some hkn_ks hN
    have hX' : ∀ hh : kx < pre.length,
        pre[kx] = ⟨(dl ++ optPtrBytes (some (kn, an)) ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
    have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨(listNode x nx').toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
    have hX2' : ∀ hh : kx < (killAll pre ks).length,
        (killAll pre ks)[kx] = ⟨(dl ++ optPtrBytes (some (kn, an)) ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX2)
    have hN2' : ∀ hh : kn < (killAll pre ks).length,
        (killAll pre ks)[kn] = ⟨(listNode x nx').toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN2)
    simp only [optPtrBytes_some] at hX hX' hX2 hX2'
    simp only [soloMachine, dropOptNodeFrame, ptrBytes] at hX hX' hX2 hX2' ⊢
    -- into `drop_in_place::<Box<Node>>` and `drop_in_place::<Node>`, up to the recursive call
    minirust_steps_to [DropOptNode.ptr_drop_in_place_30]
    minirust_steps_to_top [DropOptNode.ptr_drop_in_place]
    rw [show an + 8 = an + ↑(i64Bytes x).length by
      simp only [i64Bytes_length]; omega]
    have hbx : BoxAddr an ((i64Bytes x).length + 8 + ([] : List (AbstractByte BasicProvenance)).length) := by
      simp only [i64Bytes_length, List.length_nil]; exact ⟨hn0, hn1, by omega⟩
    minirust_call' (ih ks nx' kn an .Heap (i64Bytes x) []) entering 2
    simp only [soloMachine] at ⊢
    rw [killAll_append _ hlt]
    -- the head node: `Box::drop`
    minirust_steps_to [BoxDropNode.Box_drop]
    minirust_call' (boxDropNode_summary o prog gp fp vp ns.BoxDropNode hB pB kn an (listNode x nx')
      (listNode_length _ _)) entering 2
    simp only [soloMachine] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      simp only [killAll]
      rw [List.modify_of_getElem? _ hN2]
      refine ⟨_, _, _, ?_, rfl⟩
      -- the junk: this frame's dead locals and the junk of the two calls
      simp
      rintro a (ha | ha) <;> solve_by_elim)

end MiniRust.Library
