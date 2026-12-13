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

What this needed besides the summaries:
* `CallExitZ`: drop glue returns `()` into a dangling zero-sized place (`⟨1, none⟩`), not into a
  return slot, so its exit writes no slot (`CallExit` does).
* `killAll` and its lemmas: the allocations with the list's nodes dead, read through appended
  locals.
* `minirust_steps_to_top`: symbolic execution up to the recursive call, which `minirust_steps_to`
  cannot find (it stops at any frame of the function, and the caller's own frame is one).
* `minirust_call'`: `minirust_call` whose side conditions read an allocation through appended
  locals, `set`s of other slots and `killAll` of other ids.
These are general and move to `Proof/CallHeap.lean` in the cleanup (plan A7).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `allocs` with the allocations `ids` dead, the last one first (the order in which a list's
drop frees its nodes). -/
def killAll (allocs : List Allocation) : List Nat → List Allocation
  | [] => allocs
  | k :: ks => (killAll allocs ks).modify k (fun a => { a with live := false })

@[simp] theorem killAll_nil (allocs : List Allocation) : killAll allocs [] = allocs := rfl

@[simp] theorem length_killAll (allocs : List Allocation) (ids : List Nat) :
    (killAll allocs ids).length = allocs.length := by
  induction ids with
  | nil => rfl
  | cons k ks ih => simp [killAll, ih]

theorem killAll_getElem?_of_not_mem {allocs : List Allocation} {ids : List Nat} {k : Nat}
    (h : k ∉ ids) : (killAll allocs ids)[k]? = allocs[k]? := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h
    simp [killAll, Ne.symm h.1, ih h.2]

theorem killAll_append {l₁ : List Allocation} (l₂ : List Allocation) {ids : List Nat}
    (h : ∀ k ∈ ids, k < l₁.length) : killAll (l₁ ++ l₂) ids = killAll l₁ ids ++ l₂ := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [killAll, ih h.2]
    apply List.ext_getElem?; intro i
    rw [List.getElem?_modify]
    by_cases hi : j = i
    · subst hi
      rw [List.getElem?_append_left (by simp [h.1]), List.getElem?_append_left (by simp [h.1]),
        List.getElem?_modify]
    · simp only [hi, ite_false]
      by_cases hl : i < (killAll l₁ js).length
      · rw [List.getElem?_append_left hl, List.getElem?_append_left (by simpa using hl),
          List.getElem?_modify]; simp [hi]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp at hl ⊢; omega)]
        simp

theorem List.modify_of_getElem? {α} {l : List α} {k : Nat} {a : α} (f : α → α)
    (h : l[k]? = some a) : l.modify k f = l.set k (f a) := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_modify, List.getElem?_set]
  by_cases hi : k = i
  · subst hi; obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h; simp [hk, hv]
  · simp [hi]

/-- The ids of a list's nodes are allocations. -/
theorem ListAt.lt {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat},
      ListAt allocs p xs ids → ∀ k ∈ ids, k < allocs.length
  | none, [], [], _ => by simp
  | some (k, a), x :: xs, k' :: ks, ⟨hk, nx, hn, _, _, hr⟩ => by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · subst hk; exact (List.getElem?_eq_some_iff.mp hn).1
    · exact ListAt.lt hr j hj
  | none, _ :: _, _, h => h.elim
  | none, [], _ :: _, h => h.elim
  | some _, [], _, h => h.elim
  | some _, _ :: _, [], h => h.elim

theorem killAll_getElem?_some {allocs : List Allocation} {ids : List Nat} {k : Nat}
    {a : Allocation} (hk : k ∉ ids) (h : allocs[k]? = some a) : (killAll allocs ids)[k]? = some a := by
  rw [killAll_getElem?_of_not_mem hk]; exact h

/-- `killAll` pointwise: an allocation in `ids` is dead, the others unchanged. -/
theorem killAll_getElem? (allocs : List Allocation) (ids : List Nat) (i : Nat) :
    (killAll allocs ids)[i]? =
      allocs[i]?.map (fun a => if i ∈ ids then { a with live := false } else a) := by
  induction ids with
  | nil => simp
  | cons j js ih =>
    rw [killAll, List.getElem?_modify, ih]
    cases allocs[i]? with
    | none => rfl
    | some a =>
      by_cases hij : j = i
      · subst hij; by_cases hm : j ∈ js <;> simp [hm]
      · simp [hij, Ne.symm hij]

/-- Killing `l₁ ++ l₂` is killing `l₁`, then `l₂` (marking dead commutes). -/
theorem killAll_append_ids (allocs : List Allocation) (l₁ l₂ : List Nat) :
    killAll allocs (l₁ ++ l₂) = killAll (killAll allocs l₁) l₂ := by
  apply List.ext_getElem?; intro i
  simp only [killAll_getElem?, Option.map_map, List.mem_append]
  cases allocs[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    by_cases h1 : i ∈ l₁ <;> by_cases h2 : i ∈ l₂ <;> simp [h1, h2]
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist
attribute [local minirust_simps] length_killAll listNode_length

-- `drop_in_place::<Option<Box<Node>>>` and the shims it recurses through (fns 14, 13, 30).
minirust_library DropOptNode from "rust/lib.json" fn 14 uses BoxDropNode

open Lean Elab Tactic Meta in
/-- The function of the machine's top frame (the first `StackFrame.mk` in the target). -/
def topFrameIs (stops : Array Name) (tgt : Expr) : Bool :=
  match tgt.find? (fun e => e.isAppOfArity ``StackFrame.mk 8) with
  | some e => stops.any fun c => (e.getArg! 2).getAppFn.isConstOf c
  | none => false

open Lean Elab Tactic Meta in
/-- `minirust_step` on every goal until the top frame is one of `stops` (`topFrameIs`). -/
partial def stepsToTop (stops : Array Name) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  if topFrameIs stops (← instantiateMVars (← g.getType)) then return [g]
  let s ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| minirust_step))
  catch _ =>
    s.restore
    return [g]
  let gs ← getGoals
  let mut out := []
  for g' in gs do
    out := out ++ (← stepsToTop stops g')
  return out

open Lean Elab Tactic Meta in
/-- `minirust_steps_to_top [f, …]`: execute every goal until the top frame is one of `f, …`
(a recursive call: the caller's own frame of `f` is further down). -/
elab "minirust_steps_to_top " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← stepsToTop stops g)
  setGoals out

/-- The machine after a callee that returns `()` into a dangling zero-sized place (`⟨1, none⟩`,
as `minimize` emits for drop glue) returned to its caller `cf` (now in block `nb`): the
allocations are `pre` followed by the call's dead `junk`; no return slot is written. -/
def CallExitZ (prog : Program) (global_ptrs : Map GlobalName (ThinPointer BasicProvenance))
    (fn_ptrs : Map FnName (ThinPointer BasicProvenance))
    (vtable_ptrs : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (junk : List Allocation) (accesses : List Access) (choices : Nat),
    (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog global_ptrs fn_ptrs vtable_ptrs (pre ++ junk) accesses
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout choices

/-- `minirust_call`'s discharger for a lookup through `killAll` of other ids
(`minirust_call_side_ext`), with `set`s of other slots and appended locals around it. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic|
      (repeat (first
          | apply getElem?_append_of_some
          | (apply getElem?_set_of_ne_some (by omega))
          | (apply killAll_getElem?_some (by assumption)))
       first | assumption | (simp only [listNode, List.append_nil] at *; assumption)))

/-- `minirust_call` for a summary that ends in `CallExit` or in `CallExitZ` (drop glue). -/
syntax "minirust_call' " term " entering " num : tactic
macro_rules
  | `(tactic| minirust_call' $h entering $k) => `(tactic| (
      minirust_split_allocs $k
      first | apply Leads.call | apply Reaches.call
      case summary =>
        apply $h <;> minirust_call_side
      intro _ hexit
      first | unfold CallExit at hexit | unfold CallExitZ at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))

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
