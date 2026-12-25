import MiniRustLean.Proof.Heap
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.Omega

/-!
# Drop glue, `()` returns and summaries composed of many calls

What the summaries of drop glue and of functions returning `()` need, in every library module
(`Library/Bundles/Basic.lean` imports this file):

* `killAll` and its lemmas: the allocations with the nodes of a structure dead, read through
  appended locals.
* `CallExitZ`: drop glue returns `()` into a dangling zero-sized place (`⟨1, none⟩`), not into a
  return slot, so its exit writes no slot (`CallExit` does).
* `minirust_steps_to_top`: symbolic execution up to a recursive call, which `minirust_steps_to`
  cannot find (it stops at any frame of the function, and the caller's own frame is one).
* `minirust_call'`: `minirust_call` for a summary ending in `CallExit` or `CallExitZ`.
* `minirust_call_side_ext` rules: a side condition that reads an allocation through `killAll` of
  other ids, `set`s of other slots, appended locals and a callee's junk.
* `callFrame1`, `dropFrame1`: the frame of a function of one argument right after its `Call`.
* `minirust_exit`, `minirust_junk_dead`: the end of a summary whose machine is large (many calls
  composed), without running the executor on the exit goal (`minirust_return` does, which costs
  one `simp` with every hypothesis over the whole machine).
-/

namespace MiniRust

/-- `allocs` with the allocations `ids` dead, the last one first (the order in which a list's
drop frees its nodes). -/
def killAll (allocs : List Allocation) : List Nat → List Allocation
  | [] => allocs
  | k :: ks => (killAll allocs ks).modify k (fun a => { a with live := false })

@[simp] theorem killAll_nil (allocs : List Allocation) : killAll allocs [] = allocs := rfl

@[simp, minirust_simps, minirust_length] theorem length_killAll (allocs : List Allocation) (ids : List Nat) :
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

/-- `minirust_call`'s discharger for a linear fact that mentions `Address`, `Size`, `Offset` or
`Align` (`omega` alone does not see through them). Declared first, so tried after the others. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| minirust_omega)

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
      first | apply Leads.call | (apply Reaches.call; case hd => minirust_depth_le)
      case summary =>
        apply $h <;> minirust_call_side
      intro _ hexit
      first | unfold CallExit at hexit | unfold CallExitZ at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))

/-- `minirust_call`'s discharger for an allocation read past the caller's allocations and a
callee's junk: `(l ++ a₀ :: … :: junk ++ …)[l.length + i]?` by the list's literal prefix. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp only [getElem?_append_length_add, List.getElem?_cons_succ, List.getElem?_cons_zero]
      assumption))

/-- `minirust_call`'s discharger for an allocation read past a prefix of known length: `l.set k a`
(its length is `l.length`), e.g. a local of the caller after a callee changed one of the caller's
allocations, or any list whose length lemma is in `minirust_length`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      rw [List.getElem?_append_right (by simp only [minirust_length]; omega)]
      simp only [minirust_length, Nat.add_sub_cancel_left, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      first | rfl | (simp [ptrBytes]; done)))

/-- `minirust_call`'s discharger for the length of a byte list built from encodings
(`minirust_length`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [minirust_length]; done))

/-- `minirust_call`'s discharger for a linear fact about the lengths of byte lists
(`minirust_length`), e.g. an address bound past a node's bytes. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (simp only [minirust_length, add_zero]; omega))

/-- `minirust_call`'s discharger for a `BoxAddr` side condition: its three facts, by `omega`
after the lengths of the byte lists (`minirust_length`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      unfold BoxAddr
      simp only [minirust_length, add_zero]
      omega))

/-- The frame of a function `f` of one argument right after the `Call` (`minirust_call`'s entry
machine): locals `0` (the return place, at `x0`) and `1` (the argument, at `x1`), allocated as
the caller's allocations `k` and `k + 1`; start block `b`; the result goes to the caller's
allocation `r` at `raddr`. -/
def callFrame1 (f : Function) (b : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The frame of a function of two arguments right after its `Call` (`callFrame1`): local `2` is the second
argument, at `x2`, the caller's allocation `k + 2`. -/
def callFrame2 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- `callFrame1` for drop glue: the `()` result goes to the dangling zero-sized place
`⟨1, none⟩` (`CallExitZ`). -/
def dropFrame1 (f : Function) (b : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The junk condition of an exit, `∀ a, a ∈ junk₁ ∨ … ∨ a = X → a.live = false ∧ a.kind = .Stack`
(any number of callees' junk lists and literal allocations), from the `hjunk` facts the calls
left (`minirust_call`) and the literals' fields. -/
macro "minirust_junk_dead" : tactic => `(tactic| (
    simp
    try simp only [or_imp, forall_and, forall_eq]
    try simp only [and_true, true_and]
    repeat' constructor
    all_goals intro x hx
    all_goals solve_by_elim [And.left, And.right]))

/-- A condition on the elements of the empty list. (`List.forall_mem_nil` is a proof of the left
side, which `simp` uses as a conditional rewrite of `p x`; it never closes `∀ x ∈ [], p x`.) -/
theorem forall_mem_nil_iff {α : Type _} {p : α → Prop} : (∀ x ∈ ([] : List α), p x) ↔ True :=
  iff_true_intro fun _ h => nomatch h

/-- The junk condition of an exit, `∀ a ∈ junk₁ ++ … ++ [X, …], a.live = false ∧ a.kind = .Stack`,
taken apart over the appends and the literal allocations (no `simp` over their bytes, which can
be large): each callee's `hjunk` fact by assumption, each literal's fields by `rfl`. -/
macro "minirust_junk_parts" : tactic => `(tactic| (
    set_option linter.unusedSimpArgs false in
    simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_nil_iff, true_and,
      and_true, and_self]
    repeat' constructor
    all_goals assumption))

/-- Close a summary's proof at the callee's return, when the exit is `CallExit` or `CallExitZ`,
without running the executor on the exit goal: the appends grouped as the executor groups them
(`List.append_assoc`), the store of a zero-sized `()` into its slot `r` removed
(`List.set_set_of_getElem?`, from the hypotheses `r ≠ k` and `pre[r]? = …`), the machine by
`rfl` (or field by field, `congr 1 <;> rfl`), and the junk by `minirust_junk_parts`, else
`minirust_junk_dead`. -/
macro "minirust_exit" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    first | unfold CallExit | unfold CallExitZ
    try simp only [List.append_assoc]
    try (rw [List.set_set_of_getElem?]
         case hij => first | assumption | exact Ne.symm (by assumption)
         case h => assumption)
    refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
    case heq => first | rfl | (congr 1 <;> rfl)
    case hj => first | minirust_junk_parts | minirust_junk_dead))

/-- An allocation known by lookup (`l[k]? = some a`) is in range. -/
theorem List.lt_length_of_getElem?_some {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- An allocation known by lookup, in the form the executor reads (`l[k]` with any bound proof). -/
theorem List.getElem_of_getElem?_some {α} {l : List α} {k : Nat} {a : α} (h : l[k]? = some a) :
    ∀ hh : k < l.length, l[k] = a :=
  fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans h)

open Lean Elab Tactic Meta in
/-- `minirust_alloc_facts`: for every hypothesis `h : l[k]? = some a` about a list, add `k <
l.length` and `∀ hh, l[k] = a` with the bytes unfolded (`u64Bytes`, `i64Bytes`, `ptrBytes`: the
executor reads a stored value byte by byte, and a summary's side conditions want the folded
`h`, which stays); for every `h : BoxAddr a n`, its three facts (alignment, non-null, in
range), which `omega` needs and cannot see through the definition. -/
elab "minirust_alloc_facts" : tactic => withMainContext do
  let mut lookups : Array Expr := #[]
  let mut boxes : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``BoxAddr 2 then
      boxes := boxes.push d.toExpr
      continue
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOfArity ``GetElem?.getElem? 7 && rhs.isAppOfArity ``Option.some 2 &&
        (lhs.getArg! 0).isAppOfArity ``List 1 then
      lookups := lookups.push d.toExpr
  for h in lookups do
    let hs ← Term.exprToSyntax h
    evalTactic (← `(tactic| have := List.lt_length_of_getElem?_some $hs))
    evalTactic (← `(tactic| have := List.getElem_of_getElem?_some $hs))
    evalTactic (← `(tactic| try simp only [u64Bytes, i64Bytes, i64LE, ptrBytes, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at this))
  for h in boxes do
    let hs ← Term.exprToSyntax h
    evalTactic (← `(tactic| have := ($hs).1))
    evalTactic (← `(tactic| have := ($hs).2.1))
    evalTactic (← `(tactic| have := ($hs).2.2))

open Lean Meta in
/-- The conjuncts of a proof of `A ∧ B ∧ …` (at most `fuel` levels deep), as proofs. -/
def splitAnd : Nat → Expr → MetaM (Array Expr)
  | 0, e => return #[e]
  | fuel + 1, e => do
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``And 2 then
      return (← splitAnd fuel (← mkAppM ``And.left #[e])) ++ (← splitAnd fuel (← mkAppM ``And.right #[e]))
    return #[e]

open Lean Meta Elab Tactic in
/-- `inst_mem h` with `h : a ∈ S`: every hypothesis `∀ x ∈ S, P x` instantiated at `a` (`P a`, its
conjunctions split), so that `omega` sees the facts about `a`. -/
elab "inst_mem " h:ident : tactic => withMainContext do
  let hm ← getLocalDeclFromUserName h.getId
  let hmTy ← instantiateMVars hm.type
  let mut facts : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == hm.fvarId then continue
    let t ← instantiateMVars d.type
    let .forallE _ A (.forallE _ B _ _) _ := t | continue
    let s ← saveState
    let x ← mkFreshExprMVar A
    if ← isDefEq (B.instantiate1 x) hmTy then
      facts := facts.push (mkApp2 d.toExpr (← instantiateMVars x) hm.toExpr)
    else s.restore
  let mut all := #[]
  for f in facts do all := all ++ (← splitAnd 64 f)
  let mut g ← getMainGoal
  for f in all do
    let (_, g') ← (← g.assert `hinst (← inferType f) f).intro1P
    g := g'
  replaceMainGoal [g]

/-- `minirust_call`'s discharger for a side condition `a ∉ S` or `∀ x ∈ S, …` from the caller's
facts `∀ x ∈ S, …` (e.g. bounds `x < n`): `inst_mem`, then `omega`. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (intro hmem; inst_mem hmem; omega))

/-- The same for a conjunction of linear facts about each element (`∀ x ∈ S, P x ∧ Q x`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      intro e' he'; inst_mem he'; (repeat' constructor) <;> omega))

end MiniRust
