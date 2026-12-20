import MiniRustLean.Proof.Call

/-!
# Summaries of calls that leave heap allocations live

`CallExit` (`Proof/Call.lean`) is the exit of a callee whose allocations are all dead when it
returns. A callee that allocates on the heap and returns the allocation (`Box::new`, `Vec::push`,
a translation that builds a list) leaves it live. Its summary states, besides the result, the
**leak condition**: every allocation the call made and left live is a heap allocation whose id is
in `ids`, the ids the summary's postcondition names (the nodes reachable from the result or from
the final arguments, as the layout predicates `ListAt`, `TreeAt` list them). The program run that
VerificationGym's adapter checks stops when the entry function returns, so this condition on the
entry function's summary replaces the leak check at the end of `main`.

* `CallJunk n ids junk`: the allocations the call made (ids `n`, `n + 1`, …) are dead stack
  allocations, or heap allocations with id in `ids`.
* `CallExitH`: `CallExit` with live heap allocations `ids` and a postcondition `post` on the
  final allocations (where the new allocations are: `allocs[k]? = some …` for `k ∈ ids`).
* `CallJunk.set_heap`: a store into one of the call's live heap allocations (`Box::new` writing
  the boxed value) keeps the leak condition.
* `CallExit.toH`: a `CallExit` is a `CallExitH` with no new heap allocation.
* `Fresh pre a sz`: the new allocation of `sz` bytes at `a` overlaps no live allocation of `pre`;
  every summary that allocates gives it with the address's alignment and range, so that a copy
  into the new memory is known not to overlap its source, and two allocations to have different
  addresses.
* `minirust_call_h h entering k`: `minirust_call` for a summary whose exit is not `CallExit`
  (e.g. `∃ k a, … CallExitH …`): it applies the summary and leaves the continuation with the
  exit as hypothesis `hexit`, for the caller to destructure (`obtain ⟨…, rfl⟩ := hexit`).
* `minirust_steps_to [f, …]`: symbolic execution up to the next call of one of the functions
  `f, …` (a frame of it has just been pushed), where a summary applies; no step counts.
* `minirust_steps_to_block b s`: symbolic execution up to block `b`, statement `s` of the function
  that runs (a loop's head, where its invariant holds).
* `minirust_return_h`: at the callee's return, turn the goal into the `CallExitH` (or other exit)
  predicate of the machine; the witnesses (new ids, the junk) are then given by `refine`, the
  machine by `rfl`, and the leak condition by `simp [CallJunk.cons_iff]`.
-/

namespace MiniRust

/-- The allocations `junk` a call made (ids `n`, `n + 1`, … in the caller's allocation list)
and left: each is a dead stack allocation (of the callee's frames), or a heap allocation whose id
is in `ids` (left live on purpose: reachable from the result or the arguments). -/
def CallJunk (n : Nat) (ids : List Nat) (junk : List Allocation) : Prop :=
  ∀ (j : Nat) (a : Allocation), junk[j]? = some a →
    (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ n + j ∈ ids)

/-- The machine after a callee that may leave heap allocations live returned to its caller `cf`
(now in block `nb`): allocation `r` of the caller's allocations `pre` (the return place) holds
`bytes`, the allocations the call made (`junk`) satisfy the leak condition `CallJunk` for `ids`,
the final allocations satisfy `post`, and the output is `stdout`. -/
def CallExitH (prog : Program) (global_ptrs : Map GlobalName (ThinPointer BasicProvenance))
    (fn_ptrs : Map FnName (ThinPointer BasicProvenance))
    (vtable_ptrs : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation)
    (r : Nat) (raddr : Int) (align : Nat) (bytes : Array (AbstractByte BasicProvenance))
    (ids : List Nat) (post : List Allocation → Prop)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (junk : List Allocation) (accesses : List Access) (choices : Nat),
    CallJunk pre.length ids junk ∧
    post (pre.set r ⟨bytes, raddr, align, .Stack, true, ()⟩ ++ junk) ∧
    m = soloMachine prog global_ptrs fn_ptrs vtable_ptrs
      (pre.set r ⟨bytes, raddr, align, .Stack, true, ()⟩ ++ junk) accesses
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout choices

/-- **`a`, a new allocation of `sz` bytes, is fresh for `pre`**: it overlaps none of `pre`'s live
allocations (the allocator's `noOverlap`, `BasicMemory::allocate`, spec/mem/basic.md). Every summary
of a function that allocates states it for its caller's allocations `pre`; a caller weakens it to
its own (`Fresh.of_append`, `Fresh.of_lookup`). -/
def Fresh (pre : List Allocation) (a sz : Int) : Prop :=
  ∀ (i : Nat) (x : Allocation), pre[i]? = some x → x.live = true →
    x.addr + (x.data.size : Int) ≤ a ∨ a + sz ≤ x.addr

/-- `Fresh` for allocations that are all, with the same address, size and liveness, among others
it holds for. -/
theorem Fresh.of_lookup {pre L : List Allocation} {a sz : Int} (h : Fresh L a sz)
    (hpre : ∀ (i : Nat) (x : Allocation), pre[i]? = some x → x.live = true →
      ∃ (j : Nat) (y : Allocation), L[j]? = some y ∧ y.live = true ∧ y.addr = x.addr ∧
        y.data.size = x.data.size) : Fresh pre a sz := by
  intro i x hx hl
  obtain ⟨j, y, hy, hyl, hya, hyd⟩ := hpre i x hx hl
  have := h j y hy hyl
  rwa [hya, hyd] at this

/-- `Fresh` from the allocator's `noOverlap` (a hypothesis symbolic execution leaves after an
allocation) over a list that starts with `pre`. -/
theorem Fresh.of_noOverlap {pre l : List Allocation} {a sz : Int} {n : Nat}
    (h : noOverlap { allocations := AllocList.ofArray (pre ++ l).toArray } a n = true)
    (hn : (n : Int) = sz) : Fresh pre a sz := by
  subst hn
  intro i x hx hl
  have hmem : x ∈ pre ++ l := List.mem_append_left _ (List.mem_of_getElem? hx)
  unfold noOverlap at h
  simp only [AllocList.ofArray_arr, List.any_toArray, Bool.not_eq_true', List.any_eq_false] at h
  have h1 := h x hmem
  simp only [hl, Bool.true_and, Allocation.overlaps] at h1
  split at h1
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    exact hc
  · exact absurd rfl h1

/-- `Fresh` for the caller's allocations, from the callee's (the caller's, then its locals). -/
theorem Fresh.of_append {pre l : List Allocation} {a sz : Int} (h : Fresh (pre ++ l) a sz) :
    Fresh pre a sz :=
  h.of_lookup fun i x hx hl =>
    ⟨i, x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx, hl, rfl, rfl⟩

/-- `minirust_fresh h`, with `h : Fresh (pre ++ …) a sz` from a callee's summary: weaken `h` to the
caller's own allocations `pre` (so that it does not carry the callee's entry allocations). -/
macro "minirust_fresh " h:ident : tactic => `(tactic| repeat replace $h := Fresh.of_append $h)

/-- `Fresh` for allocations after one of them, live before, was changed without moving it: what
`Fresh` says of a live allocation depends only on its address and size. -/
theorem Fresh.of_set {pre : List Allocation} {a sz : Int} {k : Nat} {x y : Allocation}
    (h : Fresh (pre.set k y) a sz) (hx : pre[k]? = some x) (hy : y.live = true)
    (ha : y.addr = x.addr) (hs : y.data.size = x.data.size) : Fresh pre a sz :=
  h.of_lookup fun i z hz hl => by
    by_cases hk : k = i
    · subst hk
      obtain rfl := Option.some.inj (hx.symm.trans hz)
      exact ⟨k, y, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1, hy, ha, hs⟩
    · exact ⟨i, z, by rw [List.getElem?_set_ne hk]; exact hz, hl, rfl, rfl⟩

/-- The new allocation and a live one of the caller's: disjoint. -/
theorem Fresh.disjoint {pre : List Allocation} {a sz : Int} (h : Fresh pre a sz) {i : Nat}
    {d : Array (AbstractByte BasicProvenance)} {b : Int} {al : Nat} {kd : AllocationKind} {e : Unit}
    (hi : pre[i]? = some ⟨d, b, al, kd, true, e⟩) : b + (d.size : Int) ≤ a ∨ a + sz ≤ b :=
  h i _ hi rfl

/-- A smaller part of the new allocation is fresh too. -/
theorem Fresh.mono {pre : List Allocation} {a sz sz' : Int} (h : Fresh pre a sz) (hs : sz' ≤ sz) :
    Fresh pre a sz' := fun i x hx hl =>
  (h i x hx hl).imp id fun h1 => Int.le_trans (Int.add_le_add_left hs a) h1

@[simp] theorem CallJunk.nil (n : Nat) (ids : List Nat) : CallJunk n ids [] := by
  intro j a h; simp at h

/-- The leak condition, allocation by allocation (for the literal list of a callee's allocations
at its return). -/
@[simp] theorem CallJunk.cons_iff {n : Nat} {ids : List Nat} {a : Allocation}
    {junk : List Allocation} :
    CallJunk n ids (a :: junk) ↔
      ((a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ n ∈ ids)) ∧
        CallJunk (n + 1) ids junk := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 a rfl, fun j b hb => ?_⟩
    have := h (j + 1) b (by simpa using hb)
    rwa [show n + (j + 1) = n + 1 + j by omega] at this
  · rintro ⟨ha, h⟩ j b hb
    cases j with
    | zero => simp at hb; subst hb; simpa using ha
    | succ j =>
      have := h j b (by simpa using hb)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

/-- The leak condition of two pieces (a callee's allocations, then the dead `junk` of a call it
made, then more of its own). -/
theorem CallJunk.append_iff {n : Nat} {ids : List Nat} {l₁ l₂ : List Allocation} :
    CallJunk n ids (l₁ ++ l₂) ↔ CallJunk n ids l₁ ∧ CallJunk (n + l₁.length) ids l₂ := by
  constructor
  · intro h
    refine ⟨fun j a ha => h j a ?_, fun j a ha => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha
    · have := h (l₁.length + j) a (by rw [List.getElem?_append_right (by omega)]; simpa using ha)
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h₁, h₂⟩ j a ha
    by_cases hj : j < l₁.length
    · exact h₁ j a (by rwa [List.getElem?_append_left hj] at ha)
    · have := h₂ (j - l₁.length) a (by rwa [List.getElem?_append_right (by omega)] at ha)
      rwa [show n + l₁.length + (j - l₁.length) = n + j by omega] at this

/-- More ids allowed. -/
theorem CallJunk.mono {n : Nat} {ids ids' : List Nat} {junk : List Allocation}
    (h : CallJunk n ids junk) (hs : ∀ k ∈ ids, k ∈ ids') : CallJunk n ids' junk := by
  intro j a ha
  rcases h j a ha with h | ⟨hk, hm⟩
  · exact .inl h
  · exact .inr ⟨hk, hs _ hm⟩

/-- A store into one of the call's live heap allocations keeps the leak condition. -/
theorem CallJunk.set_heap {n : Nat} {ids : List Nat} {junk : List Allocation} {j : Nat}
    {a : Allocation} (h : CallJunk n ids junk) (ha : a.kind = .Heap) (hj : n + j ∈ ids) :
    CallJunk n ids (junk.set j a) := by
  intro i b hb
  rw [List.getElem?_set] at hb
  split at hb
  · next hij =>
    subst hij
    split at hb
    · cases hb; exact .inr ⟨ha, hj⟩
    · cases hb
  · exact h i b hb

/-- Dead stack allocations satisfy the leak condition for any `ids`. -/
theorem CallJunk.of_dead {n : Nat} {ids : List Nat} {junk : List Allocation}
    (h : ∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) : CallJunk n ids junk :=
  fun _ a ha => .inl (h a (List.mem_of_getElem? ha))

/-- A lookup past a prefix of known length: how a callee's post-condition on its own junk (at an
id past its caller's allocations) carries over to the caller's exit list. -/
theorem getElem?_append_of_eq {α : Type _} {l₁ l₂ : List α} {i j : Nat}
    (hi : i = l₁.length + j) : (l₁ ++ l₂)[i]? = l₂[j]? := by
  subst hi; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The leak condition with its first index written differently. -/
theorem CallJunk.of_eq {n m : Nat} {ids : List Nat} {junk : List Allocation}
    (h : CallJunk n ids junk) (e : n = m) : CallJunk m ids junk := e ▸ h

/-- A store of what a slot `j ≠ i` already holds changes nothing (the zero-sized return of `()`). -/
theorem List.set_set_of_getElem? {α} (l : List α) (i j : Nat) (a b : α) (hij : j ≠ i)
    (h : l[j]? = some b) : (l.set i a).set j b = l.set i a := by
  apply List.ext_getElem?; intro n
  rw [List.getElem?_set, List.getElem?_set]
  by_cases hn : j = n
  · subst hn; obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.mp h; simp [Ne.symm hij, hj, hb]
  · simp [hn]

/-- Setting an element to the value it has changes nothing. -/
theorem List.set_eq_self_of_getElem? {α} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

/-- A call that leaves nothing live (`CallExit`) satisfies the leak condition for any `ids`. -/
theorem CallExit.toH {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {pre : List Allocation} {r : Nat} {raddr : Int} {align : Nat}
    {bytes : Array (AbstractByte BasicProvenance)} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {stdout : String}
    {m : Machine BasicMemory} (ids : List Nat)
    (h : CallExit prog gp fp vp pre r raddr align bytes cf callers nb stdout m) :
    CallExitH prog gp fp vp pre r raddr align bytes ids (fun _ => True) cf callers nb stdout m := by
  obtain ⟨junk, acc, ch, hj, hm⟩ := h
  exact ⟨junk, acc, ch, CallJunk.of_dead hj, trivial, hm⟩

/-- `minirust_call h entering k` for a summary `h` with any exit predicate: apply it at a call
(after the `Call` step) and leave the caller's continuation, the exit as hypothesis `hexit`. -/
syntax "minirust_call_h " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_h $h entering $k) => `(tactic| (
      minirust_split_allocs $k
      first | apply Leads.call | (apply Reaches.call; case hd => minirust_depth_le)
      case summary =>
        apply $h <;> minirust_call_side
      intro _ $(Lean.mkIdent `hexit):ident))

open Lean Elab Tactic Meta in
/-- Whether the goal's machine has a frame of one of the functions `stops` (constants, applied to
the bundle's names): a call to one of them has pushed its frame. -/
def hasStopFrame (stops : Array Name) (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isAppOfArity ``StackFrame.mk 8 &&
    stops.any fun c => (e.getArg! 2).getAppFn.isConstOf c).isSome

open Lean Elab Tactic Meta in
/-- `minirust_step` on every goal, depth-first, until its machine has a frame of one of `stops`
(`hasStopFrame`) or the step fails; those goals are left, in order. -/
partial def stepsTo (stops : Array Name) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  if hasStopFrame stops (← instantiateMVars (← g.getType)) then return [g]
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
    out := out ++ (← stepsTo stops g')
  return out

open Lean Elab Tactic Meta in
/-- `minirust_steps_to [f, …]`: execute every goal up to the call of one of the functions
`f, …` (`stepsTo`), so that `minirust_call` applies their summaries there. -/
elab "minirust_steps_to " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← stepsTo stops g)
  setGoals out

open Lean Elab Tactic Meta in
/-- Where the running thread of the goal's machine is: the head constant of the top frame's
function, its next block and statement (literals), and the number of frames on the stack. -/
def topFramePos? (tgt : Expr) : Option (Name × Nat × Nat × Nat) := do
  let th ← tgt.find? (·.isAppOfArity ``Thread.mk 5)
  let mut stack := th.getArg! 2
  let mut depth := 0
  let mut top? : Option Expr := none
  while stack.isAppOfArity ``List.cons 3 do
    if top?.isNone then top? := some (stack.getArg! 1)
    depth := depth + 1
    stack := stack.getArg! 2
  let top ← top?
  guard (top.isAppOfArity ``StackFrame.mk 8)
  let f ← (top.getArg! 2).getAppFn.constName?
  let bb := top.getArg! 5
  guard (bb.isAppOfArity ``BbName.mk 1)
  let b ← bb.appArg!.nat? <|> bb.appArg!.rawNatLit?
  let s ← (top.getArg! 6).nat? <|> (top.getArg! 6).rawNatLit?
  return (f, b, s, depth)

open Lean Elab Tactic Meta in
/-- `minirust_step` on every goal, depth-first, at least once, until the function `pos.1` is back on
top of a stack as deep as at the start, at block `b`, statement `s`. -/
partial def stepsToBlock (f : Name) (depth b s : Nat) (g : MVarId) (first : Bool) :
    TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  unless first do
    if topFramePos? (← instantiateMVars (← g.getType)) == some (f, b, s, depth) then return [g]
  setGoals [g]
  evalTactic (← `(tactic| minirust_step))
  let mut out := []
  for g' in ← getGoals do
    out := out ++ (← stepsToBlock f depth b s g' false)
  return out

open Lean Elab Tactic Meta in
/-- `minirust_steps_to_block b s`: execute the goal (at least one step) up to block `b`, statement
`s` of the function that runs now, at the same stack depth: a loop's head, reached for the next
time. Every branch is executed; the goals at `b`, `s` are left. It fails where a step fails. -/
elab "minirust_steps_to_block " b:num ppSpace s:num : tactic => do
  let g ← getMainGoal
  let some (f, _, _, depth) := topFramePos? (← instantiateMVars (← g.getType))
    | throwError "minirust_steps_to_block: no top frame with a literal position in the goal"
  let rest := (← getGoals).drop 1
  let gs ← stepsToBlock f depth b.getNat s.getNat g true
  setGoals (gs ++ rest)

/-- At a callee's return (the machine is the exit machine): leave the exit predicate of the
machine, simplified as the machine was, for `refine ⟨…⟩`. -/
macro "minirust_return_h" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec))

end MiniRust
