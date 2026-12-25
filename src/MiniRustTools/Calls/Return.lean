import MiniRustTools.Calls.Frames
import MiniRustTools.Calls.Heap
import MiniRustCore.Values.Pointer

/-!
# Close a summary at the callee's return

The goal is the machine in which the callee has returned; each tactic proves that it is the summary's exit.

| Tactic | When |
|---|---|
| `minirust_return` (`MiniRustCore/Step/Call.lean`) | at most one call before, the result's bytes as in the statement |
| `minirust_return_eq` | the result's bytes are those of another expression of the same value |
| `minirust_return_any` | both, after any number of calls |
| `minirust_return_junk` | the calls before left `junk` among other allocations |
| `minirust_return_unit` | the function returns `()` |
| `minirust_return_zst` | the same, without another run of the executor |
| `minirust_exit_set hR and hne` | the function returns `()` and changed one allocation |
| `minirust_exit` | a large machine (many calls composed): the executor does not run on it again |
| `minirust_return_h` | an exit of any other form: it is left as the goal |

`minirust_bytes_eq` proves that two expressions have the same bytes; `minirust_junk_parts` and `minirust_junk_dead` prove that the callee's
allocations are dead.
-/

namespace MiniRust

/-- Close an equation between two byte lists (or arrays) whose bytes encode two expressions of the
same value (e.g. the integer a function returns and the summary's result): the encodings unfolded
(`u64Bytes`, `i64Bytes`, `i32Bytes`), then each byte by `omega`. -/
macro "minirust_bytes_eq" : tactic => `(tactic| first
  | rfl
  | (set_option linter.unusedSimpArgs false in
      try simp only [u64Bytes, i64Bytes, i32Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_toArray]
     try first | apply congrArg List.toArray | apply congrArg Array.mk
     simp only [List.cons.injEq, AbstractByte.Init.injEq, and_true, true_and]
     repeat' apply And.intro
     all_goals first | rfl | (congr 1; omega)))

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

/-- `minirust_return` for a result whose bytes are those of another expression of the same value:
the exit machine fixes the bytes (`CallExit.of_bytes`), and `minirust_bytes_eq` proves them equal to
the summary's. Facts about the two expressions (e.g. what `tmod` is here) go into the context
first. -/
macro "minirust_return_eq" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      first
        | minirust_junk_parts
        | (simp; done)
        | simpa using ‹∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = AllocationKind.Stack›
    all_goals minirust_bytes_eq))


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
    first
      | (try (rw [List.set_set_of_getElem?]
              case hij => first | assumption | exact Ne.symm (by assumption)
              case h => assumption)
         refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
         case heq => first | rfl | (congr 1 <;> rfl)
         case hj => first | minirust_junk_parts | minirust_junk_dead)
      | (refine ⟨?_, ?_, ?_, ?hj, ?heq⟩
         case heq => first | rfl | (congr 1 <;> rfl)
         case hj => minirust_junk_parts)))

/-- `minirust_return` after calls that left `junk` among other allocations: the fact that the allocations after
`pre` are dead is taken apart, the callees' parts by the `hjunk` facts. -/
macro "minirust_return_junk" : tactic => `(tactic| (
    refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      true_and]
    repeat' apply And.intro
    all_goals assumption))

/-- The end of a `()` function that changed one allocation: the caller's slot for the result keeps its contents (`hR`), since the function
changed another one (`hne`). -/
macro "minirust_exit_set " hR:term " and " hne:term : tactic => `(tactic| (
  refine Reaches.here (M := BasicMemory) ?_
  try minirust_exec
  unfold CallExit
  rw [List.set_of_getElem?_eq (l := List.set _ _ _) ((List.getElem?_set_ne $hne).trans $hR)]
  refine ⟨_, _, _, ?_, rfl⟩
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    true_and]
  repeat' apply And.intro
  all_goals assumption))

/-- `minirust_return` after any number of calls; when the result's bytes are not the summary's, they are proved equal
(`minirust_bytes_eq`), for which facts about the two values go into the context first. -/
macro "minirust_return_any" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    first
      | (unfold CallExit
         refine ⟨_, _, _, ?_, rfl⟩
         first | minirust_junk_parts | minirust_junk_dead)
      | (apply CallExit.of_bytes
         on_goal 1 =>
           unfold CallExit
           refine ⟨_, _, _, ?_, rfl⟩
           first | minirust_junk_parts | minirust_junk_dead
         all_goals minirust_bytes_eq)))

/-- The return of `()` into its (empty) return place, which the execution leaves as it was: `CallExit` without the write. -/
theorem CallExit.unit {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} {r : Nat} {raddr : Int} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (hR : pre[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩) (h : CallExitZ prog gp fp vp pre cf callers nb out m) :
    CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out m := by
  unfold CallExit
  rw [List.set_of_getElem?_eq hR]
  exact h

/-- `minirust_return_any` for a function that returns `()`: the return place is found from the `r ≠ k` facts in the
context, `k` the allocations the function changed. -/
macro "minirust_return_unit" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    refine CallExit.unit ?_ ?_
    · first | assumption | (simp only [List.getElem?_set_ne, ne_eq, not_false_eq_true, *]; done)
    · unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      first | minirust_junk_parts | minirust_junk_dead))



/-- At a callee's return (the machine is the exit machine): leave the exit predicate of the
machine, simplified as the machine was, for `refine ⟨…⟩`. -/
macro "minirust_return_h" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec))

/-- `minirust_return_unit` without another run of the executor, and with the `r ≠ k` facts in either direction. -/
macro "minirust_return_zst" : tactic => `(tactic| (
  first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit ?_ ?_
  · repeat (first | assumption | rw [List.getElem?_set_ne (by first | assumption | exact Ne.symm (by assumption))])
  · unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    first | minirust_junk_parts | minirust_junk_dead))

end MiniRust
