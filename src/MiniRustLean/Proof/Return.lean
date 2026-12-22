import MiniRustLean.Proof.VecLayout

/-!
# Closing a summary after several calls

`minirust_return_any` closes a summary's proof at the callee's return, whatever the execution before it:

* the callee's allocations may lie between the dead allocations (`junk`) of any number of calls (`minirust_return`
  takes at most one `junk` at the end);
* the result's bytes may be those of another expression of the same value (as `minirust_return_eq`).
-/

namespace MiniRust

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
  rw [List.set_eq_self_of_getElem? hR]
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

end MiniRust
