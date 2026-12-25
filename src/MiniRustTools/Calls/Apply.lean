import MiniRustTools.Calls.Frames
import MiniRustTools.Calls.Side
import MiniRustTools.Calls.Steps

/-!
# Apply a callee's summary

| At the call already | Execute up to the call of `f` first | For a summary that ends in |
|---|---|---|
| `minirust_call h entering k` (`MiniRustCore/Step/Call.lean`) | | `CallExit` |
| `minirust_call' h entering k` | `minirust_call_at [f] h entering k`; from the body of `f` itself: `minirust_call_rec [f] h entering k` | `CallExit` or `CallExitZ` |
| `minirust_call_h h entering k` | `minirust_call_h_at [f] h entering k` | any exit: it is left as the hypothesis `hexit` |
-/

namespace MiniRust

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

/-- `minirust_call_at [f, …] h entering k`: the machine unfolded (`soloMachine`, `ptrBytes`),
execution up to the call of one of `f, …` (`minirust_steps_to`), the summary `h` applied there
with the callee's `k` entry allocations (`minirust_call'`: an exit `CallExit`, or `CallExitZ` for
drop glue), and the machine unfolded again for the steps after the call (the summary's exit machine is folded). A value the caller decodes from the
callee's result (e.g. `u64Bytes v` in its slot) is unfolded by the caller. -/
syntax "minirust_call_at " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_at [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to [$fs,*]
      minirust_call' $h entering $k
      try simp only [soloMachine, ptrBytes] at ⊢))

/-- `minirust_call_at` for a summary with a heap exit (`minirust_call_h`): the exit is left as the
hypothesis `hexit`, for the caller to take apart before the next steps. -/
syntax "minirust_call_h_at " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_h_at [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to [$fs,*]
      minirust_call_h $h entering $k))

/-- `minirust_call_at` for a recursive call: the execution up to it (`minirust_steps_to_rec`), then the summary `h`. -/
syntax "minirust_call_rec " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_rec [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to_rec [$fs,*]
      minirust_call' $h entering $k
      try simp only [soloMachine, ptrBytes] at ⊢))

end MiniRust
