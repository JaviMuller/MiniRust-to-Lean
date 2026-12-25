import MiniRustCore.Step.Profile

/-!
# What an optimisation may plug into symbolic execution

`minirust_step` works without any optimisation. `hooks` holds the places where one can make it faster without changing what it proves:
importing `MiniRustTools.Speed.Engine` fills them. A tactic cannot tell which version runs; a proof checks the same way with both, as far as
its time and memory allow.
-/

namespace MiniRust.Simprocs
open Lean Meta

/-- What is remembered of earlier `omega` calls (an answer: `none` for a failure, else a proof). The default remembers nothing.
`key` is a whole problem: the question, and each fact's variable and type. -/
structure OmegaMemo where
  /-- Forget what holds for one step only: the hypotheses change. -/
  newStep : MetaM Unit := pure ()
  question? : Expr → MetaM (Option (Option Expr)) := fun _ => pure none
  setQuestion : Expr → Option Expr → MetaM Unit := fun _ _ => pure ()
  problem? : Expr × Array (FVarId × Expr) → MetaM (Option (Option Expr)) := fun _ => pure none
  setProblem : Expr × Array (FVarId × Expr) → Option Expr → MetaM Unit := fun _ _ => pure ()
  /-- For a closed statement: the theorem that proves it. -/
  shape? : Expr → MetaM (Option (Option Name)) := fun _ => pure none
  setShape : Expr → Option Name → MetaM Unit := fun _ _ => pure ()
  deriving Inhabited

/-- The places an optimisation may fill. -/
structure Hooks where
  /-- Simplification procedures tried before `simp` enters a subterm (`Step/Simp.lean`). -/
  simprocs : Array Name := #[]
  /-- Rewrite the head of a step with an equation proved once, before `simp` unfolds the rest. Returns what the step executes, for the
  profile. -/
  stepHead : Elab.Tactic.TacticM String := pure "step"
  /-- Whether `stepHead` applies to the goal as it is: then the step does not wait for a case split. May change the goal: the caller
  restores it. -/
  stepReady : Elab.Tactic.TacticM Bool := pure false
  /-- Remembered `omega` answers. -/
  omega : OmegaMemo := {}
  deriving Inhabited

initialize hooks : IO.Ref Hooks ← IO.mkRef {}

end MiniRust.Simprocs
