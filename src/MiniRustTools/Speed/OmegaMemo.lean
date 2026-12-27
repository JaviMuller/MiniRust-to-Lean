import MiniRustCore.Step.Omega

/-!
# Remembered `omega` answers (optimisation)

Importing this module fills the `OmegaMemo` of `hooks` (`MiniRustCore/Step/Hooks.lean`): symbolic execution meets the same arithmetic questions again and
again, within a step and from one step to the next. The answers are those `omega` gives; only the time changes.
-/

namespace MiniRust.Simprocs
open Lean Meta

/-- Answers during one `minirust_exec`, by the question alone: the facts are the same for the whole step. -/
initialize stepAnswers : ThreadRef (Std.HashMap Expr (Option Expr)) ← ThreadRef.new {}

/-- Results of `omega` across symbolic steps (and proofs), keyed by the whole problem: the
proposition and the facts given to `omega` (each fact's free variable and type). The same
problem has the same answer, so a failure is reused anywhere; a proof only where its auxiliary
theorem is in the environment (proofs are elaborated in parallel, each in its own environment).
`stepAnswers` (keyed by the proposition alone) is valid for one `minirust_exec` only, as the facts
change from step to step; this memo lets the next steps skip the comparisons that `omega` already
failed on, e.g. the bytes `x.toNat / 256 ^ k % 256` of a symbolic value stored in memory, met
again by every step. -/
initialize problemAnswers : IO.Ref (Std.HashMap (Expr × Array (FVarId × Expr)) (Option Expr)) ←
  IO.mkRef {}

/-- Proofs of propositions that no fact is connected to (`omegaFactsFor` empty), keyed by the theorem that is being elaborated and the
proposition with its free variables abstracted (`∀ x₁ … xₙ, p`, the variables in order of first occurrence): without facts the answer
depends only on that shape. Most such questions come from code under binders (`a < allocation.addr` inside a `find?` predicate) and mention
fresh variables each time, so `problemAnswers` never matched them; ~3 ms each, thousands per proof. A success is stored as an auxiliary
theorem of the closed statement and applied to the current variables.

The key has the theorem because Lean elaborates the theorems of a file in parallel: looking up an auxiliary theorem of another one
(`Environment.find?`) waits until that one is elaborated completely, so a shared proof made the theorems of a file run one after the other. -/
initialize shapeProofs : IO.Ref (Std.HashMap (Name × Expr) Name) ← IO.mkRef {}

/-- Closed propositions that `omega` does not prove: the same in every theorem. -/
initialize shapeFailures : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}

/-- The theorem that is being elaborated. -/
def currentTheorem : MetaM Name := return ((← getEnv).asyncPrefix?).getD .anonymous

/-- Whether a result of `problemAnswers` for the question `p` can be used: a failure always; a proof
(an auxiliary theorem applied to the question's variables) if its constant exists and still states
`p`. The memo outlives the elaboration of a declaration (it is global): in an editor, a theorem
elaborated again creates its auxiliary theorems again, under the same names, for other questions;
the name alone then gave a proof of another statement, which the kernel rejected. -/
def memoProofUsable (p : Expr) : Option Expr → MetaM Bool
  | none => pure true
  | some pr => do
    let some c := pr.getAppFn.constName? | return false
    unless (← getEnv).contains c do return false
    return (← instantiateMVars (← inferType pr)) == p

/-- The three memories behind the interface of `MiniRustCore/Step/Hooks.lean`. -/
def rememberAll : OmegaMemo where
  newStep := stepAnswers.set {}
  question? p := return (← stepAnswers.get).get? p
  setQuestion p r := stepAnswers.modify (·.insert p r)
  problem? key := do
    let some r := (← problemAnswers.get).get? key | return none
    if ← memoProofUsable key.1 r then return some r else return none
  setProblem key r := problemAnswers.modify (·.insert key r)
  shape? closed := do
    if (← shapeFailures.get).contains closed then return some none
    let some c := (← shapeProofs.get).get? (← currentTheorem, closed) | return none
    let env ← getEnv
    -- never wait for another branch of the environment
    unless env.containsOnBranch c do return none
    -- the constant must still be the theorem stored (see `memoProofUsable`)
    let some info := env.find? c | return none
    if info.type == closed then return some (some c) else return none
  setShape closed r := do
    match r with
    | none => shapeFailures.modify (·.insert closed)
    | some c => shapeProofs.modify (·.insert (← currentTheorem, closed) c)

initialize hooks.modify fun h => { h with omega := rememberAll }

end MiniRust.Simprocs
