import MiniRustCore.Step.Run

/-!
# Proofs of long executions in parts

The proof term of a long execution is checked at the end as a whole, and that takes several times the memory of the execution itself.
`minirust_sealed tacs` closes the goal by `tacs` and then splits the proof: every few steps become an auxiliary theorem over the
hypotheses that they use, the last steps first, so that the kernel sees one part at a time.
-/

namespace MiniRust
open Lean Elab Tactic Meta

/-- Closes the assignments below `m`, those furthest down first: whenever `limit` metavariables have come together below one of them, its proof
becomes an auxiliary theorem over the hypotheses it uses. The result is how many are not in a theorem yet. -/
partial def sealBelow (limit : Nat) (m : MVarId) : StateRefT MVarIdSet MetaM Nat := do
  if (← get).contains m then return 0
  modify (·.insert m)
  if let some v ← getExprMVarAssignment? m then
    let mut n := 1
    for m' in (Expr.collectMVars ({} : CollectMVars.State) v).result do n := n + (← sealBelow limit m')
    if n < limit then return n
    let some c ← m.withContext do
        let ty ← instantiateMVars (← m.getType)
        let v ← instantiateMVars v
        if ty.hasMVar || v.hasMVar then return none
        unless ← isProp ty do return none
        -- the stored proof of a goal inside `cases` or `generalize` may be about the substituted term already: then a goal above it is taken.
        -- Lean leaves a theorem that the kernel refuses as an axiom in the environment, so that is put back
        let env ← getEnv
        try some <$> withOptions (Elab.async.set · false) (mkAuxTheorem ty v (zetaDelta := true) (cache := false)) catch _ => setEnv env; return none
      | return n
    modifyMCtx fun mctx => { mctx with eAssignment := mctx.eAssignment.insert m c }
    return 1
  else if let some d ← getDelayedMVarAssignment? m then
    sealBelow limit d.mvarIdPending
  else return 0

/-- `minirust_sealed tacs`: close the goal by `tacs`; the proof is split into auxiliary theorems. -/
elab "minirust_sealed " ts:tacticSeq : tactic => do
  let g ← getMainGoal
  let gs ← evalTacticAt ts g
  unless gs.isEmpty do throwError "minirust_sealed: goals are left{indentD (goalsToMessageData gs)}"
  let _ ← (sealBelow 1500 g).run {}
  replaceMainGoal []

end MiniRust
