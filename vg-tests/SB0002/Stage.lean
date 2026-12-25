import Lean

/-!
# A long execution in stages

`noncomputable def A : Stage G := by intro …; stage => tacs` runs `tacs` and stops: the goal that is left, with all its hypotheses, becomes the
statement `A.1`, and `A.2 : A.1 → G`; the context starts empty there. The next declaration goes on, in the same module or in the next one: `theorem B : A.1 := by stage_intro A; tacs`
(or `def B : Stage A.1`), and `A.2 B : G`. Lean releases the memory of a proof's execution at the end of its declaration.
-/

namespace MiniRust

/-- A statement that `G` follows from. -/
def Stage (G : Prop) : Type := { S : Prop // S → G }

open Lean Elab Tactic Meta

/-- `quiet => tacs`: `tacs` without info trees and without a saved state for every tactic. Lean keeps both until the end of the
declaration, with the whole goal at every step. -/
elab "quiet" " => " t:tacticSeq : tactic =>
  Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t

/-- Stops the proof when an earlier step logged an error (a call with a side condition left goes on with unknowns). -/
elab "check_ok" : tactic => do
  if (← Lean.Core.getMessageLog).hasErrors then throwError "stopped after the first error"

/-- Proves `Stage G` by `tacs`, which leave one goal: the statement. -/
elab "stage" " => " t:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← g.getType)
    let .app (.app (.const ``Subtype _) _) p := tgt | throwError "stage: not a Stage"
    let .lam _ _ (.forallE _ _ G _) _ := p | throwError "stage: not a Stage"
    let top ← mkFreshExprSyntheticOpaqueMVar G
    setGoals [top.mvarId!]
    Term.withoutTacticIncrementality true <| withEnableInfoTree false <| evalTactic t
    let gs ← getUnsolvedGoals
    let [g'] := gs | throwError "stage: {gs.length} goals are left, not one"
    -- the goal left, closed over its whole context
    let (T, xs) ← g'.withContext do
      let mut xs := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail then
          if d.isLet then throwError "stage: a local definition {d.userName}"
          xs := xs.push d.toExpr
      return (← instantiateMVars (← mkForallFVars xs (← instantiateMVars (← g'.getType))), xs)
    if T.hasMVar then throwError "stage: the goal has unknowns"
    if T.hasFVar then throwError "stage: the goal depends on a variable outside its context"
    let pf ← withLocalDeclD `h T fun h => do
      g'.assign (mkAppN h xs)
      mkLambdaFVars #[h] (← instantiateMVars top)
    g.assign (mkApp4 (.const ``Subtype.mk [1]) (mkSort 0) p T pf)
  setGoals []

/-- Starts the next stage: the statement `A.1`, its hypotheses under their names. -/
elab "stage_intro " a:ident : tactic => do
  let c ← realizeGlobalConstNoOverloadWithInfo a
  let g ← getMainGoal
  let T ← instantiateMVars (← g.getType)
  let e ← match T with
    | .proj _ 0 e => pure e
    | _ => if T.isAppOfArity ``Subtype.val 3 then pure T.appArg! else throwError "stage_intro: not the statement of a stage"
  unless e.getAppFn.isConstOf c do throwError "stage_intro: not the statement of {c}"
  let e ← whnfD e
  unless e.isAppOfArity ``Subtype.mk 4 do throwError "stage_intro: {c} has no statement"
  let g ← (← g.change (e.getArg! 2)).cleanup
  let mut n := 0
  let mut t := e.getArg! 2
  repeat
    match t with
    | .forallE _ _ b _ => n := n + 1; t := b
    | .mdata _ b => t := b
    | _ => break
  let (_, g) ← g.introNP n
  replaceMainGoal [g]

end MiniRust
