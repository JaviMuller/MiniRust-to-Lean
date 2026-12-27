import MiniRustCore.Step.Omega

/-!
# `omega` with the facts about the goal first (optimisation)

Plain `omega` reads every arithmetic hypothesis: seconds per call with a thousand of them. Here it first gets only those connected to the goal
through shared atoms, as symbolic execution does (`MiniRustCore/Step/Omega.lean`), when this leaves out at least half of 40 or more. If that fails, or
with options, `omega` runs as it is, so nothing that it proves is lost.
-/
open Lean Elab Tactic Meta MiniRust MiniRust.Simprocs
namespace MiniRust.OmegaNear
/-- A proposition `omega` can use: comparisons of numbers under connectives. -/
partial def arith (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  match ty.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => arith a || arith b
  | (``Not, #[a]) => arith a
  | (``Dvd.dvd, #[t, _, _, _]) => isNumType t
  | _ => isArithFact ty

/-- The hypotheses connected to `tgt`, transitively, and the number of those that `omega` would get. -/
def connected (tgt : Expr) : MetaM (Array Expr × Nat) := do
  let mut cands : Array (Expr × Array Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if arith ty then cands := cands.push (d.toExpr, (omegaAtoms ty).toArray)
  let mut seen := omegaAtoms tgt
  let mut taken := cands.map fun _ => false
  let mut changed := true
  while changed do
    changed := false
    for h : i in [0:cands.size] do
      if taken[i]! then continue
      if cands[i].2.any seen.contains then
        taken := taken.set! i true
        for a in cands[i].2 do seen := seen.insert a
        changed := true
  let mut out := #[]
  for h : i in [0:cands.size] do if taken[i]! then out := out.push cands[i].1
  return (out, cands.size)

@[tactic Lean.Parser.Tactic.omega] def omegaNear : Tactic := fun stx => do
  -- with options: as it is
  unless stx[1][0].getNumArgs == 0 do throwUnsupportedSyntax
  let g ← getMainGoal
  let some r ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      if tgt.hasExprMVar || tgt.consumeMData.isConstOf ``False then return none
      let (facts, all) ← connected tgt
      -- worth a try only if it leaves most facts out
      if all < 40 || facts.size * 2 > all then return none
      return some facts
    | throwUnsupportedSyntax
  let s ← saveState
  try
    let g0 ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType)
    let old ← g.withContext getLCtx
    let some g' ← g0.mvarId!.falseOrByContra | throwError "closed"
    g'.withContext do
      let extra := (← getLocalHyps).filter fun h => !old.contains h.fvarId!
      Omega.omega (r ++ extra).toList g'
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      g.assign (← mkAuxTheorem ty (← instantiateMVars g0) (zetaDelta := true))
    replaceMainGoal []
  catch _ =>
    s.restore
    throwUnsupportedSyntax
end MiniRust.OmegaNear
