import AV0060.SegSpec
/-!
Cutting a long symbolic run in pieces that check separately. A head is a definition of type `{ R : Prop // R → goal }`:
`seg_clean` drops the hypotheses the executor made and the rest does not need, and `seg_cut` closes the goal by the hypothesis
`R`, where `R` becomes the statement "for all variables and hypotheses in scope, the goal". The next file proves `head.1`
(`seg_enter head`).
-/
namespace MiniRust.VGTest.AV0060
open Lean Meta Elab Lean.Elab.Tactic

private def keepProp (ty : Expr) : Bool :=
  let e := ty.consumeMData
  if e.isAppOfArity ``LT.lt 4 then
    let a := e.appFn!.appArg!; let b := e.appArg!
    -- `0 < a`, `a + n < U64_MOD`
    (b.isFVar && !a.hasFVar) || (a.isAppOfArity ``HAdd.hAdd 6 && a.appFn!.appArg!.isFVar && !a.appArg!.hasFVar && !b.hasFVar)
  else if e.isAppOfArity ``Eq 3 then
    let a := e.appFn!.appArg!; let b := e.appArg!
    a.isAppOfArity ``HMod.hMod 6 && a.appFn!.appArg!.isFVar && !b.hasFVar
  else false

/-- Clear the unnamed facts, except the alignment and the bounds of an address; then the variables that nothing uses. -/
elab "seg_clean" : tactic => withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes || d.userName.isInternal then
      let ty ← instantiateMVars d.type
      if (← isProp ty) then
        if !keepProp ty then out := out.push d.fvarId
  let g ← (← getMainGoal).tryClearMany out
  let vars ← g.withContext do
    let mut vs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless (← isProp d.type) do vs := vs.push d.fvarId
    return vs
  -- an address that only its own bounds mention is not removed: harmless
  let g ← g.tryClearMany vars
  replaceMainGoal [g]

/-- Close the goal by `h : ?R`, with `?R` the goal closed over everything in scope but `h`. -/
elab "seg_cut" h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let hd ← getLocalDeclFromUserName h.getId
  let R := (← instantiateMVars hd.type)
  unless R.isMVar do throwError "seg_cut: the type of {h} is not a metavariable: {R}"
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == hd.fvarId then continue
    fs := fs.push d.toExpr
  let ty ← instantiateMVars (← g.getType)
  let closed ← instantiateMVars (← mkForallFVars fs ty)
  if closed.hasExprMVar then throwError "seg_cut: metavariables left"
  if closed.hasFVar then throwError "seg_cut: depends on {h}"
  R.mvarId!.assign closed
  g.assign (mkAppN hd.toExpr fs)
  replaceMainGoal []

/-- Unfold the statement `head.1` of a cut and introduce it, with the names of the head. -/
elab "seg_enter" h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let c ← realizeGlobalConstNoOverload h
  let ty ← instantiateMVars (← g.getType)
  let some v := (← getConstInfo c).value? | throwError "seg_enter: {c} has no value"
  let ty' := ty.replace fun e => if e.isConstOf c then some v else none
  let ty' ← whnfR (← Core.betaReduce ty')
  let g ← g.change ty' (checkDefEq := false)
  let (_, g) ← g.introNP ty'.getForallBinderNames.length
  replaceMainGoal [g]
end MiniRust.VGTest.AV0060
