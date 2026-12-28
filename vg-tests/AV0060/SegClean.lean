import AV0060.SegCut
namespace MiniRust.VGTest.AV0060
open Lean Meta Elab Lean.Elab.Tactic

private def keepProp2 (ty : Expr) : Bool :=
  let e := ty.consumeMData
  if e.isAppOfArity ``LT.lt 4 then
    let a := e.appFn!.appArg!; let b := e.appArg!
    -- `0 < a`, `a + n < U64_MOD`
    (b.isFVar && !a.hasFVar) || (a.isFVar && !b.hasFVar) || (a.isAppOfArity ``HAdd.hAdd 6 && a.appFn!.appArg!.isFVar && !a.appArg!.hasFVar && !b.hasFVar)
  else if e.isAppOfArity ``Eq 3 then
    let a := e.appFn!.appArg!; let b := e.appArg!
    a.isAppOfArity ``HMod.hMod 6 && a.appFn!.appArg!.isFVar && !b.hasFVar
  else false

/-- Clear the unnamed facts, except the alignment and the bounds of an address; then the variables that nothing uses. -/
elab "seg_clean2" : tactic => withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.userName.hasMacroScopes || d.userName.isInternal then
      let ty ← instantiateMVars d.type
      if (← isProp ty) then
        if !keepProp2 ty then out := out.push d.fvarId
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

end MiniRust.VGTest.AV0060
