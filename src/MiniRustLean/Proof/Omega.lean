import MiniRustLean.Proof.Unfold

/-!
# `minirust_omega`

`omega` recognises a comparison by the type it is stated at, so a fact or goal at type `Address`,
`Size`, `Offset` or `Align` (abbreviations of `Int` and `Nat`) is invisible to it: it then fails,
or proves nothing from the hypotheses that mention those types. `minirust_omega` first restates
the goal and every hypothesis over `Int`/`Nat` (`unfoldNumAbbrevs`, definitionally equal), then
calls `omega`. The symbolic-execution tactics do the same internally (`proveByOmega`).
-/

namespace MiniRust

open Lean Elab Tactic Meta in
/-- `omega` after restating the goal and every hypothesis over `Int`/`Nat`
(`unfoldNumAbbrevs`): `omega` skips facts whose relation is at type `Address`, `Size`,
`Offset` or `Align`. -/
elab "minirust_omega" : tactic => withMainContext do
  let mut g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' := MiniRust.Simprocs.unfoldNumAbbrevs t
  if t' != t then g ← g.replaceTargetDefEq t'
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ty' := MiniRust.Simprocs.unfoldNumAbbrevs ty
    if ty' != ty then g ← g.replaceLocalDeclDefEq d.fvarId ty'
  replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

end MiniRust
