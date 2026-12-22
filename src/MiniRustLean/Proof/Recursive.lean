import MiniRustLean.Proof.Compose

/-!
# Recursive calls

`minirust_steps_to [f]` and `minirust_steps_to_top [f]` stop at a frame of `f`, so they stop at once in the body
of `f` itself. `minirust_steps_to_rec [f]` executes the body of `f` up to its next recursive call: until the machine has
one frame of `f` more. The summary of `f` (the induction hypothesis) applies there.
-/

namespace MiniRust
open Lean Elab Tactic Meta

/-- The number of distinct frames of the functions `fs` in the target. -/
def countFrames (fs : Array Name) (tgt : Expr) : MetaM Nat := do
  let n ← IO.mkRef 0
  Meta.forEachExpr' tgt fun e => do
    if e.isAppOfArity ``StackFrame.mk 8 && fs.any fun c => (e.getArg! 2).getAppFn.isConstOf c then n.modify (· + 1)
    return true
  n.get

/-- `minirust_step` on every goal until there are more than `n` frames of `fs`. -/
partial def stepsToRec (fs : Array Name) (n : Nat) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let tgt ← instantiateMVars (← g.getType)
  if (← g.withContext (countFrames fs tgt)) > n then return [g]
  let s ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| minirust_step))
  catch _ =>
    s.restore
    return [g]
  let mut out := []
  for g' in ← getGoals do
    out := out ++ (← stepsToRec fs n g')
  return out

/-- `minirust_steps_to_rec [f, …]`: execute every goal until the next call of one of `f, …`, also from their own bodies
(a recursive call). A goal whose steps stop earlier is left there. -/
elab "minirust_steps_to_rec " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let mut out := []
  for g in ← getGoals do
    let n ← g.withContext do countFrames stops (← instantiateMVars (← g.getType))
    out := out ++ (← stepsToRec stops n g)
  setGoals out

/-- `minirust_call_at` for a recursive call: the execution up to it (`minirust_steps_to_rec`), then the summary `h`. -/
syntax "minirust_call_rec " "[" ident,* "] " term " entering " num : tactic

macro_rules
  | `(tactic| minirust_call_rec [$fs,*] $h entering $k) => `(tactic| (
      try simp only [soloMachine, ptrBytes] at ⊢
      minirust_steps_to_rec [$fs,*]
      minirust_call' $h entering $k
      try simp only [soloMachine, ptrBytes] at ⊢))

end MiniRust
