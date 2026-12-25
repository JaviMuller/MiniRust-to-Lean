import MiniRustCore.Step.Call
import MiniRustTools.Speed.Engine

/-!
# Execute up to a call

`minirust_step` on every goal, depth-first, until the machine reaches a place; the goals there are left, in order. A goal whose steps stop earlier
is left where they stop.

* `minirust_steps_to [f, …]`: until a function `f` is on the stack. For a function that is not running yet.
* `minirust_steps_to_top [f, …]`: until `f` is on top of the stack. For a function whose frame is further down.
* `minirust_steps_to_rec [f, …]`: until the stack has one frame of `f` more. For a recursive call from the body of `f`.
* `minirust_steps_to_block b s`: until the running function is at block `b`, statement `s`: a loop's head, reached for the next time.
-/

namespace MiniRust

open Lean Elab Tactic Meta

/-- Whether the goal's machine has a frame of one of the functions `stops` (constants, applied to
the bundle's names): a call to one of them has pushed its frame. -/
def hasStopFrame (stops : Array Name) (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isAppOfArity ``StackFrame.mk 8 &&
    stops.any fun c => (e.getArg! 2).getAppFn.isConstOf c).isSome

/-- The function of the machine's top frame (the first `StackFrame.mk` in the target). -/
def topFrameIs (stops : Array Name) (tgt : Expr) : Bool :=
  match tgt.find? (fun e => e.isAppOfArity ``StackFrame.mk 8) with
  | some e => stops.any fun c => (e.getArg! 2).getAppFn.isConstOf c
  | none => false

/-- The number of distinct frames of the functions `fs` in the target. -/
def countFrames (fs : Array Name) (tgt : Expr) : MetaM Nat := do
  let n ← IO.mkRef 0
  Meta.forEachExpr' tgt fun e => do
    if e.isAppOfArity ``StackFrame.mk 8 && fs.any fun c => (e.getArg! 2).getAppFn.isConstOf c then n.modify (· + 1)
    return true
  n.get

/-- `minirust_step` on `g`, depth-first, until `stop` holds of the goal or the step fails; those goals, in order. -/
partial def stepsUntil (stop : Expr → MetaM Bool) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let tgt ← instantiateMVars (← g.getType)
  if ← g.withContext (stop tgt) then return [g]
  let s ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| minirust_step))
  catch _ =>
    s.restore
    return [g]
  let mut out := []
  for g' in ← getGoals do
    out := out ++ (← stepsUntil stop g')
  return out

/-- `stepsUntil` on every goal; `stop` is computed from the goal where the execution starts. -/
def stepsUntilAll (stop : Expr → MetaM (Expr → MetaM Bool)) : TacticM Unit := do
  let mut out := []
  for g in ← getGoals do
    let stop ← g.withContext do stop (← instantiateMVars (← g.getType))
    out := out ++ (← stepsUntil stop g)
  setGoals out

/-- `minirust_steps_to [f, …]`: execute every goal up to the call of one of the functions
`f, …`, so that `minirust_call` applies their summaries there. -/
elab "minirust_steps_to " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  stepsUntilAll fun _ => pure fun tgt => pure (hasStopFrame stops tgt)

/-- `minirust_steps_to_top [f, …]`: execute every goal until the top frame is one of `f, …`
(a recursive call: the caller's own frame of `f` is further down). -/
elab "minirust_steps_to_top " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  stepsUntilAll fun _ => pure fun tgt => pure (topFrameIs stops tgt)

/-- `minirust_steps_to_rec [f, …]`: execute every goal until the next call of one of `f, …`, also from their own bodies
(a recursive call). -/
elab "minirust_steps_to_rec " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  stepsUntilAll fun start => do
    let n ← countFrames stops start
    return fun tgt => return (← countFrames stops tgt) > n

/-- Where the running thread of the goal's machine is: the head constant of the top frame's
function, its next block and statement (literals), and the number of frames on the stack. -/
def topFramePos? (tgt : Expr) : Option (Name × Nat × Nat × Nat) := do
  let th ← tgt.find? (·.isAppOfArity ``Thread.mk 5)
  let mut stack := th.getArg! 2
  let mut depth := 0
  let mut top? : Option Expr := none
  while stack.isAppOfArity ``List.cons 3 do
    if top?.isNone then top? := some (stack.getArg! 1)
    depth := depth + 1
    stack := stack.getArg! 2
  let top ← top?
  guard (top.isAppOfArity ``StackFrame.mk 8)
  let f ← (top.getArg! 2).getAppFn.constName?
  let bb := top.getArg! 5
  guard (bb.isAppOfArity ``BbName.mk 1)
  let b ← bb.appArg!.nat? <|> bb.appArg!.rawNatLit?
  let s ← (top.getArg! 6).nat? <|> (top.getArg! 6).rawNatLit?
  return (f, b, s, depth)

/-- `minirust_step` on every goal, depth-first, at least once, until the function `pos.1` is back on
top of a stack as deep as at the start, at block `b`, statement `s`. -/
partial def stepsToBlock (f : Name) (depth b s : Nat) (g : MVarId) (first : Bool) :
    TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  unless first do
    if topFramePos? (← instantiateMVars (← g.getType)) == some (f, b, s, depth) then return [g]
  setGoals [g]
  evalTactic (← `(tactic| minirust_step))
  let mut out := []
  for g' in ← getGoals do
    out := out ++ (← stepsToBlock f depth b s g' false)
  return out

/-- `minirust_steps_to_block b s`: execute the goal (at least one step) up to block `b`, statement
`s` of the function that runs now, at the same stack depth: a loop's head, reached for the next
time. Every branch is executed; the goals at `b`, `s` are left. It fails where a step fails. -/
elab "minirust_steps_to_block " b:num ppSpace s:num : tactic => do
  let g ← getMainGoal
  let some (f, _, _, depth) := topFramePos? (← instantiateMVars (← g.getType))
    | throwError "minirust_steps_to_block: no top frame with a literal position in the goal"
  let rest := (← getGoals).drop 1
  let gs ← stepsToBlock f depth b.getNat s.getNat g true
  setGoals (gs ++ rest)

end MiniRust
