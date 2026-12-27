import MiniRustCore.Step.Run

/-!
# Clear the facts that the execution does not need (optimisation)

`minirust_tidy`; the executors do it after every step (`Speed/Segment.lean`). Which facts: `Calls/Walk.lean`.
-/

namespace MiniRust
open Lean Elab Tactic Meta

/-- The bound `(isUpper, e)` that a hypothesis states of the variable `x`: `0 < x`, `1 ≤ x`, `0 ≤ x + k` give `(false, x…)`,
`x < N`, `x + k < N` give `(true, …)`. -/
def varBound? (ty : Expr) : Option (Bool × FVarId × Bool) := do
  -- `x` or `x + k`
  let base (e : Expr) : Option (FVarId × Bool) :=
    if e.isFVar then some (e.fvarId!, false)
    else if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 4).isFVar && !(e.getArg! 5).hasFVar then some ((e.getArg! 4).fvarId!, true) else none
  guard (ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4)
  let (l, r) := (ty.getArg! 2, ty.getArg! 3)
  if !l.hasFVar then return (false, ← base r)
  if !r.hasFVar then return (true, ← base l)
  none

/-- The hypotheses about the addresses of locals (`a_…`) that say nothing more, for `minirust_tidy`:
* those about an address that the goal mentions nowhere but in dead allocations and in the log of the last accesses,
* `noOverlap …` (it holds the whole memory; `Fresh.of_noOverlap` reads it before),
* `1 ≤ a`, `0 ≤ a + k` besides `0 < a`, and `a < N` besides `a + k < N`,
* `True`, and repeated facts without an accessible name.

With `auto` (what the executors do after a step) a fact with an accessible name stays unless it is
arithmetic, and `noOverlap` stays as long as its address is alive: the proof can use them later. -/
def tidyVars (g : MVarId) (auto : Bool := false) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let live := tgt.replace fun e =>
    if (e.isAppOf ``Allocation.mk && e.getAppArgs.any (·.isConstOf ``Bool.false)) || e.isAppOf ``Access.mk then some (mkConst ``Unit)
    else none
  let used := (collectFVars {} live).fvarSet
  let mut addrs : FVarIdSet := {}
  let mut dead : FVarIdSet := {}
  let mut facts : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type.isConstOf ``Int && d.userName.eraseMacroScopes.toString.startsWith "a_" then
      addrs := addrs.insert d.fvarId
      unless used.contains d.fvarId do dead := dead.insert d.fvarId
    else if ← isProp d.type then facts := facts.push (d.fvarId, ← instantiateMVars d.type)
  -- the addresses with `0 < a` and with `a + k < N`
  let mut pos : FVarIdSet := {}
  let mut top : FVarIdSet := {}
  for (_, ty) in facts do
    if let some (up, x, plus) := varBound? ty then
      if up && plus then top := top.insert x
      if !up && !plus && ty.isAppOf ``LT.lt then pos := pos.insert x
  let mut seen : Std.HashSet Expr := {}
  let mut gone : Array FVarId := #[]
  -- a repeated fact goes unless a proof can name it (`minirust_open` leaves each `h_f` twice; two summaries can state the same)
  let hidden (h : FVarId) : MetaM Bool := return (← h.getUserName).hasMacroScopes
  for (h, ty) in facts do unless ← hidden h do seen := seen.insert ty
  for (h, ty) in facts do
    if used.contains h then continue
    -- `noOverlap memory a size` is about `a` only, but `memory` holds the addresses of all locals
    let about := match ty.eq? with | some (_, l, _) => if auto && l.isAppOf ``noOverlap then l.appFn!.appArg! else ty | none => ty
    let drop := ty.isConstOf ``True || (seen.contains ty && (← hidden h)) || ((collectFVars {} about).fvarSet.any (dead.contains ·) && (!auto || (← hidden h) || Simprocs.isArithFact ty)) ||
      (!auto && match ty.eq? with | some (_, l, _) => l.isAppOf ``noOverlap | none => false) ||
      (match varBound? ty with
        | some (up, x, plus) => addrs.contains x && (if up then !plus && top.contains x else (plus || ty.isAppOf ``LE.le) && pos.contains x)
        | none => false)
    if drop then gone := gone.push h else seen := seen.insert ty
  let g ← g.tryClearMany gone
  g.tryClearMany dead.toArray

/-- Clear the facts about addresses of locals that the execution does not need (`tidyVars`). -/
elab "minirust_tidy" : tactic => liftMetaTactic1 fun g => tidyVars g

end MiniRust
