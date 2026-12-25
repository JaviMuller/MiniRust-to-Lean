import MiniRustCore.Logic.Total

/-!
# Simplify the machine, not the goal around it

A goal of symbolic execution names a machine, a target set and an outcome condition (`Leads o I Q m`, `Reaches …`). A step changes only the
machine. These simplification procedures keep `simp` out of the target and the condition: in a loop proof they hold the variant and the loop's
address facts, and simplifying them at every step does not finish.
-/

namespace MiniRust.Simprocs
open Lean Meta Simp

/-- Replace argument `i` of the application `e` by the result `r` of simplifying it: the new
application and its proof. -/
def congrAt (e : Expr) (i : Nat) (r : Simp.Result) : MetaM Simp.Result := do
  let args := e.getAppArgs
  let f := mkAppN e.getAppFn args[:i]
  let e' := mkAppN (mkApp f r.expr) args[i+1:]
  match r.proof? with
  | Option.none => return { expr := e' }
  | some p =>
    let mut pf ← Meta.mkCongrArg f p
    for a in args[i+1:] do pf ← Meta.mkCongrFun pf a
    return { expr := e', proof? := some pf }

/-- Simplify only argument `i` of the application `e`, then apply the context's rewrite rules to the result. If none applies, stop: `simp`
does not visit the other arguments. A congruence lemma alone does not ensure this: when the argument does not change, `simp` drops the
lemma and simplifies every argument. -/
def lazyK (e : Expr) (i : Nat) : SimpM Step := do
  let rr ← simp e.getAppArgs[i]!
  let r₁ ← congrAt e i rr
  let e' := r₁.expr
  for thms in (← getContext).simpTheorems do
    if let some r₂ ← rewrite? e' thms.post thms.erased "lazyK" false then
      return .visit (← r₁.mkEqTrans r₂)
    if let some r₂ ← rewrite? e' thms.pre thms.erased "lazyK" false then
      return .visit (← r₁.mkEqTrans r₂)
  return .done r₁

end MiniRust.Simprocs

namespace MiniRust

/-- `simp` on a `Leads` goal simplifies only the last argument (the machine, or the step's result of
`AfterStep`) and the rules for the head (`afterStep_ok`, `afterStep_ite`, …), never the target `I` or the outcome
condition `Q` (`MiniRust.Simprocs.lazyK`). `@[congr]` alone does not ensure this: when the machine
does not change (the `try minirust_exec` after a step), `simp` drops the congruence lemma and
simplifies every argument; in a loop proof the target holds the variant
(`xs.length - y < xs.length - i` under `∃ y`), and the `omega` simprocs' case splits on it, with
the loop's address facts, did not finish (Kadane's loop step). -/
simproc ↓ [minirust_unfold] lazyLeads (Leads _ _ _ _) := fun e => do
  unless e.isAppOf ``Leads do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

/-- `lazyLeads` for `AfterStep`: `simp` simplifies only the step's result. -/
simproc ↓ [minirust_unfold] lazyAfterStep (AfterStep _ _ _) := fun e => do
  unless e.isAppOf ``AfterStep do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

/-- `lazyLeads` for `Reaches`: `simp` simplifies only the machine. -/
simproc ↓ [minirust_unfold] lazyReaches (Reaches _ _ _ _) := fun e => do
  unless e.isAppOf ``Reaches do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

/-- `lazyLeads` for `AfterStepT`: `simp` simplifies only the step's result. -/
simproc ↓ [minirust_unfold] lazyAfterStepT (AfterStepT _ _ _) := fun e => do
  unless e.isAppOf ``AfterStepT do return .continue
  Simprocs.lazyK e (e.getAppNumArgs - 1)

end MiniRust
