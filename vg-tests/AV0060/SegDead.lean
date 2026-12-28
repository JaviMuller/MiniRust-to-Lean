import AV0060.SegMid
namespace MiniRust.VGTest.AV0060
open MiniRust
open Lean Meta Elab Lean.Elab.Tactic in
/-- Forget the bytes of the dead allocations in the goal (only there: a live allocation may hold the same bytes). -/
elab "seg_forget" : tactic => do
  for _ in [0:80] do
    let g ← getMainGoal
    let done ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let some e := ty.find? fun e =>
          e.getAppFn.isConstOf ``Allocation.mk && e.getAppNumArgs ≥ 6 &&
          (let q := e.getAppArgs
           let n := q.size
           q[n-2]!.isConstOf ``Bool.false && !q[n-6]!.isFVar && !q[n-6]!.hasLooseBVars) | return true
      let q := e.getAppArgs
      let data := q[q.size-6]!
      let newTy ← withLocalDeclD `dead (← inferType data) fun d => do
        let e' := mkAppN e.getAppFn (q.set! (q.size-6) d)
        mkForallFVars #[d] (ty.replace fun x => if x == e then some e' else none)
      let g' ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
      g.assign (mkApp g' data)
      let (_, g') ← g'.mvarId!.intro `dead
      replaceMainGoal [g']
      return false
    if done then break
end MiniRust.VGTest.AV0060
