import MiniRustLean.Proof.Compose

/-!
# Clearing what a call leaves behind

Every local gets an address `a_c…` with its facts (alignment, bounds, not in another allocation). After a call
whose summary hides the callee's memory, the addresses of the callee's arguments occur in these facts only, but the
executor still reads them in every step. The same holds for a local whose storage is dead. `minirust_tidy` clears
them, and the facts that occur twice.

`minirust_open` states where every function of the bundle is, also those that only the callees of a summarised call
use (the 38 functions of a `Box`'s drop glue, three hypotheses each). `minirust_only [f, …]` keeps those of the
functions `f` and of the functions that their bodies call.
-/

namespace MiniRust
open Lean Elab Tactic Meta

/-- Clear the facts about addresses of locals (`a_c…`) that the goal mentions nowhere but in dead allocations and in the
log of the last step's accesses, and repeated facts. -/
elab "minirust_tidy" : tactic => liftMetaTactic1 fun g => g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let live := tgt.replace fun e =>
    if (e.isAppOf ``Allocation.mk && e.getAppArgs.any (·.isConstOf ``Bool.false)) || e.isAppOf ``Access.mk then some (mkConst ``Unit)
    else none
  let used := (collectFVars {} live).fvarSet
  let mut dead : FVarIdSet := {}
  for d in ← getLCtx do
    if d.isImplementationDetail || used.contains d.fvarId then continue
    if d.type.isConstOf ``Int && d.userName.eraseMacroScopes.toString.startsWith "a_c" then dead := dead.insert d.fvarId
  let mut seen : Std.HashSet Expr := {}
  let mut gone : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || used.contains d.fvarId then continue
    unless ← isProp d.type do continue
    let ty ← instantiateMVars d.type
    if seen.contains ty || (collectFVars {} ty).fvarSet.any (dead.contains ·) then gone := gone.push d.fvarId
    else seen := seen.insert ty
  let g ← g.tryClearMany gone
  g.tryClearMany dead.toArray

/-- The function name `k` of a hypothesis `List.lookup k _ = some _` or `List.find? _ fp = some (k, _)`. -/
def fnFact? (ty : Expr) : Option Expr := do
  let (_, l, r) ← ty.eq?
  if l.isAppOf ``List.lookup then
    let args := l.getAppArgs
    guard (args.size ≥ 2)
    return args[args.size - 2]!
  guard (l.isAppOf ``List.find? && r.isAppOf ``some && r.appArg!.isAppOf ``Prod.mk)
  return r.appArg!.appFn!.appArg!

/-- `minirust_only [f, …]`: of the facts that say where the program's functions are, keep those of `f, …` (definitions
of a bundle, whose bodies are executed) and of the functions they call. -/
elab "minirust_only " "[" fs:ident,* "]" : tactic => do
  let mut used0 : NameSet := {}
  let mut roots0 : NameSet := {}
  for f in fs.getElems do
    let c ← realizeGlobalConstNoOverloadWithInfo f
    roots0 := roots0.insert c
    -- the function's own definition, and those of its blocks (`f.bb_i`)
    let mut todo := #[c]
    while h : todo.size > 0 do
      let d := todo[todo.size - 1]
      todo := todo.pop
      for u in (← getConstInfo d).value!.getUsedConstants do
        unless used0.contains u do
          used0 := used0.insert u
          if c.isPrefixOf u && (← getConstInfo u).hasValue then todo := todo.push u
  let (used, roots) := (used0, roots0)
  liftMetaTactic1 fun g => g.withContext do
    -- the names of the functions `f` themselves
    let mut keep := used
    for d in ← getLCtx do
      if let some (_, l, r) := (← instantiateMVars d.type).eq? then
        if l.isAppOf ``List.lookup && r.isAppOf ``some && roots.contains (r.appArg!.getAppFn.constName?.getD .anonymous) then
          if let some k := fnFact? (← instantiateMVars d.type) then
            if let some c := k.getAppFn.constName? then keep := keep.insert c
    let mut gone : Array FVarId := #[]
    let mut ptrs : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if let some k := fnFact? (← instantiateMVars d.type) then
        if let some c := k.getAppFn.constName? then
          unless keep.contains c do gone := gone.push d.fvarId
      if d.type.isAppOf ``ThinPointer then ptrs := ptrs.push d.fvarId
    let g ← g.tryClearMany gone
    g.tryClearMany ptrs

/-- The number of hypotheses by head symbol (to find out what a context is made of). -/
elab "minirust_ctx_stats" : tactic => withMainContext do
  let mut m : Std.HashMap String (Nat × String) := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let k := (if ← isProp ty then "P " else "D ") ++ toString (ty.getForallBody.getAppFn.constName?.getD `other)
      ++ (match ty.eq? with | some (_, l, _) => " " ++ toString (l.getAppFn.constName?.getD `var) | none => "")
      ++ (match ty.not? with | some e => " " ++ toString (e.getAppFn.constName?.getD `var) | none => "")
    let (n, s) := m.getD k (0, "")
    let s ← if n < 3 then (do return s ++ " ;; " ++ (((toString (← ppExpr ty)).take 90).toString)) else pure s
    m := m.insert k (n + 1, s)
  let l := m.toList.toArray.qsort (fun a b => a.2.1 > b.2.1)
  logInfo m!"{"\n".intercalate (l.toList.map fun (k, n, s) => s!"{n} {k}{s.replace "\n" " "}")}"

end MiniRust
