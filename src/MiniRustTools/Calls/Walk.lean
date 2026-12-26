import MiniRustTools.Calls.Basic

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
* `True`, and repeated facts without an accessible name. -/
def tidyVars (g : MVarId) : MetaM MVarId := g.withContext do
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
    let drop := ty.isConstOf ``True || (seen.contains ty && (← hidden h)) || (collectFVars {} ty).fvarSet.any (dead.contains ·) ||
      (match ty.eq? with | some (_, l, _) => l.isAppOf ``noOverlap | none => false) ||
      (match varBound? ty with
        | some (up, x, plus) => addrs.contains x && (if up then !plus && top.contains x else (plus || ty.isAppOf ``LE.le) && pos.contains x)
        | none => false)
    if drop then gone := gone.push h else seen := seen.insert ty
  let g ← g.tryClearMany gone
  g.tryClearMany dead.toArray

/-- Clear the facts about addresses of locals that the execution does not need (`tidyVars`). -/
elab "minirust_tidy" : tactic => liftMetaTactic1 fun g => tidyVars g

universe u in
/-- `a` is `b`, for a variable `a` that stands for the postcondition `b` of a run (`hidePost`). It is not an equation, so that
the executor, which rewrites with the hypotheses, does not put `b` back. -/
inductive PostIs {α : Sort u} (a : α) : α → Prop
  | refl : PostIs a a

/-- The position of the postcondition in `Reaches o R Q m`, `ReachesF o n R Q m` and `Leads o R Q m`. -/
def postIdx? (tgt : Expr) : Option Nat := do
  let tgt := tgt.consumeMData
  guard (tgt.isAppOf ``Reaches || tgt.isAppOf ``ReachesF || tgt.isAppOf ``Leads)
  guard (tgt.getAppNumArgs ≥ 4)
  return tgt.getAppNumArgs - 3

/-- A variable for the postcondition of the goal. A summary's postcondition names the memory at the end, with the bytes of
every allocation that changed; without this, `simp` visits it in every step. -/
def hidePost (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some i := postIdx? tgt | return g
  let tgt := tgt.consumeMData
  let post := tgt.getAppArgs[i]!
  if post.isFVar || post.hasExprMVar then return g
  let ty ← inferType post
  let u ← getLevel ty
  let newTy ← withLocalDeclD `post ty fun x => do
    withLocalDeclD `hpost (mkApp3 (mkConst ``PostIs [u]) ty post x) fun h =>
      mkForallFVars #[x, h] (mkAppN tgt.getAppFn (tgt.getAppArgs.set! i x))
  let ng ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
  g.assign (mkApp2 ng post (mkApp2 (mkConst ``PostIs.refl [u]) ty post))
  return (← ng.mvarId!.introNP 2).2

/-- Put the postcondition back (`hidePost`). -/
def showPost (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type.isAppOfArity ``PostIs 3 && d.type.appArg!.isFVar then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return gs[0].mvarId
  return g

/-- The part of a proof that `run` does from the goal `g`, as an auxiliary theorem over the local context whose further
hypotheses are the goals that `run` leaves, each closed over its own context. The rest of the proof starts from these closed
statements: the proof term of a long execution is then a row of theorems, each instantiated and checked by the kernel on
its own, instead of one term under the binders of all steps (whose instantiation at the end needed several GB), and the
metavariables of the part are dropped. The Boolean of a goal is passed on. A goal that cannot be closed (metavariables,
`let` hypotheses) is run in place. -/
def segment (g : MVarId) (run : MVarId → TacticM (List (MVarId × Bool))) : TacticM (List (MVarId × Bool)) := do
  let decls := fun (lctx : LocalContext) =>
    lctx.foldl (init := #[]) fun (acc : Array LocalDecl) d => if d.isImplementationDetail then acc else acc.push d
  let mctx0 ← getMCtx
  let (ty, ds) ← g.withContext do return (← instantiateMVars (← g.getType), decls (← getLCtx))
  let fvars := ds.map (·.toExpr)
  let closed ← g.withContext do instantiateMVars (← mkForallFVars fvars ty)
  if closed.hasMVar || ds.any (·.isLet) then return ← run g
  let top ← g.withContext do mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
  let gs ← (← run top.mvarId!).filterM fun (g', _) => return !(← g'.isAssigned)
  if gs.any (·.1 == top.mvarId!) then
    setMCtx mctx0
    return [(g, true)]
  -- the goals left, closed
  let left ← gs.mapM fun (g', b) => g'.withContext do
    let ds' := decls (← getLCtx)
    let c ← instantiateMVars (← mkForallFVars (ds'.map (·.toExpr)) (← instantiateMVars (← g'.getType)))
    return (g', b, c, ds'.map (·.toExpr), ds'.any (·.isLet), ← g'.getTag)
  if left.any fun (_, _, c, _, l, _) => c.hasMVar || l then
    g.assign top
    return gs
  let s ← saveState
  let aux? ← g.withContext do
    withLocalDeclsD (left.toArray.map fun (_, _, c, _, _, _) => (`left, fun _ => pure c)) fun hs => do
      for (g', _, _, xs, _, _) in left, h in hs do g'.assign (mkAppN h xs)
      let value ← instantiateMVars top
      if value.hasMVar then return none
      let value ← mkLambdaFVars (fvars ++ hs) value
      let type ← mkForallFVars (fvars ++ hs) ty
      if value.hasFVar || type.hasMVar then return none
      return some (← addSegmentTheorem type value)
  let some aux := aux? | do
    s.restore
    g.assign top
    return gs
  setMCtx mctx0
  let ms ← left.mapM fun (_, b, c, xs, _, tag) => do
    return (← mkFreshExprMVarAt {} {} c (kind := .syntheticOpaque) (userName := tag), xs.size, b)
  g.assign (mkAppN aux (fvars ++ (ms.map (·.1)).toArray))
  ms.mapM fun (m, n, b) => return ((← m.mvarId!.introNP n).2, b)

/-- `minirust_step` on every goal until its statement satisfies `stop`, each step followed by `minirust_tidy`, at most `k`
steps on a path. `true` for a goal where the execution stops, `false` for one after `k` steps. -/
partial def walkTo (stop : Expr → MetaM Bool) (k : Nat) (g : MVarId) : TacticM (List (MVarId × Bool)) := do
  if ← g.isAssigned then return []
  if ← g.withContext do stop (← instantiateMVars (← g.getType)) then return [(g, true)]
  if k = 0 then return [(g, false)]
  let s ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| minirust_step))
  catch _ =>
    s.restore
    return [(g, true)]
  let mut out := []
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    out := out ++ (← walkTo stop (k - 1) (← tidyVars g'))
  return out

/-- `walkTo` to the end, in segments of `k` steps (`segment`). -/
partial def walkSegments (stop : Expr → MetaM Bool) (k : Nat) (g : MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for (g', stopped) in ← segment g (walkTo stop k) do
    out := out ++ (← if stopped then pure [g'] else walkSegments stop k g')
  return out

/-- `walkSegments` with the postcondition hidden, and without info trees for the steps: they keep the goals of every step in
memory until the end of the proof. -/
def walk (stop : Expr → MetaM Bool) (g : MVarId) : TacticM (List MVarId) := do
  (← withEnableInfoTree false (walkSegments stop 16 (← hidePost g))).mapM fun g' => showPost g'

/-- `minirust_walk_to [f, …]`: `minirust_steps_to`, with `minirust_tidy` after every step. The function that is executed can
be one of `f, …`: the execution stops at the next call of one of them (`minirust_steps_to_rec`). -/
elab "minirust_walk_to " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let mut out := []
  for g in ← getGoals do
    let n ← g.withContext do countFrames stops (← instantiateMVars (← g.getType))
    out := out ++ (← walk (fun tgt => return (← countFrames stops tgt) > n) g)
  setGoals out

/-- `minirust_walk_to_top [f, …]`: `minirust_steps_to_top`, with `minirust_tidy` after every step: up to where one of `f, …` is the running
function (a loop whose body calls closures that call further functions). -/
elab "minirust_walk_to_top " "[" fs:ident,* "]" : tactic => do
  let stops ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let mut out := []
  for g in ← getGoals do out := out ++ (← walk (fun tgt => pure (topFrameIs stops tgt)) g)
  setGoals out

/-- `minirust_walk_to_block b s`: `minirust_steps_to_block`, with `minirust_tidy` after every step: at least one step, up to
statement `s` of block `b` of the running function. -/
elab "minirust_walk_to_block " b:num ppSpace s:num : tactic => do
  let g :: rest ← getGoals | throwError "minirust_walk_to_block: no goals"
  let some (f, b₀, s₀, depth) := topFramePos? (← instantiateMVars (← g.getType))
    | throwError "minirust_walk_to_block: no top frame with a literal position in the goal"
  let at_ : Expr → MetaM Bool := fun tgt => return topFramePos? tgt == some (f, b.getNat, s.getNat, depth)
  -- already there: one step first
  let start ← if b₀ == b.getNat && s₀ == s.getNat then walkTo (fun _ => return false) 1 g else pure [(g, false)]
  let mut gs : List MVarId := []
  for (g', _) in start do gs := gs ++ (← walk at_ g')
  for g' in gs do
    let tgt ← instantiateMVars (← g'.getType)
    unless ← at_ tgt do
      throwError "minirust_walk_to_block: the execution stops before block {b.getNat}, statement {s.getNat}:{indentD g'}"
  setGoals (gs ++ rest)

/-- `minirust_walk_at [f, …] h entering k`: `minirust_call_at` with a short context (`minirust_walk_to`). -/
macro "minirust_walk_at " "[" fs:ident,* "] " h:term " entering " k:num : tactic => `(tactic| (
  try simp only [soloMachine, ptrBytes] at ⊢
  minirust_walk_to [$fs,*]
  minirust_call' $h entering $k
  try simp only [soloMachine, ptrBytes] at ⊢
  minirust_tidy))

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
