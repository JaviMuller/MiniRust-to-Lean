import Lean
import MiniRustLean.Proof.Exec
import MiniRustLean.Proof.Total
import MiniRustLean.Proof.SignedDecode
import MiniRustLean.Proof.SimpSet

/-!
# Tactics for stepping through a concrete program

* `minirust_gen_picks`: replace every oracle answer `o.pick k d hint pred` in the goal and the
  hypotheses by a fresh variable `a_k : Int`. The validity condition of the answer (a hypothesis
  produced by `minirust_exec`) is generalised with it, so nothing is lost: the oracle is
  arbitrary anyway. This keeps the machine state small. Without it, every `pick` mentions the
  memory, which mentions the earlier answers, which mention the earlier memories, and the terms
  grow exponentially (as trees; `simp` does not preserve sharing).
* `minirust_step`: one `Machine.step` of a `Leads` goal: `Leads.step`, symbolic execution of the
  step, then `minirust_gen_picks`.
* `minirust_init`: the same for `Machine.init` in a `partialCorrect_of_init` goal.

The abstraction is done with `Expr.replace` (cached by pointer) rather than `generalize`
(`kabstract` traverses terms as trees).
-/

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- An oracle answer `Oracle.pick o k d hint pred` without loose bound variables. -/
def isPick (e : Expr) : Bool :=
  e.isAppOfArity ``MiniRust.Oracle.pick 5 && !e.hasLooseBVars

/-- An oracle answer in `e` whose arguments contain no other oracle answer. (`Expr.find?` is
native code with a cache of visited subterms: a search per level of nesting is cheaper than one
traversal written in Lean, which runs interpreted in a proof file: measured 2026-12-05.) -/
partial def innermostPick (e : Expr) : Option Expr := do
  let p ← e.find? isPick
  for a in p.getAppArgs do
    if let some q := innermostPick a then return q
  return p

/-- A choice index `base + n₁ + n₂ + …` (numerals `nᵢ`): its base and the sum of the numerals. -/
partial def splitOffset (k : Expr) : Expr × Nat :=
  match k.nat? <|> k.rawNatLit? with
  | some n => (mkNatLit 0, n)
  | none =>
    if k.isAppOfArity ``HAdd.hAdd 6 then
      match k.appArg!.nat? <|> k.appArg!.rawNatLit? with
      | some n => let (b, m) := splitOffset k.appFn!.appArg!; (b, m + n)
      | none => (k, 0)
    else (k, 0)

/-- The name `a_k` for the answer to the `k`-th pick; `a_c_n` for the pick at `c + n` when the
choice counter is a variable `c` (in a summary or a loop invariant). -/
def pickName (p : Expr) : MetaM Name := do
  let k ← instantiateMVars p.getAppArgs[1]!
  let (base, n) := splitOffset k
  if base.nat? == some 0 || base.rawNatLit? == some 0 then return Name.mkSimple s!"a_{n}"
  if base.isFVar then
    let b := (← base.fvarId!.getDecl).userName.eraseMacroScopes
    return Name.mkSimple s!"a_{b}_{n}"
  return `a

/-- Generalise one innermost oracle answer; `none` if there is none. -/
def genOnePick (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let hyps ← (← getLCtx).getFVarIds.filterM fun h => return !(← h.getDecl).isImplementationDetail
  let mut found := innermostPick tgt
  if found.isNone then
    for h in hyps do
      if let some p := innermostPick (← instantiateMVars (← h.getType)) then
        found := some p
        break
  let some p := found | return none
  let deps ← hyps.filterM fun h => return ((← instantiateMVars (← h.getType)).find? (· == p)).isSome
  let name ← pickName p
  let depDecls ← deps.mapM (·.getDecl)
  if ← depDecls.allM fun d => return !d.isLet && (← isProp d.type) then
    -- Fast path: the hypotheses that mention `p` are propositions, so nothing in the context
    -- depends on them. The new goal `∀ x, T₁[x] → … → Tₙ[x] → tgt[x]` lives in the context
    -- without them, and is applied to `p` and their proofs. (`revert` would check every later
    -- hypothesis for dependencies, a traversal of each one per answer: with the memory terms of
    -- `noOverlap` facts, most of the time of `Machine.init` in a program with many functions.)
    let lctx := deps.foldl (fun l h => l.erase h) (← getLCtx)
    let newType ← withLocalDeclD name (mkConst ``Int) fun x => do
      let r (e : Expr) : Expr := e.replace fun e => if e == p then some x else none
      let t' := r tgt
      let types ← depDecls.mapM fun d => return r (← instantiateMVars d.type)
      if (t'.find? (· == p)).isSome || types.any (fun ty => (ty.find? (· == p)).isSome) ||
          !(t'.containsFVar x.fvarId! || types.any (·.containsFVar x.fvarId!)) then
        throwError "minirust_gen_picks: could not abstract the oracle answer{indentExpr p}"
      withLocalDeclsDND (depDecls.zipWith (fun d ty => (d.userName, ty)) types) fun hs =>
        mkForallFVars (#[x] ++ hs) t'
    let ng ← mkFreshExprMVarAt lctx (← getLocalInstances) newType .syntheticOpaque (← g.getTag)
    g.assign (mkAppN ng (#[p] ++ deps.map mkFVar))
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'
  let (_, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let newType ← withLocalDeclD name (mkConst ``Int) fun x => do
      let t' := t.replace fun e => if e == p then some x else none
      if (t'.find? (· == p)).isSome || !(t'.containsFVar x.fvarId!) then
        throwError "minirust_gen_picks: could not abstract the oracle answer{indentExpr p}"
      mkForallFVars #[x] t'
    let ng ← mkFreshExprSyntheticOpaqueMVar newType (← g.getTag)
    g.assign (mkApp ng p)
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'

/-- Generalise every oracle answer, innermost first. With `minirust.profileSteps`, the time of
each one goes to `MINIRUST_PROFILE_FILE` (`MiniRust.Simprocs.profileAppend`). -/
def genPicks (g : MVarId) (fuel : Nat := 10000) : MetaM MVarId := do
  match fuel with
  | 0 => throwError "minirust_gen_picks: too many oracle answers"
  | fuel + 1 =>
    let t0 ← IO.monoNanosNow
    let r ← genOnePick g
    if (← getOptions).getBool `weak.minirust.profileSteps || (← getOptions).getBool `minirust.profileSteps then
      if let some g' := r then
        let n ← g'.withContext do return (← getLCtx).getFVarIds.size
        MiniRust.Simprocs.profileAppend
          s!"MINIRUST_GENPICK {((← IO.monoNanosNow) - t0) / 1000000} ms, {n} locals"
    match r with
    | some g' => genPicks g' fuel
    | none => return g

/-- Replace every oracle answer `o.pick k …` by a fresh variable `a_k`. -/
elab "minirust_gen_picks" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← genPicks g]

/-- Clear every hypothesis `x = e` in which `e` contains `x`: as a `simp` lemma (the symbolic
executor passes the hypotheses with `*`) it would rewrite forever. -/
elab "minirust_clear_loops" : tactic => withMainContext do
  let mut g ← getMainGoal
  for h in (← getLCtx).getFVarIds do
    let decl ← h.getDecl
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    if (rhs.find? (· == lhs)).isSome then
      try g ← g.clear h catch _ => pure ()
  replaceMainGoal [g]

/-- `intro` only when the goal is syntactically a `∀`/`→` (plain `intro` unfolds definitions
such as `Exec`, whose body is a `∀`). Fails otherwise. Metadata around the binder is ignored:
`simp` can return the goal as `mdata (∀ …)`, which `Expr.isForall` alone does not recognise (the
symptom: a step that allocates two locals at once leaves `a = 0 → 1 ≤ a' → …` un-introduced,
and the next `minirust_step` fails). -/
elab "minirust_intro1" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.consumeMData.isForall do throwError "minirust_intro1: not a ∀"
  let (_, g) ← (← getMainGoal).intro1
  replaceMainGoal [g]

/-- Log the CPU time of every symbolic-execution `simp` call (`minirust_exec`), with the size
of the goal, as `MINIRUST_EXEC <ms> ms, goal <n> nodes` (step 4.0 benchmarks). -/
register_option minirust.profileSteps : Bool := {
  defValue := false
  descr := "log the time of every minirust_exec simp call"
}

/-- Run `simp?` instead of `simp` in `minirust_exec`, so that the lemmas each step uses are
reported (step 4.1, collecting the curated simp set). -/
register_option minirust.collectSimp : Bool := {
  defValue := false
  descr := "use simp? in minirust_exec and report the lemmas used"
}

/-- Use the default simp set (`minirust_simp_full`) instead of the curated `minirust_simps`
(`minirust_simp`): a fallback while the curated set misses a lemma. -/
register_option minirust.fullSimp : Bool := {
  defValue := false
  descr := "use the whole default simp set in minirust_exec (slow; fallback)"
}

/-- Report the error of `minirust_run k then tac`'s `tac` on every goal where it fails (the goal
is then left as the steps left it, and the error is otherwise lost). -/
register_option minirust.showFinErrors : Bool := {
  defValue := false
  descr := "report the error of minirust_run's closing tactic where it fails"
}

/-- The number of distinct subterms of an expression (a measure of goal size). -/
def dagSize (e : Expr) : Nat :=
  let rec go (e : Expr) (seen : Std.HashSet Expr) (fuel : Nat) : Std.HashSet Expr :=
    match fuel with
    | 0 => seen
    | fuel + 1 =>
      if seen.contains e then seen else
      let seen := seen.insert e
      match e with
      | .app f a => go a (go f seen fuel) fuel
      | .lam _ t b _ | .forallE _ t b _ => go b (go t seen fuel) fuel
      | .letE _ t v b _ => go b (go v (go t seen fuel) fuel) fuel
      | .mdata _ b | .proj _ _ b => go b seen fuel
      | _ => seen
  (go e {} 100000).size

/-- The elements of a list literal (after `whnfD`), for profiling output. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then return #[e.getArg! 1] ++ (← listElems (e.getArg! 2))
  else return #[]

/-- The constructor name of `e` after `whnfD`, without the namespace. -/
def ctorName (e : Expr) : MetaM String := do
  let e ← whnfD e
  return match e.getAppFn.constName? with
    | some n => n.componentsRev.head!.toString
    | none => "?"

/-- What the current step executes (statement kind, with the right-hand side of an assignment, or
terminator kind), read from `stepBody f b _` in the goal: for `minirust.profileSteps`. -/
def describeStep (goal : Expr) : MetaM String := do
  -- `@stepBody M inst f b prev`
  let some e := goal.find? (·.isAppOfArity ``MiniRust.stepBody 5) | return "? (no stepBody)"
  let f := e.getArg! 2
  let b := e.getArg! 3
  let i ← whnfD (mkApp3 (mkConst ``MiniRust.StackFrame.next_stmt) (e.getArg! 0) (e.getArg! 1) f)
  let some i ← Meta.evalNat i | return s!"? (next_stmt {i})"
  let stmts ← listElems (mkApp (mkConst ``MiniRust.BasicBlock.statements) b)
  if h : i < stmts.size then
    let st ← whnfD stmts[i]
    let k ← ctorName st
    if k == "Assign" then return s!"Assign {← ctorName (st.getArg! 1)}" else return k
  else
    let t ← whnfD (mkApp (mkConst ``MiniRust.BasicBlock.terminator) b)
    let k ← ctorName t
    if k == "Intrinsic" then return s!"Intrinsic {← ctorName (t.getArg! 0)}" else return k

/-- The condition of an `if` (`ite`/`dite`) in `e` that is closed (no bound variables, no
metavariables) and not decided by a hypothesis (`c`, `¬c` among `known`), first in pre-order. -/
def dataIteCond? (e : Expr) (known : Array Expr) : Option Expr :=
  let isCand (s : Expr) : Bool :=
    (s.isAppOfArity ``ite 5 || s.isAppOfArity ``dite 5) &&
      let c := s.getArg! 1
      !c.hasLooseBVars && !c.hasMVar && !known.contains c && !known.contains (mkNot c)
  (e.find? isCand).map (·.getArg! 1)

/-- The resident memory of this process in MB (`/proc/self/statm`, 4 KiB pages; 0 where
unavailable): for `minirust.profileSteps`, to find the steps whose terms blow up. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    match (s.splitOn " ")[1]? with
    | some pages => return pages.toNat! * 4096 / 1048576
    | none => return 0
  catch _ => return 0

/-- Symbolic execution of the goal (`minirust_simp`), with the goal's hypotheses available to
the `omega`-backed simprocs (`MiniRust.Simprocs.omegaFacts`). -/
elab "minirust_exec" : tactic => withMainContext do
  let hyps ← getLocalHyps
  let opts ← getOptions
  let profile := minirust.profileSteps.get opts
  let size ← if profile then pure (dagSize (← instantiateMVars (← getMainTarget))) else pure 0
  let t0 ← IO.monoNanosNow
  -- A machine with one enabled thread: do the fixed part of `Machine.step` with the lemma proved
  -- once (`step_run'_single`, plan step 4.2) instead of unfolding it. Its side conditions hold by
  -- `rfl` on a concrete machine; otherwise the rewrite fails and the goal is left as it was.
  try evalTactic (← `(tactic| rw [MiniRust.step_run'_single _ _ _ _ _ _ rfl rfl rfl rfl rfl]))
  catch _ => pure ()
  -- The step's statement or terminator (before the lemmas below rewrite it): for the profile,
  -- and to try only the lemma that fits.
  let desc ← try describeStep (← instantiateMVars (← getMainTarget))
    catch e => pure s!"? ({(← e.toMessageData.toString).take 120})"
  -- Statements whose cost is in their lookups (`StorageLive`, `StorageDead`): the lemma of
  -- `Proof/Step.lean` for the statement, if its side conditions hold by `rfl`; any other
  -- statement: `stepBody_stmt`; a terminator: `stepBody_terminator`. Otherwise (not a
  -- single-threaded step) nothing changes and `simp` unfolds `Machine.step`. Only the fitting
  -- lemmas are tried: each failed `rw` elaborated its lemma and tried its `rfl` side conditions
  -- against the program (~0.1 s per step).
  let stmtKinds := ["Assign", "PlaceMention", "SetDiscriminant", "Validate", "Deinit"]
  let tac ← if desc == "StorageLive" then `(tactic| (dsimp only; first
      | rw [MiniRust.stepBody_storageLive_fresh (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hdead := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_storageLive_live (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hlive := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_stmt (hs := rfl)]))
    else if desc == "StorageDead" then `(tactic| (dsimp only; first
      | rw [MiniRust.stepBody_storageDead_live (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hlive := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_storageDead_dead (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hdead := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_stmt (hs := rfl)]))
    else if stmtKinds.any (desc.startsWith ·) then
      `(tactic| (dsimp only; rw [MiniRust.stepBody_stmt (hs := rfl)]))
    else if !desc.startsWith "?" then
      `(tactic| (dsimp only; rw [MiniRust.stepBody_terminator (hend := rfl)]))
    else `(tactic| (dsimp only; first
      | rw [MiniRust.stepBody_storageLive_fresh (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hdead := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_storageLive_live (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hlive := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_storageDead_live (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hlive := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_storageDead_dead (hth := rfl) (hst := rfl) (hact := rfl) (hs := rfl)
          (hdead := rfl) (hty := rfl) (hl := rfl)]
      | rw [MiniRust.stepBody_stmt (hs := rfl)]
      | rw [MiniRust.stepBody_terminator (hend := rfl)]))
  try evalTactic tac
  catch _ => pure ()
  if profile then
    MiniRust.Simprocs.profileAppend s!"MINIRUST_EXEC_START goal {size} nodes, rss {← residentMB} MB, \
      step {desc}, {hyps.size} hypotheses, {((← IO.monoNanosNow) - t0) / 1000000} ms before simp"
  -- The `omega` facts and cache of this step (per thread: `ThreadRef`).
  do
    let t0 ← IO.monoNanosNow
    MiniRust.Simprocs.omegaFacts.set (hyps.map (·.fvarId!))
    MiniRust.Simprocs.omegaCache.set {}
    MiniRust.Simprocs.omegaStats.set (0, 0, 0, 0)
    try
      if minirust.collectSimp.get opts then evalTactic (← `(tactic| minirust_simp?))
      else if minirust.fullSimp.get opts then evalTactic (← `(tactic| minirust_simp_full))
      else
        -- the hypotheses as rewrite rules, except the comparisons the `omega` simprocs decide
        let kept ← hyps.filterM fun h => do
          let ty ← instantiateMVars (← inferType h)
          return (← isProp ty) && !MiniRust.Simprocs.isArithComparison ty
        let hs ← kept.mapM fun h => Term.exprToSyntax h
        evalTactic (← `(tactic| minirust_simp_hyps [$hs,*]))
    finally
      MiniRust.Simprocs.omegaFacts.set #[]
      MiniRust.Simprocs.omegaCache.set {}
    if profile then
      let (c, ok, h, t) ← MiniRust.Simprocs.omegaStats.get
      let rss ← residentMB
      let line := s!"MINIRUST_EXEC {((← IO.monoNanosNow) - t0) / 1000000} ms, goal {size} nodes, rss {rss} MB, step {desc}, omega {c} calls ({ok} proved, {h} cached) {t / 1000000} ms"
      logInfo line
      MiniRust.Simprocs.profileAppend line

/-- Whether symbolic execution of a step is stuck: the goal still contains interpreter code
(`MachineM.run'`/`MachineM.bindK`). -/
def isStuck (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isConstOf ``MachineM.run' || e.isConstOf ``MachineM.bindK).isSome

/-- Whether the machine of a `Leads`/`Reaches` goal runs a frame whose function is not known: the
goal contains `cf.func` for a variable `cf`, which happens only when the top frame is
`{ cf with … }` (a summary's caller `cf`, after the callee returned; a caller frame that is not
running appears whole, `… :: cf :: callers`). No step of it can be executed symbolically, so
`minirust_step` fails at once instead of simplifying the goal. -/
def topFrameAbstract (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isAppOfArity ``StackFrame.func 3 && (e.getArg! 2).isFVar).isSome

/-- `minirust_exec` on `g`, and when that leaves the step stuck on control flow that depends on
symbolic data: go back to the goal before the step, split cases on the condition of an `if` in
the stuck goal (`dataIteCond?`, e.g. a stored comparison `Init (if b ≤ a then 1 else 0)` that a
`Switch` reads back), and execute the step again in both cases, where `simp` resolves the `if`
with the hypothesis `c` or `¬c`. Going back is cheaper than simplifying the stuck goal again: it
contains the code of every alternative the step could not choose between. -/
partial def execSplitCore (g : MVarId) (depth : Nat) : TacticM (List MVarId) := do
  setGoals [g]
  let s ← saveState
  let splitOn (c : Expr) : TacticM (List MVarId) := do
    let (pos, neg) ← g.byCases c `hdata
    let mut out := []
    for b in [pos.mvarId, neg.mvarId] do
      setGoals [b]
      -- resolve the `if`s in the machine state first, so that the step lemmas apply (`rfl`)
      try evalTactic (← `(tactic| simp (config := { decide := true }) only [$(mkIdent `hdata):ident,
          minirust_simps, ↓reduceIte, ↓reduceDIte, UInt8.reduceToNat, UInt8.reduceOfNat,
          Nat.cast_ofNat, Int.reduceToNat, Int.reduceEq, Int.reduceNe, Nat.reduceEqDiff]))
      catch _ => pure ()
      for b' in ← getGoals do
        out := out ++ (← execSplitCore b' (depth - 1))
    return out
  if depth > 0 then
    -- Stuck before starting: the fixed part of the step (`step_run'_single`) does not apply
    -- because the threads' control state (e.g. the next block after a `Switch` on a symbolic
    -- condition) contains an `if`. Split on it right away instead of running the generic step.
    let fast ← try
        Term.withoutErrToSorry <| evalTactic
          (← `(tactic| rw [MiniRust.step_run'_single _ _ _ _ _ _ rfl rfl rfl rfl rfl]))
        pure true
      catch _ => pure false
    s.restore
    unless fast do
      let tgt ← instantiateMVars (← g.getType)
      let known ← g.withContext do
        (← getLocalHyps).mapM fun h => do instantiateMVars (← inferType h)
      -- `@Machine.mk M inst prog mem intptrcast threads …`
      let threads := (tgt.find? (·.isAppOf ``Machine.mk)).map (·.getArg! 5)
      if let some c := threads.bind (dataIteCond? · known) then
        return ← splitOn c
  evalTactic (← `(tactic| minirust_exec))
  let after ← getGoals
  if depth == 0 then return after
  let mut cond : Option Expr := none
  for g' in after do
    if cond.isSome then break
    let tgt ← instantiateMVars (← g'.getType)
    if isStuck tgt then
      let known ← g'.withContext do
        (← getLocalHyps).mapM fun h => do instantiateMVars (← inferType h)
      cond := dataIteCond? tgt known
  let some c := cond | return after
  -- the condition must make sense before the step (it is built from the step's inputs)
  unless (← g.withContext do try Meta.check c; pure true catch _ => pure false) do return after
  s.restore
  splitOn c

/-- `minirust_exec`, and when that leaves the step stuck on control flow that depends on
symbolic data: split cases on the condition and execute the step in both cases
(`execSplitCore`). Works on the main goal; the other goals are kept. -/
def execSplit (depth : Nat) : TacticM Unit := do
  let g :: rest ← getGoals | throwError "minirust_exec_split: no goals"
  let gs ← execSplitCore g depth
  setGoals (gs ++ rest)

/-- `minirust_exec`, except on a machine whose running frame is a variable (`topFrameAbstract`: a
summary's caller after the callee returned), where it does nothing: there is no step to simplify,
and simplifying the goal again only costs time (with thousands of hypotheses, a lot of it).
`minirust_return` simplifies the exit itself. -/
elab "minirust_exec_running" : tactic => withMainContext do
  unless topFrameAbstract (← instantiateMVars (← getMainTarget)) do
    evalTactic (← `(tactic| minirust_exec))

/-- `minirust_exec` with case splits on symbolic data when a step is stuck (`execSplit`). -/
elab "minirust_exec_split" : tactic => execSplit 8

/-- Close the goal when a small hypothesis that is not an arithmetic comparison simplifies to
`False` with `minirust_simps` and the default simp set (e.g. `(some v).isNone = true`: a case split made while a value
was symbolic, before the step computed it). `omega` covers the arithmetic ones; hypotheses larger
than `maxSize` subterms (the address facts over whole allocation lists) are skipped. Fails if
there is none. With `only`, only those hypotheses are tried. -/
def contra (maxSize : Nat := 64) (only : Option (Std.HashSet FVarId) := none) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some ext ← getSimpExtension? `minirust_simps | throwError "minirust_contra: no simp set"
  -- the hypotheses are small, so the whole default simp set is affordable here
  let ctx ← Simp.mkContext (config := { decide := true })
    (simpTheorems := #[← ext.getTheorems, ← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let simprocs ← Simp.getSimprocs
  for h in ← getLocalHyps do
    let ty ← instantiateMVars (← inferType h)
    unless ← isProp ty do continue
    if let some hs := only then
      unless hs.contains h.fvarId! do continue
    if MiniRust.Simprocs.isArithComparison ty || dagSize ty > maxSize then continue
    let (r, _) ← Meta.simp ty ctx (simprocs := #[simprocs])
    if r.expr.isFalse then
      let pf ← mkEqMP (← r.getProof) h
      g.assign (← mkFalseElim (← g.getType) pf)
      replaceMainGoal []
      return
  throwError "minirust_contra: no hypothesis simplifies to False"

/-- `contra` as a tactic. -/
elab "minirust_contra" : tactic => contra

end MiniRust.Tactic

namespace MiniRust

/-- Tidy the hypotheses about oracle answers: clear the self-referential equations
(`minirust_clear_loops`). Bounds facts `x = x % m` never get here: `eq_emod_self_iff` turns them
into linear bounds during symbolic execution. -/
macro "minirust_clean" : tactic => `(tactic| minirust_clear_loops)

/-- `minirust_branches` without trying to close the goals (`minirust_close`). -/
macro "minirust_branches_open" : tactic =>
  `(tactic| (all_goals (repeat (first | minirust_intro1 | refine ⟨?_, ?_⟩));
             all_goals (minirust_gen_picks; minirust_clean; try minirust_exec_running)))

/-- Close an impossible goal: by `omega` or `minirust_contra` from the hypotheses (also after
introducing the target's binders, if it has any: without, `exfalso; omega` is what the first
`omega` already tried); otherwise leave it as it is. -/
macro "minirust_close" : tactic =>
  `(tactic| try (first | omega | minirust_contra |
    (minirust_intro1; (repeat minirust_intro1); exfalso; omega)))

/-- After `minirust_exec`: split the `if` tree of a step into one goal per branch, with the
branch conditions as hypotheses; generalise oracle answers; then simplify every branch again
with its hypotheses, which closes the impossible ones (e.g. a misaligned freshly allocated
local, when the allocation's validity condition says it is aligned), with `omega` or
`minirust_contra`. -/
macro "minirust_branches" : tactic =>
  `(tactic| (minirust_branches_open; all_goals minirust_close))

/-- Symbolically execute `Machine.init` in a `partialCorrect_of_init` goal and move to the
`Leads` goal of the initial machine (straight-line form, `Exec.of_leads_false`). Branches like a
step (`minirust_branches`): storing a global with alignment > 1 tests that its address is
aligned, and the impossible branch is closed by the address's validity facts. -/
macro "minirust_init" : tactic =>
  `(tactic| (minirust_exec; minirust_branches;
             refine Exec.of_leads_false ?_; intro m hm; subst hm))

/-- `Machine.init` without committing to straight-line code: leaves `Exec o (· = m) Q` for the
initial machine (continue with `minirust_xstep`, then a loop invariant). -/
macro "minirust_init_exec" : tactic =>
  `(tactic| (minirust_exec; minirust_branches))

/-- Symbolically execute `Machine.init` in a `totalCorrect_of_init` / `TotallyCorrect.of_init`
goal: leaves `Ends o Q m` (`Reaches` without a target) for the initial machine, which
`minirust_step` / `minirust_run` then execute (`Reaches.step`) to the end of the run. -/
macro "minirust_init_total" : tactic =>
  `(tactic| (minirust_exec; minirust_branches))

/-- Fix the floor of a `Reaches` (or `Ends`) goal to its machine's depth, computed by
`minirust_depth` (`Reaches.of_depth`): the goal becomes `ReachesF o d I Q m` with `d` a small
term such as `callers.length + 1 + 1`, not the whole machine. -/
macro "minirust_floor" : tactic => `(tactic| (
    refine Reaches.of_depth (d := ?d) ?hd ?_
    case hd => first | ((simp only [minirust_depth]) <;> exact rfl) | exact rfl))

/-- The floor side goal `d ≤ Entry.depth m` of a step (`Reaches.step`) or a call
(`Reaches.call`): the machine's depth from its thread list, then `omega`. -/
macro "minirust_depth_le" : tactic => `(tactic| (
    first | exact Nat.le_refl _ | (simp only [minirust_depth]; omega)))

/-- `minirust_inv_depth Inv`: the floor hypothesis `∀ x m, Inv … x m → d ≤ Entry.depth m` of a
loop rule (`Reaches.cycleEx`), for an invariant `Inv` that fixes the machine
(`… ∧ m = soloMachine … stack …`, under existentials): unfold it, take it apart, substitute the
machine and compute its depth. -/
macro "minirust_inv_depth " inv:ident : tactic => `(tactic| (
    intro _ _ hm
    unfold $inv:ident at hm
    repeat (obtain ⟨_, hm⟩ := hm)
    subst_vars
    simp only [minirust_depth]
    omega))

/-- One `Machine.step` of an `Exec o (· = m) Q` goal (`Exec.step`). -/
macro "minirust_xstep" : tactic =>
  `(tactic| (refine Exec.step ?_; minirust_exec_split; minirust_branches))

end MiniRust

namespace MiniRust

end MiniRust

namespace MiniRust.Tactic
open Lean Meta Elab Tactic

/-- Heartbeats (thousands, as `maxHeartbeats`) for `closeNew`'s `omega`: closing a goal there
is optional, so a problem that is not decided within this budget counts as not closed. Without a
budget, a case split of `omega` over the facts connected to a step's new hypotheses (in Kadane's
loop, the bytes of the loaded `i64`, by `%` and `/`) ran until the memory limit. -/
def closeNewOmegaBudget : Nat := 200000

/-- `x` with a budget of `n` thousand heartbeats of its own; `none` if it runs out. -/
def withHeartbeatBudget {α : Type} (n : Nat) (x : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx
    (some <$> withCurrHeartbeats
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) x))
    fun e => if e.isRuntime then pure none else throw e

/-- Try to close a `Leads` goal `g` whose hypotheses `new` were added by the last step, the
others having been tried when they were added (`minirust_step`). A contradiction then involves a
new hypothesis: `omega` gets the new hypotheses and the hypotheses connected to them through
shared atoms (`omegaAtoms`; closure as in `omegaFactsFor`: a set of linear facts with no
solution has a subset without solution whose facts are connected through shared atoms, and a
subset of the old hypotheses alone has a solution, or it would have been found), restated over
`Int`/`Nat` (`unfoldNumAbbrevs`); `minirust_contra` simplifies the new hypotheses only (on the
old ones `simp` gives what it gave before). Whether `g` was closed. -/
def closeNew (g : MVarId) (new : Array FVarId) : TacticM Bool := g.withContext do
  let mut cands : Array (FVarId × Std.HashSet Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    cands := cands.push (d.fvarId, MiniRust.Simprocs.omegaAtoms ty)
  let newSet := new.foldl (init := ({} : Std.HashSet FVarId)) (·.insert ·)
  let mut taken := newSet
  let mut seen : Std.HashSet Expr := {}
  for (h, as) in cands do
    if newSet.contains h then
      for a in as.toList do seen := seen.insert a
  let mut changed := true
  while changed do
    changed := false
    for (h, as) in cands do
      if taken.contains h then continue
      if as.toList.any seen.contains then
        taken := taken.insert h
        for a in as.toList do seen := seen.insert a
        changed := true
  let facts ← cands.filterMapM fun (h, _) => do
    unless taken.contains h do return none
    let ty ← instantiateMVars (← inferType (mkFVar h))
    let ty' := MiniRust.Simprocs.unfoldNumAbbrevs ty
    if ty' == ty then return some (mkFVar h) else return some (← mkExpectedTypeHint (mkFVar h) ty')
  let s ← saveState
  try
    let f ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    let some () ← withHeartbeatBudget closeNewOmegaBudget
        (Lean.Elab.Tactic.Omega.omega facts.toList f.mvarId!)
      | throwError "closeNew: omega out of budget"
    -- as the `omega` tactic does: hide the proof in a theorem (with `let`s of `omega` unfolded)
    let pf ← mkAuxTheorem (mkConst ``False) (← instantiateMVars f) (zetaDelta := true)
    g.assign (← mkFalseElim (← g.getType) pf)
    return true
  catch _ => s.restore
  try
    setGoals [g]
    contra (only := some newSet)
    return true
  catch _ =>
    s.restore
    return false

/-- A prediction of the oracle, `Oracle.predict o k count` with a numeral `count` and no loose
bound variables (libspecr `predict`, `int2ptr`). -/
def findPrediction? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``MiniRust.Oracle.predict 3 && !s.hasLooseBVars &&
    (s.getArg! 2).nat?.isSome

/-- Split a goal stuck on a prediction `o.predict k count` (the step reads the candidate at the
predicted index): one case per candidate, `hpred : o.predict k count = j` for `j < count`, and one
for an index out of range (`hpred : o.predict k count = i + count`, where the step ends with
`noBehavior`); then finish the step in each case (`minirust_exec`, `minirust_branches_open`). -/
def predictSplit (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some pred := findPrediction? tgt | return [g]
  let some count := (pred.getArg! 2).nat? | return [g]
  let (fvars, g) ← g.generalize #[{ expr := pred, xName? := `i, hName? := `hpred }]
  -- `count` times `cases` on the index: `0`, `1`, …, `count - 1`, and `i + count`
  let mut todo := [g]
  let mut done := #[]
  let mut idx := fvars[0]!
  for _ in [0:count] do
    let gcur :: _ := todo | break
    let subs ← gcur.cases idx
    let some zero := subs[0]? | throwError "predictSplit: no zero case"
    let some succ := subs[1]? | throwError "predictSplit: no successor case"
    done := done.push zero.mvarId
    todo := [succ.mvarId]
    let some f := succ.fields[0]? | throwError "predictSplit: no predecessor"
    idx := f.fvarId!
  done := done ++ todo.toArray
  let mut out := []
  for g' in done do
    setGoals [g']
    try evalTactic (← `(tactic| simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, Nat.add_one]))
    catch _ => pure ()
    evalTactic (← `(tactic| (minirust_exec; minirust_branches_open)))
    out := out ++ (← getGoals)
  return out

/-- One `Machine.step` of a `Leads` goal (`Leads.step`, `minirust_exec_split`,
`minirust_branches`). Closes the goal when the step ends the run. An impossible branch left by
the step is closed from the hypotheses (`minirust_close`); for a goal that is still a `Leads`
goal, only around the hypotheses the step added (`closeNew`), and not at all if it added none:
its target gives `omega` and `minirust_contra` nothing, and the older hypotheses were tried when
they were added. On long runs the attempts over all hypotheses (the allocations' address facts)
cost more than the step's `simp`. Fails, leaving the goal as it was, when symbolic execution
cannot finish the step (the step's code is left in the goal), e.g. a return into a caller whose
frame is a variable at the end of a function summary (`Proof/Call.lean`), so that
`repeat' minirust_step` stops there. -/
elab "minirust_step" : tactic => do
  let g :: rest ← getGoals | throwError "minirust_step: no goals"
  if topFrameAbstract (← instantiateMVars (← g.getType)) then
    throwError "minirust_step: the running frame is a variable (a summary's caller)"
  let before ← g.withContext do
    return (← getLCtx).foldl (init := ({} : Std.HashSet FVarId)) fun s d => s.insert d.fvarId
  setGoals [g]
  let s ← saveState
  -- `Leads` (partial correctness) or `Reaches` (total, `Proof/Total.lean`): the same step.
  let tgt0 := (← instantiateMVars (← g.getType)).consumeMData
  if tgt0.isAppOf ``Reaches || tgt0.isAppOf ``Ends then
    evalTactic (← `(tactic| minirust_floor))
  if tgt0.isAppOf ``Reaches || tgt0.isAppOf ``Ends || tgt0.isAppOf ``ReachesF
      || tgt0.isAppOf ``EndsF then
    evalTactic (← `(tactic| refine Reaches.step ?_ ?_))
    evalTactic (← `(tactic| minirust_depth_le))
    evalTactic (← `(tactic| (minirust_exec_split; minirust_branches_open)))
  else
    evalTactic (← `(tactic| (refine Leads.step ?_; minirust_exec_split; minirust_branches_open)))
  -- A step stuck on a prediction of `int2ptr`: one case per candidate (and one out of range).
  let mut afterPredict := #[]
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    let tgt ← instantiateMVars (← g'.getType)
    if isStuck tgt && (findPrediction? tgt).isSome then
      afterPredict := afterPredict ++ (← predictSplit g')
    else afterPredict := afterPredict.push g'
  setGoals afterPredict.toList
  -- A step that symbolic execution cannot finish (e.g. into a caller whose frame is a variable,
  -- after a summarised callee returned) fails, so that `repeat minirust_step` stops before it.
  for g' in ← getGoals do
    unless ← g'.isAssigned do
      if isStuck (← instantiateMVars (← g'.getType)) then
        s.restore
        throwError "minirust_step: symbolic execution of the step is stuck"
  let mut out := #[]
  for g' in ← getGoals do
    if ← g'.isAssigned then continue
    let tgt ← instantiateMVars (← g'.getType)
    if tgt.consumeMData.isAppOf ``Leads || tgt.consumeMData.isAppOf ``Reaches
        || tgt.consumeMData.isAppOf ``Ends || tgt.consumeMData.isAppOf ``ReachesF
        || tgt.consumeMData.isAppOf ``EndsF then
      let new ← g'.withContext do
        (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail || before.contains d.fvarId then return acc
          if ← isProp d.type then return acc.push d.fvarId else return acc
      if new.isEmpty || !(← closeNew g' new) then out := out.push g'
    else
      setGoals [g']
      evalTactic (← `(tactic| minirust_close))
      -- What is left is a branch where the step ends in UB (or another error) that the
      -- hypotheses could not exclude, typically `¬ a_c_n = 0` for the scheduler's pick when the
      -- step is UB for the only thread: a fact the step needs (e.g. an allocation's bytes) is
      -- missing. The tag names it in an "unsolved goals" message.
      for g'' in ← getGoals do
        g''.setTag `step_ub
      out := out ++ (← getGoals).toArray
  setGoals (out.toList ++ rest)

/-- `minirust_step` from `g` depth-first, like `repeat' minirust_step` (one branch to its end
before the next, which keeps the per-goal caches of the `omega` simprocs warm), but at most `k`
steps along each path: the goals reached after `k` steps (to continue from a checkpoint), and
the goals on which the step failed (`repeat'` would leave those as they are). -/
def stepDepthFirst (k : Nat) (g : MVarId) : TacticM (Array MVarId × Array MVarId) := do
  let mut todo : List (MVarId × Nat) := [(g, 0)]
  let mut frontier := #[]
  let mut stuck := #[]
  repeat
    let (g, d) :: rest := todo | break
    todo := rest
    if ← g.isAssigned then continue
    if d ≥ k then
      frontier := frontier.push g
      continue
    let s ← saveState
    setGoals [g]
    try
      evalTactic (← `(tactic| minirust_step))
      todo := (← getGoals).map (·, d + 1) ++ todo
    catch _ =>
      s.restore
      stuck := stuck.push g
  return (frontier, stuck)

/-- The theorem `type := value` for a checkpoint of `runSegments`, as a constant. `type` and
`value` are closed and free of metavariables, so the theorem is added as it is: `mkAuxTheorem`
would first walk the whole proof value (`mkValueTypeClosure`, and `hasUnsafe`, which does not
share work between repeated subterms), which on a long symbolic execution cost more than the
kernel's check. With universe parameters, `mkAuxTheorem` is used. -/
def addSegmentTheorem (type value : Expr) : MetaM Expr := do
  if type.hasLevelParam || value.hasLevelParam then return ← mkAuxTheorem type value
  let name ← mkAuxDeclName (kind := `_minirust_segment)
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- Symbolic execution to the end (`repeat' minirust_step`), in segments of `k` steps.
After a segment, every goal left is proved as an auxiliary theorem whose statement is the goal
closed over its local context (a checkpoint), by the same procedure. A long execution then gives
many small proof terms instead of one term nested under the binders of every step (the
hypotheses and oracle answers each step introduces), which the kernel checks in time growing
with the depth of that nesting. Goals on which a step fails get the tactic `fin`, if given, in
their segment (e.g. `minirust_return` at the end of a function summary, so that the last segment
closes too); otherwise, or where `fin` leaves goals, they are left open, as with `repeat'`, and
the segments on their path are not checkpointed. A goal whose statement cannot be closed
(metavariables, `let` hypotheses) is continued in place. -/
partial def runSegments (k : Nat) (g : MVarId) (fin : Option Syntax := none) :
    TacticM (Array MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let decls := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let fvars := decls.map (·.toExpr)
  let closed ← instantiateMVars (← mkForallFVars fvars ty)
  let canClose := !closed.hasMVar && decls.all (!·.isLet)
  -- the goal to run the segment on: `g` itself, or the closed statement with the context
  -- introduced again
  let (g', top?) ← if canClose then do
      let top ← mkFreshExprMVarAt {} {} closed (kind := .syntheticOpaque)
      let (_, g') ← top.mvarId!.introNP fvars.size
      pure (g', some top)
    else pure (g, none)
  let (goals, stuck0) ← stepDepthFirst k g'
  let mut stuck := #[]
  for gs in stuck0 do
    match fin with
    | none => stuck := stuck.push gs
    | some tac =>
      let s ← saveState
      try
        setGoals [gs]
        evalTactic tac
        stuck := stuck ++ (← getGoals).toArray
      catch e =>
        s.restore
        if minirust.showFinErrors.get (← getOptions)
            || (← getOptions).getBool `weak.minirust.showFinErrors then
          logInfo m!"minirust_run: the closing tactic failed here: {e.toMessageData}"
        stuck := stuck.push gs
  -- the goals reached after `k` steps: each is a checkpoint
  for g'' in goals do
    stuck := stuck ++ (← runSegments k g'' fin)
  let some top := top? | return stuck
  if !stuck.isEmpty then
    -- unsolved goals: no theorem; the closed goal's proof stays in place
    g.assign (mkAppN top fvars)
    return stuck
  let value ← instantiateMVars top
  if value.hasMVar then
    g.assign (mkAppN top fvars)
    return stuck
  g.assign (mkAppN (← addSegmentTheorem closed value) fvars)
  return stuck

/-- `minirust_run k`: `repeat' minirust_step` with a checkpoint every `k` steps
(`runSegments`); `minirust_run` uses `k = 24`. `minirust_run k then tac`: `tac` on every goal
where the steps stop, inside its segment (`runSegments`' `fin`). -/
def runSegmentsAll (k : Nat) (fin : Option Syntax) : TacticM Unit := do
  let gs ← getGoals
  let mut rest := #[]
  for g in gs do
    rest := rest ++ (← runSegments k g fin)
  setGoals rest.toList

elab "minirust_run" k:(num)? : tactic => runSegmentsAll (k.map (·.getNat) |>.getD 24) none

@[inherit_doc runSegmentsAll]
elab "minirust_run" k:num " then " fin:tacticSeq : tactic => runSegmentsAll k.getNat (some fin)

-- Function summaries (`Proof/Call.lean`) --------------------------------------------------

/-- The elements of a list literal `[a, b, …]`, with the element type (`none` if `e` is not one). -/
partial def listLit? (e : Expr) : MetaM (Option (Expr × List Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``List.nil 1 then return some (e.appArg!, [])
  if e.isAppOfArity ``List.cons 3 then
    match ← listLit? e.appArg! with
    | some (ty, xs) => return some (ty, e.appFn!.appArg! :: xs)
    | none => return none
  return none

/-- Regroup the allocation list of the goal's machine as `pre ++ [xₙ₋ₖ₊₁, …, xₙ]`: the callee's `k`
entry allocations last, as in the entry machine of a summary (`pre ++ [entry allocations]`), so
that the two unify. The list is any right spine of `::` and `++` that ends in a list literal:
`[x₁, …, xₙ]`, `h₁ :: … :: (l ++ [x₁, …, xₙ])`, or `h :: (l₁ ++ (h' :: (l₂ ++ […])))` and the like
(a caller's allocations after earlier summarised calls: the caller's, then the dead `junk` of each
call; in a loop, also the invariant's `tail`). The last `k` elements of the spine are split off. -/
elab "minirust_split_allocs " k:num : tactic => withMainContext do
  let k := k.getNat
  let tgt ← instantiateMVars (← getMainTarget)
  let some ofArr := tgt.find? (fun e => e.isAppOfArity ``AllocList.ofArray 3)
    | throwError "minirust_split_allocs: no allocation list in the goal"
  let arr := ofArr.appArg!
  unless arr.isAppOfArity ``List.toArray 2 do
    throwError "minirust_split_allocs: the allocations are not a list"
  let l := arr.appArg!
  let ty ← instantiateMVars ((← inferType l).appArg!)
  -- the spine before the final literal: `.inl x` an element, `.inr l` a list
  let mut pieces : Array (Expr ⊕ Expr) := #[]
  let mut cur := l
  let mut xs : List Expr := []
  repeat
    if cur.isAppOfArity ``List.cons 3 then
      pieces := pieces.push (.inl cur.appFn!.appArg!); cur := cur.appArg!
    else if cur.isAppOfArity ``List.nil 1 then
      break
    else if cur.isAppOfArity ``HAppend.hAppend 6 then
      pieces := pieces.push (.inr cur.appFn!.appArg!)
      if let some (_, ys) ← listLit? cur.appArg! then
        xs := ys; break
      cur := cur.appArg!
    else throwError "minirust_split_allocs: the allocations do not end with a list literal"
  -- elements just before the literal (or the whole literal `l`) belong to its end
  while xs.length < k do
    match pieces.back? with
    | some (.inl x) => pieces := pieces.pop; xs := x :: xs
    | _ => throwError "minirust_split_allocs: fewer than {k} allocations at the end"
  let mkLit (ys : List Expr) : MetaM Expr :=
    ys.foldrM (fun y acc => mkAppM ``List.cons #[y, acc]) (mkApp (mkConst ``List.nil [Level.zero]) ty)
  let l₂ ← mkLit (xs.drop (xs.length - k))
  let rest := xs.take (xs.length - k)
  -- `pre`: the spine with the rest of the literal; a last list piece `l₀` stays `l₀` (not `l₀ ++ []`)
  let (front, base) ← match rest, pieces.back? with
    | [], some (.inr l₀) => pure (pieces.pop, l₀)
    | _, _ => do pure (pieces, ← mkLit rest)
  let pre ← front.foldrM (fun p acc => match p with
    | .inl x => mkAppM ``List.cons #[x, acc]
    | .inr l' => mkAppM ``HAppend.hAppend #[l', acc]) base
  let new ← mkAppM ``HAppend.hAppend #[pre, l₂]
  -- `l = new` by reassociating
  let pfm ← mkFreshExprMVar (← mkEq l new)
  let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run pfm.mvarId! <| evalTactic
    (← `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))
  unless gs.isEmpty do throwError "minirust_split_allocs: could not regroup the allocations"
  -- (`simp` may prove it by `rfl`, whose inferred type would forget the regrouping)
  let pf ← mkExpectedTypeHint (← instantiateMVars pfm) (← mkEq l new)
  let r ← (← getMainGoal).rewrite tgt pf
  let g ← (← getMainGoal).replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (g :: r.mvarIds)

end MiniRust.Tactic
