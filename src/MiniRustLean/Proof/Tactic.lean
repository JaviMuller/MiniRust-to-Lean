import Lean
import MiniRustLean.Proof.Exec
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

/-- An oracle answer in `e` whose arguments contain no other oracle answer. -/
partial def innermostPick (e : Expr) : Option Expr := do
  let p ← e.find? isPick
  for a in p.getAppArgs do
    if let some q := innermostPick a then return q
  return p

/-- The name `a_k` for the answer to the `k`-th pick. -/
def pickName (p : Expr) : MetaM Name := do
  let k ← instantiateMVars p.getAppArgs[1]!
  match k.nat? with
  | some n => return Name.mkSimple s!"a_{n}"
  | none => match k.rawNatLit? with
    | some n => return Name.mkSimple s!"a_{n}"
    | none => return `a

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
  let (_, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let name ← pickName p
    let newType ← withLocalDeclD name (mkConst ``Int) fun x => do
      let t' := t.replace fun e => if e == p then some x else none
      if (t'.find? (· == p)).isSome || !(t'.containsFVar x.fvarId!) then
        throwError "minirust_gen_picks: could not abstract the oracle answer{indentExpr p}"
      mkForallFVars #[x] t'
    let ng ← mkFreshExprSyntheticOpaqueMVar newType (← g.getTag)
    g.assign (mkApp ng p)
    let (_, g') ← ng.mvarId!.introNP (deps.size + 1)
    return some g'

/-- Generalise every oracle answer, innermost first. -/
def genPicks (g : MVarId) (fuel : Nat := 10000) : MetaM MVarId := do
  match fuel with
  | 0 => throwError "minirust_gen_picks: too many oracle answers"
  | fuel + 1 =>
    match ← genOnePick g with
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
  let some e := goal.find? (·.isAppOfArity ``MiniRust.stepBody 3) | return "? (no stepBody)"
  let f := e.getArg! 0
  let b := e.getArg! 1
  let i ← whnfD (mkApp (mkConst ``MiniRust.StackFrame.next_stmt) f)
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
  -- One `minirust_exec` at a time (the `omega` facts and cache are global; see `execLock`).
  MiniRust.Simprocs.execLock.atomically do
    -- Time from here: waiting for the lock (another proof's step) is not this step's cost.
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
      logInfo m!"MINIRUST_EXEC {((← IO.monoNanosNow) - t0) / 1000000} ms, goal {size} nodes, step {desc}, omega {c} calls ({ok} proved, {h} cached) {t / 1000000} ms"

/-- Whether symbolic execution of a step is stuck: the goal still contains interpreter code
(`MachineM.run'`/`MachineM.bindK`). -/
def isStuck (tgt : Expr) : Bool :=
  (tgt.find? fun e => e.isConstOf ``MachineM.run' || e.isConstOf ``MachineM.bindK).isSome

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
      let threads := (tgt.find? (·.isAppOf ``Machine.mk)).map (·.getArg! 3)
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

/-- `minirust_exec` with case splits on symbolic data when a step is stuck (`execSplit`). -/
elab "minirust_exec_split" : tactic => execSplit 8

/-- Close the goal when a small hypothesis that is not an arithmetic comparison simplifies to
`False` with `minirust_simps` and the default simp set (e.g. `(some v).isNone = true`: a case split made while a value
was symbolic, before the step computed it). `omega` covers the arithmetic ones; hypotheses larger
than `maxSize` subterms (the address facts over whole allocation lists) are skipped. Fails if
there is none. -/
def contra (maxSize : Nat := 64) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some ext ← getSimpExtension? `minirust_simps | throwError "minirust_contra: no simp set"
  -- the hypotheses are small, so the whole default simp set is affordable here
  let ctx ← Simp.mkContext (config := { decide := true })
    (simpTheorems := #[← ext.getTheorems, ← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let simprocs ← Simp.getSimprocs
  for h in ← getLocalHyps do
    let ty ← instantiateMVars (← inferType h)
    unless ← isProp ty do continue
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

/-- After `minirust_exec`: split the `if` tree of a step into one goal per branch, with the
branch conditions as hypotheses; generalise oracle answers; then simplify every branch again
with its hypotheses, which closes the impossible ones (e.g. a misaligned freshly allocated
local, when the allocation's validity condition says it is aligned), with `omega` or
`minirust_contra`. -/
macro "minirust_branches" : tactic =>
  `(tactic| (all_goals (repeat (first | minirust_intro1 | refine ⟨?_, ?_⟩));
             all_goals (minirust_gen_picks; minirust_clean; try minirust_exec);
             all_goals (try (first | omega | minirust_contra |
               ((repeat minirust_intro1); exfalso; omega)))))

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

/-- One `Machine.step` of an `Exec o (· = m) Q` goal (`Exec.step`). -/
macro "minirust_xstep" : tactic =>
  `(tactic| (refine Exec.step ?_; minirust_exec_split; minirust_branches))

/-- One `Machine.step` of a `Leads` goal. Closes the goal when the step ends the run. -/
macro "minirust_step" : tactic =>
  `(tactic| (refine Leads.step ?_; minirust_exec_split; minirust_branches))

end MiniRust
