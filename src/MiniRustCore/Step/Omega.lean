import MiniRustCore.Step.Hooks
import MiniRustCore.Equations.Unfold

/-!
# `omega` in symbolic execution

`proveByOmega` answers the arithmetic questions of the simp set (`Step/Arith.lean`) from the hypotheses of the goal:

* it gives `omega` only the facts connected to the question (`omegaFactsFor`): the facts about hundreds of addresses in a context would
  otherwise be part of every question;
* a question that no fact is connected to is asked as a closed statement, with everything `omega` cannot look into as a variable
  (`proveByOmegaShape`): an oracle answer contains the memory of the step before it, which contains earlier answers;
* it restates the spec's abbreviations `Address`, `Size`, `Offset`, `Align` over `Int` and `Nat`, which `omega` knows. `minirust_omega` is the
  tactic that does the same for a goal.

It asks the `OmegaMemo` of `hooks` (`Step/Hooks.lean`) before it calls `omega`. By default nothing is remembered; importing
`MiniRustTools/Speed/OmegaMemo.lean` changes that.
-/

namespace MiniRust.Simprocs
open Lean Meta

/-- The hypotheses the `omega`-backed simprocs may use: the top-level hypotheses of the goal,
set by `minirust_exec` for the duration of its `simp` call. Restricting the facts to these (and
not the local context at the simproc's position) keeps the simprocs' results independent of the
position, which `simp`'s cache assumes; with local binders as facts, a cached proof could mention
a variable that is out of scope where the result is reused. -/
initialize omegaFacts : ThreadRef (Array FVarId) ← ThreadRef.new #[]

/-- `Int`, `Nat` or one of the spec's abbreviations of them (`Address`, `Size`, `Offset`, `Align`):
a type `omega` reasons about once `unfoldNumAbbrevs` has restated it. -/
def isNumType (t : Expr) : Bool :=
  t.isConstOf ``Int || t.isConstOf ``Nat || t.isConstOf ``MiniRust.Address ||
    t.isConstOf ``MiniRust.Size || t.isConstOf ``MiniRust.Offset || t.isConstOf ``MiniRust.Align

/-- Whether `omega` may say something about `e`: it mentions a variable of a numeric type
(`isNumType`: an oracle answer, a loop counter, an address) or the length of a list that mentions
a variable (`xs`, or `xs.flatMap i64LE`: the bounds check of `a[0]` asks only
`8 ≤ (xs.flatMap i64LE).length`). Other terms with free variables (e.g. lists of allocations that
mention addresses) are skipped: `omega` would fail on them, twice per comparison. -/
def omegaRelevant (e : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  return (e.find? fun s =>
    match s with
    | .fvar id => match lctx.find? id with
      | some d => isNumType d.type
      | none => false
    | _ => s.isAppOfArity ``List.length 2 && s.appArg!.hasFVar).isSome

/-- Is `ty` a fact `omega` can use: `=`, `≠`, `≤`, `<`, `≥`, `>` over a numeric type
(`isNumType`), possibly negated. (Other hypotheses, e.g. `noOverlap … = true` about allocation
arrays, only cost `omega` preprocessing time.) -/
def isArithFact (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  let ty := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 then isNumType ty.getAppArgs[0]!
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 ||
      ty.isAppOfArity ``GT.gt 4 then isNumType ty.getAppArgs[0]!
  else false

/-- An arithmetic fact (`isArithFact`: `=`, `≠`, `≤`, `<`, `≥`, `>` over `Int`/`Nat`, possibly
negated) other than an equation with a free variable on one side. The `omega` simprocs decide
every such proposition from the hypotheses, so `minirust_exec` does not also give these
hypotheses to `simp` as rewrite rules: as such they only rewrite that exact proposition (or, for
an equation like `a % 4 = 0`, that exact left side), and were tried, and failed, at each
comparison `simp` visited. Equations `x = e`/`e = x` stay rewrite rules: they substitute. -/
def isArithComparison (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  isArithFact ty && !(ty.isAppOfArity ``Eq 3 &&
    ((ty.getArg! 1).consumeMData.isFVar || (ty.getArg! 2).consumeMData.isFVar))

/-- Heads of the arithmetic and logical structure that `omega` looks through (operators,
literals, casts, comparisons, connectives); `omegaAtoms` descends into their arguments. -/
def omegaStructural : Std.HashSet Name := Std.HashSet.ofList
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``Neg.neg,
   ``Nat.cast, ``NatCast.natCast, ``Int.ofNat, ``IntCast.intCast, ``Int.cast, ``Int.toNat,
   ``Int.natAbs, ``Nat.succ, ``Nat.sub, ``Nat.add, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Int.emod,
   ``Int.ediv, ``Int.sub, ``Int.add, ``Int.mul, ``Int.neg, ``Min.min, ``Max.max, ``min, ``max,
   ``Dvd.dvd, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff,
   ``ite, ``OfNat.ofNat, ``instOfNatNat, ``instOfNat, ``Int.instNegInt]

/-- The atoms of an arithmetic proposition as `omega` sees them: the maximal subterms that are
not arithmetic or logical structure (`omegaStructural`) and that contain a free variable, e.g.
`a_5`, `xs.length`, or a whole oracle answer `o.pick k … pred` (`omega` cannot look inside it,
however many addresses its predicate mentions). Subterms without free variables are skipped.
Below depth `depth` a subterm counts as one atom (fewer connections, so only fewer facts). -/
def omegaAtoms (e : Expr) (acc : Std.HashSet Expr := {}) (depth : Nat := 64) :
    Std.HashSet Expr :=
  let e := e.consumeMData
  if !e.hasFVar then acc
  else match depth with
    | 0 => acc.insert e
    | d + 1 => match e.getAppFn with
      | .const c _ =>
        if omegaStructural.contains c then
          e.getAppArgs.foldl (fun acc a => omegaAtoms a acc d) acc
        else acc.insert e
      | _ => acc.insert e

/-- The arithmetic facts among `omegaFacts` with their atoms (`omegaAtoms`), for the current fact
set; recomputed when `omegaFacts` changes. -/
initialize omegaCands : ThreadRef (Option (Array FVarId × Array (FVarId × Std.HashSet Expr))) ←
  ThreadRef.new none

/-- Compute and store `omegaCands` for `facts`. -/
private def build (lctx : LocalContext) (facts : Array FVarId) :
    MetaM (Array (FVarId × Std.HashSet Expr)) := do
  let mut cands : Array (FVarId × Std.HashSet Expr) := #[]
  for h in facts do
    let some d := lctx.find? h | continue
    let ty ← instantiateMVars d.type
    unless isArithFact ty do continue
    cands := cands.push (h, omegaAtoms ty)
  omegaCands.set (some (facts, cands))
  return cands

/-- The facts `omega` gets for `p`: the arithmetic facts among `omegaFacts`, restricted to
those connected to `p` through shared atoms (`omegaAtoms`; closure: a fact is taken if it shares
an atom with `p` or with a fact already taken). Giving `omega` fewer facts can only make it prove
less, never something false; a fact left out shares no atom with the problem, so `omega` could
not use it. Atoms rather than free variables: the question whether an oracle answer
`o.pick k … pred` is positive mentions every address in `pred` (the overlap check), yet facts
about those addresses say nothing about the answer; with free variables each such question got
every address fact (150–260, 15–40 ms per call). -/
def omegaFactsFor (p : Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let facts ← omegaFacts.get
  -- the facts' atoms, computed once per fact set (one `minirust_exec`), not per question
  let cands ← match ← omegaCands.get with
    | some (fs, cs) => if fs == facts then pure cs else build lctx facts
    | none => build lctx facts
  let mut seen : Std.HashSet Expr := omegaAtoms (← instantiateMVars p)
  let mut taken : Std.HashSet FVarId := {}
  let mut changed := true
  while changed do
    changed := false
    for (h, as) in cands do
      if taken.contains h then continue
      if as.toList.any seen.contains then
        taken := taken.insert h
        for a in as.toList do seen := seen.insert a
        changed := true
  return cands.filterMap fun (h, _) => if taken.contains h then some (mkFVar h) else none

/-- An `omega` question for the profile: printed if it is shallow, else only its depth. A deep
question (e.g. about an oracle answer, whose predicate holds the whole memory) printed in full
unfolds every shared subterm: exponential, and the printer never checks the heartbeat limit. -/
def ppOmegaQuestion (p : Expr) (n : Nat) : MetaM String := do
  if p.approxDepth > 16 then return s!"(depth {p.approxDepth})"
  return ((← Meta.ppExpr p).pretty 100000 |>.take n).toString

/-- Profile of the `omega` calls in one `minirust_exec` (`minirust.profileSteps`): calls that ran
`omega`, how many succeeded, cache hits, nanoseconds in `omega`. Reset with `omegaFacts`. -/
initialize omegaStats : ThreadRef (Nat × Nat × Nat × Nat) ← ThreadRef.new (0, 0, 0, 0)

/-- `e` with the spec's abbreviations of `Int` and `Nat` (`Address`, `Size`, `Offset`, `Align`)
replaced by `Int`/`Nat`, definitionally equal: `omega` recognises comparisons by their type, so
`a = 0` at type `Address` (the null-pointer test of a pointer value) would be an unknown atom. -/
def unfoldNumAbbrevs (e : Expr) : Expr :=
  e.replace fun s => match s with
    | .const ``MiniRust.Address _ => some (mkConst ``Int)
    | .const ``MiniRust.Size _ | .const ``MiniRust.Offset _ | .const ``MiniRust.Align _ =>
      some (mkConst ``Nat)
    | _ => none

/-- `omega` on `p` without facts, as a closed statement; `none` (not decided here) when `p`'s
variables cannot be abstracted into a closed statement. -/
def proveByOmegaShape (p : Expr) : MetaM (Option (Option Expr)) := do
  -- The atoms that are not variables (`omegaAtoms`: e.g. a whole oracle answer
  -- `o.pick k … pred`, whose predicate holds the memory with the earlier answers) become
  -- variables first. `omega` cannot look inside them, but it traverses them as trees: during
  -- `Machine.init` each answer holds the previous one several times, and the time of `omega` on
  -- `1 ≤ o.pick k …` grew 3× per allocation (78 s at the 12th). Abstracted, the question is
  -- `∀ x, 1 ≤ x`, a small closed statement.
  let atoms := (omegaAtoms p).toArray.filter fun a => !a.isFVar
  let decls ← atoms.mapM fun a => return ((`x : Name), fun _ => inferType a)
  withLocalDeclsD decls fun avs => do
  let amap : Std.HashMap Expr Expr := (atoms.zip avs).foldl (fun m (a, v) => m.insert a v) {}
  let p := if atoms.isEmpty then p else
    p.replace fun s => amap.get? s.consumeMData
  let fvs := (collectFVars {} p).fvarIds
  let xs := fvs.map mkFVar
  let closed ← try mkForallFVars xs p catch _ => return none
  if closed.hasFVar || closed.hasMVar then return none
  -- the proof is applied to the atoms themselves, not to their temporary variables
  let vmap : Std.HashMap FVarId Expr :=
    (atoms.zip avs).foldl (fun m (a, v) => m.insert v.fvarId! a) {}
  let args := xs.map fun x => (vmap.get? x.fvarId!).getD x
  let apply (c : Name) : Expr := mkAppN (mkConst c) args
  let memo := (← hooks.get).omega
  if let some r ← memo.shape? closed then return some (r.map apply)
  if minirust.traceOmega.get (← getOptions) then
    profileAppend s!"MINIRUST_OMEGA_START (shape) {← ppOmegaQuestion closed 400}"
  -- proved in an empty local context: the closed statement alone, none of the proof's hypotheses
  let r ← withLCtx {} {} do
    let g ← mkFreshExprSyntheticOpaqueMVar closed
    try
      let (_, g1) ← g.mvarId!.introN xs.size
      let some g2 ← g1.falseOrByContra | pure none
      g2.withContext do
        Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g2
      let pf ← mkAuxTheorem closed (← instantiateMVars g) (zetaDelta := true)
      pure pf.getAppFn.constName?
    catch _ => pure none
  memo.setShape closed r
  return some (r.map apply)

/-- `proveByOmega` on a question already over `Int`/`Nat`. -/
private def proveByOmegaCore (p : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  if (← omegaFacts.get).isEmpty then return none
  unless ← omegaRelevant p do return none
  let memo := (← hooks.get).omega
  if let some r ← memo.question? p then
    omegaStats.modify fun (c, ok, h, t) => (c, ok, h + 1, t)
    return r
  let t0 ← IO.monoNanosNow
  let factVars ← omegaFactsFor p
  let tF ← IO.monoNanosNow
  if factVars.isEmpty then
    if let some r ← proveByOmegaShape p then
      memo.setQuestion p r
      let dt := (← IO.monoNanosNow) - t0
      if minirust.traceOmega.get (← getOptions) then
        IO.eprintln s!"OMEGA {dt / 1000000} ms (shape) n=0 ok={r.isSome} \
          {← ppOmegaQuestion p 200}"
      omegaStats.modify fun (c, ok, h, t) => (c + 1, ok + (if r.isSome then 1 else 0), h, t + dt)
      return r
  let key := (p, ← factVars.mapM fun f => return (f.fvarId!, ← instantiateMVars (← inferType f)))
  if let some r ← memo.problem? key then
    memo.setQuestion p r
    omegaStats.modify fun (c, ok, h, t) => (c, ok, h + 1, t)
    return r
  -- facts stated with `Address`/`Size`/…: restated over `Int`/`Nat` (see `unfoldNumAbbrevs`)
  let facts ← factVars.mapM fun f => do
    let ty ← instantiateMVars (← inferType f)
    let ty' := unfoldNumAbbrevs ty
    if ty' == ty then pure f else mkExpectedTypeHint f ty'
  -- with `minirust.traceOmega`, the question before `omega` runs: a call that never ends is the
  -- last `MINIRUST_OMEGA_START` line of the profile file
  if minirust.traceOmega.get (← getOptions) then
    profileAppend s!"MINIRUST_OMEGA_START n={factVars.size} {← ppOmegaQuestion p 400}"
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let r ← try
    let some g' ← g.mvarId!.falseOrByContra | pure none
    g'.withContext do
      -- `falseOrByContra` may add the negated goal as a hypothesis: use it too.
      let extra := (← getLocalHyps).filter fun h => !lctx.contains h.fvarId!
      Lean.Elab.Tactic.Omega.omega (facts ++ extra).toList g'
    -- As the `omega` tactic does: the proof may mention `let` variables created by `omega`, so
    -- close it into an auxiliary theorem with `zetaDelta`.
    pure (some (← mkAuxTheorem p (← instantiateMVars g) (zetaDelta := true)))
  catch _ => pure none
  memo.setQuestion p r
  memo.setProblem key r
  let dt := (← IO.monoNanosNow) - t0
  if dt ≥ 1000000000 then
    profileAppend s!"MINIRUST_OMEGA_SLOW {dt / 1000000} ms (facts {(tF - t0) / 1000000} ms) \
      n={factVars.size} ok={r.isSome} {← ppOmegaQuestion p 300}"
  if minirust.traceOmega.get (← getOptions) then
    IO.eprintln s!"OMEGA {dt / 1000000} ms (facts {(tF - t0) / 1000000} ms) n={factVars.size} \
      ok={r.isSome} {← ppOmegaQuestion p 200}"
  omegaStats.modify fun (c, ok, h, t) => (c + 1, ok + (if r.isSome then 1 else 0), h, t + dt)
  return r

/-- Prove the proposition `p` with `omega` from the facts in `omegaFacts`; `none` if it fails.
The spec's abbreviations (`Address`, `Size`, …) are restated over `Int`/`Nat` first
(`unfoldNumAbbrevs`): `omega` recognises `=` and `<` by their type, so `max a 0 = a` at type
`Address` (a simproc's question about a decoded address) was not a problem it saw at all. -/
def proveByOmega (p : Expr) : MetaM (Option Expr) := do
  let p' := unfoldNumAbbrevs p
  if p' == p then return ← proveByOmegaCore p
  let some h ← proveByOmegaCore p' | return none
  return some (← mkExpectedTypeHint h p)


end MiniRust.Simprocs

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
