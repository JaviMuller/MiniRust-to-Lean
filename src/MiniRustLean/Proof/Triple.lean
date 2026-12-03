import MiniRustLean.Proof.Unfold

/-!
# Partial-correctness triples about `interp`

The brief's theorem shape is
`∀ n σ σ' o, P σ → interp n s σ = (σ', o) → o ≠ outOfFuel → Q σ' o`.
Here the initial state is fixed by the program (`Machine::new`), non-determinism is an explicit
oracle, and the interpreter has two interpreter-only "no result" outcomes: `outOfFuel` and
`noBehavior` (the oracle described no execution of the spec). `PartialCorrect Q r` says that
the run `r` either has no result or satisfies `Q`:

```lean
theorem spec : ∀ fuel oracle, PartialCorrect Q (interp fuel s oracle)
```
-/

namespace MiniRust.Simprocs
open Lean Meta Simp

/-- Simplify the arguments of the application `x` that are data (no function type, no forward
dependencies); `none` if none changes. -/
def simpDataArgs? (x : Expr) : SimpM (Option Simp.Result) := do
  let f := x.getAppFn
  let args := x.getAppArgs
  let infos := (← getFunInfoNArgs f args.size).paramInfo
  let mut r : Simp.Result := { expr := f }
  let mut modified := false
  for h : i in [0:args.size] do
    let arg := args[i]
    let isData := i < infos.size && !infos[i]!.hasFwdDeps && infos[i]!.isExplicit &&
      !(← whnfD (← inferType arg)).isForall
    if isData then
      let argNew ← simp arg
      if argNew.expr != arg then modified := true
      r ← mkCongr r argNew
    else
      r ← mkCongrFun r arg
  return if modified then some r else none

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

/-- **Lazy unfolding under `run'`** (plan step 4.2): on `x.run' o m` (`x` is argument `i` of `e`), advance the code `x` by one
head step before `simp` descends into it: reduce a `match` (after simplifying its
discriminants), apply one rewrite of the `simp` set (an unfolding), or else simplify the
head's data arguments (so that an unfolding applies next). The result is visited
again, so `run'_bind` splits it into a lazy `bindK` at once. Without this, `simp` first
unfolds `x` as a `MachineM` value and simplifies all of its code, continuations included,
generically (with free variables for results not computed yet), then again concretely. The
result of `simp` is the same; measured: a loop step of `factorial` 10.2 s → 5.1 s. -/
def lazyRunAt (e : Expr) (i : Nat) : SimpM Step := do
  let x0 := e.getAppArgs[i]!
  let x := x0.headBeta
  let mut res : Option Simp.Result := none
  if let .const n _ := x.getAppFn then
    if let some info ← getMatcherInfo? n then
      if let some r ← simpMatchDiscrs? info x then res := some r
      else match ← simpMatchCore n x with
        | .visit r | .done r => res := some r
        | _ => pure ()
    else
      for thms in (← getContext).simpTheorems do
        if res.isNone then
          if let some r ← rewrite? x thms.pre thms.erased "lazyRun'" false then res := some r
          else if let some r ← rewrite? x thms.post thms.erased "lazyRun'" false then res := some r
      -- No head step: simplify the head's data arguments (e.g. `b.terminator` in
      -- `eval_terminator b.terminator`), never its functions (continuations), then retry.
      if res.isNone then
        if let some r ← simpDataArgs? x then res := some r
  match res with
  | Option.none =>
    if x != x0 then return .visit (← congrAt e i { expr := x }) else return .continue
  | some r => return .visit (← congrAt e i r)

/-- `lazyRunAt` on `MachineM.run' x o m` (`{M} [Memory M] {α} x o m`). -/
simproc_decl lazyRun' (MachineM.run' _ _ _) := fun e => do
  unless e.isAppOfArity ``MachineM.run' 6 do return .continue
  lazyRunAt e 3

/-- `lazyRunAt` on `MemM.run' x s` (`{σ α} x s`): the code of a memory operation. -/
simproc_decl lazyMemRun' (MemM.run' _ _) := fun e => do
  unless e.isAppOfArity ``MemM.run' 4 do return .continue
  lazyRunAt e 2

/-- `lazyRunAt` on `NdMemM.run' x s o m` (`{M} [Memory M] {σ α} x s o m`): `allocate`. -/
simproc_decl lazyNdMemRun' (NdMemM.run' _ _ _ _) := fun e => do
  unless e.isAppOfArity ``NdMemM.run' 8 do return .continue
  lazyRunAt e 4

/-- **Lazy continuations** (plan step 4): on `bindK r k` (and `catchK r h`), simplify only the
first computation `r`, then apply the context's rewrite rules for the result (`bindK_ok`,
`bindK_error`, `bindK_ite`, …). If none applies (`r` is stuck, e.g. on a symbolic value),
stop: `simp` does not visit `k`. `bindK_congr` alone does not ensure this: when `r` does not
change, `simp` drops the congruence lemma and falls back to simplifying every argument, so
continuations were simplified generically (with bound variables for results not computed yet)
each time a `bindK` was revisited. The result of `simp` on a run that completes is the same. -/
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

/-- `lazyK` on `bindK` (see `lazyK`). -/
simproc_decl lazyBindK (MachineM.bindK _ _) := fun e => do
  unless e.isAppOfArity ``MachineM.bindK 5 do return .continue
  lazyK e 3

/-- `lazyK` on `catchK` (see `lazyK`). -/
simproc_decl lazyCatchK (MachineM.catchK _ _) := fun e => do
  unless e.isAppOfArity ``MachineM.catchK 4 do return .continue
  lazyK e 2

/-- `lazyK` on `NdMemM.ndK r m k` (`{M} [Memory M] {σ α β} r m k`). -/
simproc_decl lazyNdK (NdMemM.ndK _ _ _) := fun e => do
  unless e.isAppOfArity ``NdMemM.ndK 8 do return .continue
  lazyK e 5

end MiniRust.Simprocs

namespace MiniRust
variable {M : Type} [Memory M]

/-- `Q` holds of the outcome and the final machine, unless the run has no result
(`outOfFuel`, or `noBehavior`: the oracle answered a `pick` outside of what the spec allows). -/
def PartialCorrect (Q : Outcome → Machine M → Prop) (r : Outcome × Machine M) : Prop :=
  r.1 = .outOfFuel ∨ (∃ msg, r.1 = .noBehavior msg) ∨ Q r.1 r.2

/-- `PartialCorrect` of a raw run result (before `toOutcome`). -/
def RunPC (Q : Outcome → Machine M → Prop) (r : Except Outcome Unit × Machine M) : Prop :=
  PartialCorrect Q (toOutcome r.1, r.2)

theorem partialCorrect_interp (Q : Outcome → Machine M → Prop) (params : Memory.Params M)
    (fuel : Nat) (prog : Program) (o : Oracle) :
    PartialCorrect Q (interp M params fuel prog o) ↔
      RunPC Q ((runProgram fuel).run' o (Machine.empty prog params)) := Iff.rfl

@[simp] theorem runPC_ite (Q : Outcome → Machine M → Prop) (c : Prop) [Decidable c]
    (a b : Except Outcome Unit × (Machine M)) :
    RunPC Q (if c then a else b) ↔ (c → RunPC Q a) ∧ (¬ c → RunPC Q b) := by
  by_cases h : c <;> simp [h]

@[simp] theorem runPC_error (Q : Outcome → Machine M → Prop) (e : Outcome) (m : Machine M) :
    RunPC Q (.error e, m) ↔ (e = .outOfFuel ∨ (∃ msg, e = .noBehavior msg) ∨ Q e m) := Iff.rfl

@[simp] theorem runPC_ok (Q : Outcome → Machine M → Prop) (m : Machine M) :
    RunPC Q (.ok (), m) ↔ Q (.specPanic "the machine returned without stopping") m := by
  simp [RunPC, PartialCorrect, toOutcome]

/-- With one thread, every valid thread choice is `0`. -/
@[simp] theorem contains_single (x : Int) :
    ({ start := 0, «end» := 1, divisor := 1 } : IntDistribution).contains x = decide (x = 0) := by
  by_cases h : x = 0 <;> simp [IntDistribution.contains, h] <;> omega

/-- The `simp` call behind `minirust_exec` (`MiniRustLean.Proof.Tactic`). Symbolic execution of
a concrete program: unfold the interpreter with `minirust_unfold`,
decide concrete facts, and turn `pick` validity conditions into hypotheses.

Unfolding and the `run'` equations are applied top-down (`↓`), and `lazyBindK`/`lazyCatchK` stop
`simp` from entering continuations, so only the code that actually runs is unfolded. Hypotheses (`*`)
supply the facts about oracle answers, e.g. the alignment of an allocation's address. -/
macro "minirust_simp" : tactic =>
  `(tactic| simp (config := { maxSteps := 50000000, decide := true }) only
      [minirust_simps, ↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons,
       -- the default simprocs (attached to the default simp set, so not active under `simp only`)
       ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT,
       Nat.reduceBEq, Nat.reduceBNe, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
       Int.reduceDiv, Int.reduceMod, Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT,
       Int.reduceNeg, Int.reduceToNat, Int.reduceBEq, Int.reduceBNe, UInt8.reduceOfNat,
       UInt8.reduceToNat, List.reduceReplicate,
       minirust_unfold, ↓MiniRust.Simprocs.lazyRun', ↓MiniRust.Simprocs.lazyMemRun', ↓MiniRust.Simprocs.lazyNdMemRun', ↓MiniRust.Simprocs.lazyBindK, ↓MiniRust.Simprocs.lazyCatchK, ↓MiniRust.Simprocs.lazyNdK, *])

/-- `minirust_simp` with the given hypotheses as rewrite rules instead of all of them (`*`):
`minirust_exec` leaves out the comparisons over numbers, which the `omega` simprocs decide from
the same hypotheses (`MiniRust.Simprocs.isArithComparison`). As rewrite rules they were tried, and
failed, at every comparison `simp` visited: with ~70 such facts about oracle answers (addresses
in range, aligned, non-null), ~20% of a step. -/
syntax "minirust_simp_hyps " "[" term,* "]" : tactic

macro_rules
  | `(tactic| minirust_simp_hyps []) =>
    `(tactic| simp (config := { maxSteps := 50000000, decide := true }) only
      [minirust_simps, ↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons,
       -- the default simprocs (attached to the default simp set, so not active under `simp only`)
       ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT,
       Nat.reduceBEq, Nat.reduceBNe, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
       Int.reduceDiv, Int.reduceMod, Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT,
       Int.reduceNeg, Int.reduceToNat, Int.reduceBEq, Int.reduceBNe, UInt8.reduceOfNat,
       UInt8.reduceToNat, List.reduceReplicate,
       minirust_unfold, ↓MiniRust.Simprocs.lazyRun', ↓MiniRust.Simprocs.lazyMemRun', ↓MiniRust.Simprocs.lazyNdMemRun', ↓MiniRust.Simprocs.lazyBindK, ↓MiniRust.Simprocs.lazyCatchK, ↓MiniRust.Simprocs.lazyNdK])
  | `(tactic| minirust_simp_hyps [$hs,*]) => do
    let ls : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) ←
      hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    `(tactic| simp (config := { maxSteps := 50000000, decide := true }) only
      [minirust_simps, ↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons,
       -- the default simprocs (attached to the default simp set, so not active under `simp only`)
       ↓reduceIte, ↓reduceDIte, reduceCtorEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceGT,
       Nat.reduceBEq, Nat.reduceBNe, Nat.reduceEqDiff, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
       Int.reduceDiv, Int.reduceMod, Int.reducePow, Int.reduceLT, Int.reduceLE, Int.reduceGT,
       Int.reduceNeg, Int.reduceToNat, Int.reduceBEq, Int.reduceBNe, UInt8.reduceOfNat,
       UInt8.reduceToNat, List.reduceReplicate,
       minirust_unfold, ↓MiniRust.Simprocs.lazyRun', ↓MiniRust.Simprocs.lazyMemRun', ↓MiniRust.Simprocs.lazyNdMemRun', ↓MiniRust.Simprocs.lazyBindK, ↓MiniRust.Simprocs.lazyCatchK, ↓MiniRust.Simprocs.lazyNdK, $ls,*])

/-- The previous `minirust_simp`: the same unfolding with the whole default simp set. Selected by
`set_option minirust.fullSimp true` when the curated set `minirust_simps` misses a lemma (then
add that lemma to `MiniRustLean.Proof.SimpSet`). -/
macro "minirust_simp_full" : tactic =>
  `(tactic| simp (config := { maxSteps := 50000000, decide := true })
      [↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons,
       minirust_unfold, decodeBool_ite, decodeBool_singleton, decodeBool_nil,
       decodeBool_cons_cons, ↓MiniRust.Simprocs.lazyRun', ↓MiniRust.Simprocs.lazyMemRun', ↓MiniRust.Simprocs.lazyNdMemRun', ↓MiniRust.Simprocs.lazyBindK, ↓MiniRust.Simprocs.lazyCatchK, ↓MiniRust.Simprocs.lazyNdK, -Array.any_eq_true, *])

/-- `minirust_simp` with `simp?`: reports the lemmas used (step 4.1, collecting the curated simp
set; enabled by `set_option minirust.collectSimp true`). -/
macro "minirust_simp?" : tactic =>
  `(tactic| simp? (config := { maxSteps := 50000000, decide := true })
      [↓minirust_unfold, ↓MachineM.run'_bind, ↓MachineM.run'_pure, ↓MachineM.run'_seqRight,
       ↓MachineM.run'_map, ↓MachineM.run'_throw, ↓MachineM.run'_throw', ↓MachineM.run'_get,
       ↓MachineM.run'_set, ↓MachineM.run'_modify, ↓MachineM.run'_modifyGet, ↓MachineM.run'_read,
       ↓MachineM.run'_liftResult, ↓MachineM.run'_tryCatch, ↓MachineM.run'_ite,
       ↓MachineM.run'_forIn_nil, ↓MachineM.run'_forIn_cons, ↓MachineM.run'_mapM_nil,
       ↓MachineM.run'_mapM_cons,
       minirust_unfold, decodeBool_ite, decodeBool_singleton, decodeBool_nil,
       decodeBool_cons_cons, ↓MiniRust.Simprocs.lazyRun', ↓MiniRust.Simprocs.lazyMemRun', ↓MiniRust.Simprocs.lazyNdMemRun', ↓MiniRust.Simprocs.lazyBindK, ↓MiniRust.Simprocs.lazyCatchK, ↓MiniRust.Simprocs.lazyNdK, -Array.any_eq_true, *])

end MiniRust
