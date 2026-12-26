import MiniRustCore.Step.Focus
import MiniRustCore.Step.Hooks

/-!
# Evaluate only the code that runs (optimisation)

`simp` simplifies every argument of a term, also the code after the statement that is being executed. These simplification procedures make it
follow the order of execution. The result of `simp` on a run that completes is the same.

* `lazyRun'`, `lazyMemRun'`, `lazyNdMemRun'`: unfold one definition at the head of the code before `simp` descends into it.
* `lazyBindK`, `lazyCatchK`, `lazyNdK`: simplify the first computation of a sequence, and what follows only when its result is known.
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

/-- **Lazy unfolding under `run'`**: on `x.run' o m` (`x` is argument `i` of `e`), advance the code `x` by one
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

/-- **Lazy continuations**: on `bindK r k`, simplify only the first computation `r`, then apply the rules for its result (`bindK_ok`,
`bindK_error`, `bindK_ite`, …). If none applies (`r` is stuck, e.g. on a symbolic value), stop: `simp` does not visit `k`. Without this,
continuations were simplified generically (with bound variables for results not computed yet) each time a `bindK` was revisited. -/
simproc_decl lazyBindK (MachineM.bindK _ _) := fun e => do
  unless e.isAppOfArity ``MachineM.bindK 5 do return .continue
  lazyK e 3

/-- `lazyK` on `catchK` (see `lazyBindK`). -/
simproc_decl lazyCatchK (MachineM.catchK _ _) := fun e => do
  unless e.isAppOfArity ``MachineM.catchK 4 do return .continue
  lazyK e 2

/-- `lazyK` on `NdMemM.ndK r m k` (`{M} [Memory M] {σ α β} r m k`). -/
simproc_decl lazyNdK (NdMemM.ndK _ _ _) := fun e => do
  unless e.isAppOfArity ``NdMemM.ndK 8 do return .continue
  lazyK e 5

initialize hooks.modify fun h => { h with
  simprocs := h.simprocs ++ #[``lazyRun', ``lazyMemRun', ``lazyNdMemRun', ``lazyBindK, ``lazyCatchK, ``lazyNdK] }

end MiniRust.Simprocs
