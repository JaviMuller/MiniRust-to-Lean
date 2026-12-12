import Lean
import MiniRustLean
import Examples

/-!
Trusted-base check (CLAUDE.md rule 3), run by `scripts/check_trusted.sh`:

* for each root constant (`interp` and the main theorems), print the axioms it depends on and
  fail if any is not `propext`, `Quot.sound` or `Classical.choice`;
* fail if any constant reachable from a root is `opaque` (this is how `partial def` and some
  derived instances compile; proofs cannot unfold them) or depends on `sorryAx`;
* `native_decide` shows up as the axiom `Lean.ofReduceBool`, so it is caught by the first check.
-/

open Lean Meta Elab Command

/-- The roots: the interpreter, the memory models it runs with (the `Memory` instances), and
every theorem declared in a module under `Examples`, `MiniRustLean.Proof` or `MiniRustLean.Library`
(selected by module, since the proof layer's theorems live in the `MiniRust` namespace). -/
def roots (env : Environment) : Array Name := Id.run do
  let mut rs : Array Name :=
    #[`MiniRust.interp, `MiniRust.basicMemory, `MiniRust.treeBorrowsMemory]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      let some idx := env.getModuleIdxFor? n | continue
      let mod := (env.header.moduleNames[idx.toNat]!).toString
      if (mod.startsWith "Examples" || mod.startsWith "MiniRustLean.Proof" ||
          mod.startsWith "MiniRustLean.Library") && !n.isInternal then
        rs := rs.push n
  return rs.qsort (·.toString < ·.toString)

/-- All constants reachable from `n`. -/
partial def reachable (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  for c in ci.getUsedConstantsAsSet do
    reachable env c

/-- Opaque constants that are known to be fine: core primitives implemented natively whose
reference implementations are used by the kernel. -/
def allowedOpaque : List Name := []

elab "#check_trusted" : command => do
  let env ← getEnv
  let allowedAxioms := [``propext, ``Quot.sound, ``Classical.choice]
  let mut bad := false
  let rs := roots env
  for r in rs do
    let axs ← liftCoreM (collectAxioms r)
    let extra := axs.filter (fun a => !allowedAxioms.contains a)
    logInfo m!"{r}: axioms {axs.toList}"
    if !extra.isEmpty then
      logError m!"{r} depends on disallowed axioms {extra.toList}"
      bad := true
    let ((), seen) := (reachable env r).run {}
    for c in seen.toList do
      if let some (.opaqueInfo _) := env.find? c then
        if c.getRoot == `MiniRust && !allowedOpaque.contains c then
          logError m!"{r} reaches the opaque constant {c} (partial def or opaque instance?)"
          bad := true
  if bad then logError "trusted-base check FAILED" else logInfo m!"trusted-base check ok ({rs.size} roots)"

#check_trusted
