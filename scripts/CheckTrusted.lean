import Lean
import MiniRustLean
import MiniRustCore
import MiniRustEntry
import MiniRustTools
import MiniRustStd
import Examples

/-!
Trusted-base check (CLAUDE.md rule 3), run by `scripts/check_trusted.sh`.

The roots are `interp`, the memory models it runs with, and every theorem of the proof libraries and the examples. Everything that a root
depends on is visited once; the check fails if that includes

* an axiom other than `propext`, `Quot.sound` and `Classical.choice` (`sorry` is the axiom `sorryAx`, `native_decide` the axiom
  `Lean.ofReduceBool`);
* an `opaque` constant declared in one of our modules, private or not: this is how `partial def` and some derived instances compile, and
  proofs cannot unfold them.

A finding is reported with a chain of constants from a root to it.
-/

open Lean Meta Elab Command

/-- The libraries whose theorems are roots (selected by module, since most theorems live in the `MiniRust` namespace). -/
def rootModules : List String := ["Examples", "MiniRustCore", "MiniRustEntry", "MiniRustTools", "MiniRustStd"]

/-- The interpreter, the memory models and every theorem of `rootModules`. -/
def roots (env : Environment) : Array Name := Id.run do
  let mut rs : Array Name := #[`MiniRust.interp, `MiniRust.basicMemory, `MiniRust.treeBorrowsMemory]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      let some idx := env.getModuleIdxFor? n | continue
      let mod := (env.header.moduleNames[idx.toNat]!).toString
      if rootModules.any (fun l => mod.startsWith l) && !n.isInternal then rs := rs.push n
  return rs

/-- Is `n` declared in one of our modules (or in this file)? Told by the module and not by the name: private names start with `_private`. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => let mod := env.header.moduleNames[idx.toNat]!.toString
    mod.startsWith "MiniRust" || mod.startsWith "Examples"

/-- Everything reachable from `rs`: each constant with the one it was reached from (a root: itself). -/
def reachable (env : Environment) (rs : Array Name) : Std.HashMap Name Name := Id.run do
  let mut seen : Std.HashMap Name Name := {}
  let mut todo := #[]
  for r in rs do
    unless seen.contains r do
      seen := seen.insert r r
      todo := todo.push r
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet do
      unless seen.contains c do
        seen := seen.insert c n
        todo := todo.push c
  return seen

/-- How `n` was reached: the constants from a root to `n`. -/
def chain (seen : Std.HashMap Name Name) (n : Name) : List Name := Id.run do
  let mut path := [n]
  let mut cur := n
  while seen[cur]? != some cur && seen.contains cur do
    cur := seen[cur]!
    path := cur :: path
  return path

elab "#check_trusted" : command => do
  let env ← getEnv
  let rs := roots env
  let mut bad := false
  for r in rs do
    unless env.contains r do
      logError m!"the root {r} does not exist"
      bad := true
  let seen := reachable env rs
  let mut axs := #[]
  for (c, _) in seen do
    match env.find? c with
    | some (.axiomInfo _) =>
      axs := axs.push c
      unless [``propext, ``Quot.sound, ``Classical.choice].contains c do
        logError m!"disallowed axiom: {chain seen c}"
        bad := true
    | some (.opaqueInfo _) =>
      if isOurs env c then
        logError m!"opaque constant (partial def or opaque instance?): {chain seen c}"
        bad := true
    | _ => pure ()
  logInfo m!"axioms used: {axs.toList}"
  if bad then logError "trusted-base check FAILED"
  else logInfo m!"trusted-base check ok ({rs.size} roots, {seen.size} constants)"

#check_trusted
