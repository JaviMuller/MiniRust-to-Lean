import Lean

/-!
# Looking at a proof while it runs

Options that show what the stepping tactics do, and where a long proof spends its time and memory (`docs/PERFORMANCE.md`, "Measuring").
They change no proof.
-/

/-- Print every `omega` call of the symbolic executor's simprocs (time, number of facts, result,
the proposition) to stderr: what the `omega` share of a step's profile is spent on. -/
register_option minirust.traceOmega : Bool := {
  defValue := false
  descr := "print every omega call of the minirust simprocs (time, facts, result, proposition)"
}

/-- Log the CPU time of every symbolic-execution `simp` call (`minirust_exec`), with the size
of the goal, as `MINIRUST_EXEC <ms> ms, goal <n> nodes`. -/
register_option minirust.profileSteps : Bool := {
  defValue := false
  descr := "log the time of every minirust_exec simp call"
}

/-- Run `simp?` instead of `simp` in `minirust_exec`, so that the lemmas each step uses are
reported, to collect the curated simp set. -/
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

namespace MiniRust.Simprocs
open Lean Meta

/-- A mutable cell per thread. Lean elaborates the theorems of a file in parallel, each proof in
its own task, and a task runs on one thread from start to end; the state of one symbolic step
(`omegaFacts`, `omegaCands`, `omegaStats`) is kept per thread, so parallel proofs
neither see each other's state nor wait for each other. (A global state behind a mutex held for the whole
`simp` of a step can deadlock two proofs of the same program: one holds the mutex while its `simp` waits for
work of the other, blocked on it.) -/
structure ThreadRef (α : Type) where
  cells : IO.Ref (Std.HashMap UInt64 α)
  init : α

instance {α : Type} [Inhabited α] : Nonempty (ThreadRef α) :=
  ⟨⟨Classical.ofNonempty, default⟩⟩

def ThreadRef.new {α : Type} (init : α) : BaseIO (ThreadRef α) := do
  return { cells := ← IO.mkRef {}, init }

/-- This thread's value. -/
def ThreadRef.get {α : Type} (r : ThreadRef α) : BaseIO α := do
  let t ← IO.getTID
  return (← r.cells.get).getD t r.init

def ThreadRef.set {α : Type} (r : ThreadRef α) (a : α) : BaseIO Unit := do
  let t ← IO.getTID
  r.cells.modify (·.insert t a)

def ThreadRef.modify {α : Type} (r : ThreadRef α) (f : α → α) : BaseIO Unit := do
  let t ← IO.getTID
  r.cells.modify fun m => m.insert t (f (m.getD t r.init))

/-- Append `line` to the file named by `MINIRUST_PROFILE_FILE`, if set, at once: Lean shows
messages only when a declaration is done, so a run stopped by a time or memory limit
(`scripts/capped.sh`) shows nothing; the file says how far it got. -/
def profileAppend (line : String) : IO Unit := do
  if let some path ← IO.getEnv "MINIRUST_PROFILE_FILE" then
    try
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn line
      h.flush
    catch _ => pure ()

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

/-- The resident memory of this process in MB (`/proc/self/statm`, 4 KiB pages; 0 where
unavailable): for `minirust.profileSteps`, to find the steps whose terms blow up. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    match (s.splitOn " ")[1]? with
    | some pages => return pages.toNat! * 4096 / 1048576
    | none => return 0
  catch _ => return 0

end MiniRust.Simprocs
