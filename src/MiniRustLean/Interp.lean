import MiniRustLean.Lang.Run
import MiniRustLean.Mem.Basic

/-!
# The interpreter

`interp` is the one interpreter of this project: the test harness runs it and the theorems are
about it. It runs `Machine::new` and then `Machine::step` until the machine stops, at most
`fuel` times. (`tooling/miniutil/src/run.rs` runs the same loop without a bound.)
-/

namespace MiniRust
variable {M : Type} [Memory M]

/-- Run at most `fuel` steps; `Outcome.outOfFuel` when the fuel runs out. -/
def runSteps : Nat → MachineM M Unit
  | 0 => throwThe Outcome .outOfFuel
  | fuel + 1 => do
    Machine.step
    runSteps fuel

/-- The whole run: initialise the machine, then step. It always ends with an exception (the
machine only stops by throwing), so its result is the outcome. -/
def runProgram (fuel : Nat) : MachineM M Unit := do
  Machine.init
  runSteps fuel

/-- Turn the result of a run into an outcome. `runProgram` never returns normally; if it did,
that would be reported as a spec panic. -/
def toOutcome : Except Outcome Unit → Outcome
  | .error o => o
  | .ok () => .specPanic "the machine returned without stopping"

/-- **The interpreter.** Run `prog` on the memory model `M` with its parameters `params` (the
basic model: `interp BasicMemory ()`), with at most `fuel` steps, resolving non-determinism
with `oracle`. Returns the outcome and the final machine state (stdout is
`(interp …).2.stdout`). -/
def interp (M : Type) [Memory M] (params : Memory.Params M) (fuel : Nat) (prog : Program)
    (oracle : Oracle) : Outcome × Machine M :=
  let (r, m) := ((runProgram fuel).run oracle).run (Machine.empty prog params) |>.run
  (toOutcome r, m)

end MiniRust
