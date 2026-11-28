import MiniRustLean.Lang.Run

/-!
# The interpreter

`interp` is the one interpreter of this project: the test harness runs it and the theorems are
about it. It runs `Machine::new` and then `Machine::step` until the machine stops, at most
`fuel` times. (`tooling/miniutil/src/run.rs` runs the same loop without a bound.)
-/

namespace MiniRust

/-- Run at most `fuel` steps; `Outcome.outOfFuel` when the fuel runs out. -/
def runSteps : Nat → MachineM Unit
  | 0 => throwThe Outcome .outOfFuel
  | fuel + 1 => do
    Machine.step
    runSteps fuel

/-- The whole run: initialise the machine, then step. It always ends with an exception (the
machine only stops by throwing), so its result is the outcome. -/
def runProgram (fuel : Nat) : MachineM Unit := do
  Machine.init
  runSteps fuel

/-- Turn the result of a run into an outcome. `runProgram` never returns normally; if it did,
that would be reported as a spec panic. -/
def toOutcome : Except Outcome Unit → Outcome
  | .error o => o
  | .ok () => .specPanic "the machine returned without stopping"

/-- **The interpreter.** Run `prog` with at most `fuel` steps, resolving non-determinism with
`oracle`. Returns the outcome and the final machine state (stdout is `(interp …).2.stdout`). -/
def interp (fuel : Nat) (prog : Program) (oracle : Oracle) : Outcome × Machine :=
  let (r, m) := ((runProgram fuel).run oracle).run (Machine.empty prog) |>.run
  (toOutcome r, m)

end MiniRust
