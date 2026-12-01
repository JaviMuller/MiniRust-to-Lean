import MiniRustLean.Proof.Exec
import MiniRustLean.Proof.Unfold

/-!
# The fixed part of a machine step, proved once (plan step 4.2)

`Machine.step` begins with work that is the same for every statement: the deadlock check, the
data-race reset, the choice of the active thread (an oracle `pick`), the lookup of the current
frame and block; and it ends with the data-race check. Symbolic execution used to unfold all of
it on every step. `step_run'_single` does it once and for all for a machine with one enabled
thread (every program without `spawn`): `step` is "the oracle answers `0`, then `stepBody`",
where `stepBody` is literally the rest of `step` (the statement or terminator, then the
data-race check).

Measured on step 3 of `print42` (one process, same goal): 18.5 s with the old `simp` call,
6.9 s after rewriting with this lemma first, 1.5 s together with `simp only` (4.1).
-/

namespace MiniRust
open Machine

/-- The part of `Machine.step` after the active frame is known: the statement or terminator, then
the data-race check against the previous step. -/
def stepBody (f : StackFrame) (b : BasicBlock) (prev : List ThreadId × List Access) :
    MachineM Unit := do
  if f.next_stmt == b.statements.length then
    eval_terminator b.terminator
  else
    let stmt ← unwrapOr "statement index out of range" b.statements[f.next_stmt]?
    eval_statement stmt
    tryMutateCurFrame fun frame => pure ((), { frame with next_stmt := frame.next_stmt + 1 })
  let m ← get
  liftResult (m.mem.check_data_races m.active_thread prev)

attribute [minirust_unfold] stepBody

/-- **`Machine.step` with one thread**: the deadlock check, the data-race reset, the thread
choice (the oracle must answer `0`), the frame and block lookup are done once and for all. -/
theorem step_run'_single (o : Oracle) (m : Machine) (t : Thread) (f : StackFrame)
    (rest : List StackFrame) (b : BasicBlock)
    (hth : m.threads = [t]) (hen : t.state = .Enabled) (hst : t.stack = f :: rest)
    (hact : m.active_thread = 0) (hb : f.func.blocks.get? f.next_block = some b) :
    Machine.step.run' o m =
      let m1 : Machine := { m with mem := m.mem.reset_accesses.2, choices := m.choices + 1 }
      let x := o.pick m.choices { start := 0, «end» := 1, divisor := 1 } 0 (fun id =>
        if id < 0 then false else
        match m.threads[id.toNat]? with
        | some thread => thread.state == .Enabled
        | none => false)
      if x = 0 then (stepBody f b (m.synchronized_threads ++ [0], m.mem.accesses)).run' o m1
      else (.error (.noBehavior s!"oracle answer {x} is not a valid choice"), m1) := by
  have hlen : m.threads.length = 1 := by simp [hth]
  have hany : m.threads.any (fun t => t.state == .Enabled) = true := by simp [hth, hen]
  have hp : (fun id : Int => if id < 0 then false else
      match m.threads[id.toNat]? with
      | some thread => thread.state == .Enabled
      | none => false) 0 = true := by simp [hth, hen]
  simp only [Machine.step, MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, hany,
    Bool.not_true, Bool.false_eq_true, ite_false, reset_data_race_tracking, MachineM.run'_set,
    MachineM.run'_pure, ConcurrentMemory.reset_accesses, hlen, hact]
  rw [show ((1 : Nat) : Int) = 1 from rfl, show ((0 : Nat) : Int) = 0 from rfl,
    MachineM.run'_pick_zero]
  dsimp only
  rw [MachineM.bindK_ite]
  refine ite_congr (propext (and_iff_left_of_imp (fun _ => by simp [hth, hen])))
    (fun _ => ?_) (fun _ => rfl)
  simp only [MachineM.bindK_ok, MachineM.run'_modify, MachineM.run'_bind, getCurFrame,
    MachineM.run'_get, MachineM.run'_liftResult, curFrame, activeThread, Thread.curFrame, hth, hst,
    hb, unwrapOr, stepBody, Int.toNat_zero, List.getElem?_cons_zero, MachineM.run'_pure, hact]
  simp only [pure_bind, hst, MachineM.bindK_ok, MachineM.run'_pure, hb, except_pure, except_bind_ok]

end MiniRust
