import MiniRustLean.Lang.Step.Terminators

/-!
# MiniRust abstract machine: initial state and transition function

Port of the second part of `upstream/minirust/spec/lang/machine.md`: `Machine::new`,
`Machine::step` and the helpers that need the evaluation functions (`new_thread`,
`reset_data_race_tracking`).

`Machine::new` runs inside `MachineM`, starting from `Machine.empty prog`, so that every run
has a machine state (even when `new` fails).

Not ported yet: `prog.check_wf()` (spec/lang/well-formed.md); see `docs/DEVIATIONS.md`.
-/

namespace MiniRust
namespace Machine

/-- `Machine::new_thread`: create a new thread whose first frame calls `func` with `args`. -/
def new_thread (func : Function) (args : List (Val × Ty)) : MachineM ThreadId := do
  -- The bottom of a stack must have a 1-ZST return type.
  let init_frame ← create_frame func .BottomOfStack .C unit_type args
  let thread : Thread := { state := .Enabled, stack := [init_frame], unwind_payloads := [] }
  let m ← get
  let thread_id := m.threads.length
  set { m with threads := m.threads ++ [thread] }
  pure thread_id

/-- `Machine::new` (spec/lang/machine.md), run on `Machine.empty prog`. -/
def init : MachineM Unit := do
  let prog := (← get).prog
  -- `prog.check_wf::<M::T>()?` is not ported yet (docs/DEVIATIONS.md).
  -- Allocate every global.
  for (global_name, global) in prog.globals do
    let alloc ← memAllocate .Global global.bytes.length global.align
    modify fun m => { m with global_ptrs := m.global_ptrs.insert global_name alloc }
  -- Fill the allocations.
  for (global_name, global) in prog.globals do
    let mut bytes : List Byte := global.bytes.map fun
      | some x => .Init x none
      | none => .Uninit
    let global_ptrs := (← get).global_ptrs
    for (i, relocation) in global.relocations do
      let target ← unwrapOr "relocation to unknown global" (global_ptrs.get? relocation.name)
      let ptr := target.wrapping_offset T relocation.offset
      let encoded_ptr ← liftResult (encode_ptr ptr)
      bytes := writeSubsliceAtIndex bytes i encoded_ptr
    -- This cannot fail, we just allocated that memory above.
    let ptr ← unwrapOr "global was allocated" (global_ptrs.get? global_name)
    tryCatch (memStore ptr bytes global.align .None)
      (fun _ => specPanic "storing a global cannot fail")
  -- Allocate functions.
  for (fn_name, _) in prog.functions do
    let alloc ← memAllocate .Function 0 1
    modify fun m => { m with fn_ptrs := m.fn_ptrs.insert fn_name alloc }
  -- Allocate vtables.
  for (vtable_name, _) in prog.vtables do
    let alloc ← memAllocate .VTable 0 1
    modify fun m => { m with vtable_ptrs := m.vtable_ptrs.insert vtable_name alloc }
  -- Create initial thread.
  let start_fn ← unwrapOr "start function does not exist" (prog.functions.get? prog.start)
  let _ ← new_thread start_fn []

/-- `Machine::reset_data_race_tracking`. -/
def reset_data_race_tracking : MachineM (List ThreadId × List Access) := do
  let m ← get
  -- Every thread is always synchronized with itself.
  let prev_sync := m.synchronized_threads ++ [m.active_thread]
  let (prev_accesses, mem) := m.mem.reset_accesses
  set { m with mem }
  pure (prev_sync, prev_accesses)

/-- `Machine::step` (spec/lang/machine.md): run one statement or terminator of some enabled
thread. Call it in a loop until it throws. -/
def step : MachineM Unit := do
  let m ← get
  if !m.threads.any (fun t => t.state == .Enabled) then throwDeadlock
  -- Reset the data race tracking *before* we change `active_thread`.
  let prev_step_information ← reset_data_race_tracking
  -- Update current thread.
  let m ← get
  let distr : IntDistribution := { start := 0, «end» := m.threads.length, divisor := 1 }
  let active ← MonadPick.pick distr m.active_thread (fun id =>
    if id < 0 then false else
    match m.threads[id.toNat]? with
    | some thread => thread.state == .Enabled
    | none => false)
  modify fun m => { m with active_thread := active.toNat }
  -- Execute this step.
  let frame ← getCurFrame
  let block ← unwrapOr "basic block does not exist" (frame.func.blocks.get? frame.next_block)
  if frame.next_stmt == block.statements.length then
    -- It is the terminator. Evaluating it will update `frame.next_block` and `frame.next_stmt`.
    eval_terminator block.terminator
  else
    -- Bump up PC, evaluate this statement.
    let stmt ← unwrapOr "statement index out of range" block.statements[frame.next_stmt]?
    eval_statement stmt
    tryMutateCurFrame fun frame => pure ((), { frame with next_stmt := frame.next_stmt + 1 })
  -- Check for data races with the previous step.
  let m ← get
  liftResult (m.mem.check_data_races m.active_thread prev_step_information)

end Machine
end MiniRust
