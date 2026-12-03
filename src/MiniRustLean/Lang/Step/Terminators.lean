import MiniRustLean.Lang.Step.Intrinsics

/-!
# Terminators

Port of `upstream/minirust/spec/lang/step/terminators.md`.

`check_abi_compatibility` and `create_frame` are in `Lang/Step/Intrinsics.lean` (`Spawn` needs
them).

Map equality: libspecr's `Map` equality ignores order, so `tagger`s are compared with
`Map.beqUnordered` (and `Discriminator`s with `Discriminator.beq`, spec/lang/types.md).
-/

namespace MiniRust
variable {M : Type} [Memory M]

namespace Machine

/-- `Machine::jump_to_block`. -/
def jump_to_block (block : BbName) : MachineM M Unit :=
  tryMutateCurFrame fun frame => pure ((), frame.jumpToBlock block)

/-- `Machine::prepare_for_inplace_passing`. -/
def prepare_for_inplace_passing (place : Plc M) (ty : Ty) : MachineM M Unit := do
  let size ← liftResult (ty.expectSize "WF ensures arguments and return types are sized")
  let align ← liftResult (ty.expectAlign "WF ensures arguments and return types are sized")
  memDeinit place.ptr.thin_pointer size align

/-- `Machine::eval_argument`. -/
def eval_argument : ArgumentExpr → MachineM M ((Val M) × Ty)
  | .ByValue value => eval_value value
  | .InPlace place => do
    let (place, ty) ← eval_place place
    -- Fetch the actual value, WF ensures all Call arguments are sized.
    let value ← place_load place ty
    -- Make sure we can use it in-place.
    prepare_for_inplace_passing place ty
    pure (value, ty)

/-- `Machine::eval_call`. -/
def eval_call (callee : Function) (caller_conv : CallingConvention) (arguments : List ((Val M) × Ty))
    (caller_ret : (Plc M) × Ty) (next_block unwind_block : Option BbName) : MachineM M Unit := do
  let (caller_ret_place, caller_ret_ty) := caller_ret
  -- Set up the stack frame.
  let stack_pop_action :=
    StackPopAction.BackToCaller next_block unwind_block caller_ret_place.ptr.thin_pointer
  let frame ← create_frame callee stack_pop_action caller_conv caller_ret_ty arguments
  -- Push new stack frame, so it is executed next.
  pushFrame frame

/-- `Machine::terminate_active_thread`. -/
def terminate_active_thread : MachineM M Unit := do
  let active := (← get).active_thread
  -- The main thread may not terminate, it must call the `Exit` intrinsic.
  if active == 0 then throwUB "the start function must not return"
  mutateActiveThread fun t => { t with state := .Terminated }
  -- All threads that waited to join this thread get synchronized and enabled again.
  modify fun m =>
    let joiners := (List.range m.threads.length).filter fun i =>
      (m.threads[i]?.map (·.state)) == some (.BlockedOnJoin active)
    { m with
      synchronized_threads := m.synchronized_threads ++ joiners
      threads := m.threads.mapIdx fun i t =>
        if joiners.contains i then { t with state := .Enabled } else t }

/-- Deallocate all locals of a popped frame (`while let Some(local) = frame.locals.keys().next()`). -/
def deallocate_locals (frame : StackFrame M) : MachineM M Unit := do
  let mut frame := frame
  for local_ in frame.locals.keys do
    frame ← storage_dead frame local_

/-- `Machine::eval_terminator` (spec/lang/step/terminators.md). -/
def eval_terminator : Terminator → MachineM M Unit
  | .Goto block_name => jump_to_block block_name
  | .Switch value cases fallback => do
    let (.Int value, _) ← eval_value value | specPanic "switch on a non-integer"
    let next := (cases.get? value).getD fallback
    jump_to_block next
  | .Unreachable => throwUB "reached unreachable code"
  | .Call callee caller_conv arguments ret_expr next_block unwind_block => do
    -- First evaluate the return place. (Left-to-right!)
    let (ret_place, ret_ty) ← eval_place ret_expr
    -- Make sure we can use it in-place.
    prepare_for_inplace_passing ret_place ret_ty
    -- Then evaluate the function that will be called.
    let (callee_val, _) ← eval_value callee
    let callee ← liftResult ((← get).fn_from_ptr callee_val)
    -- Then evaluate the arguments.
    let arguments ← arguments.mapM eval_argument
    eval_call callee caller_conv arguments (ret_place, ret_ty) next_block unwind_block
  | .Return => do
    let frame ← popFrame
    -- Load the return value at the callee (source) type.
    let callee_ty ← unwrapOr "return local does not exist" (frame.func.locals.get? frame.func.ret)
    let align ← liftResult (callee_ty.expectAlign "the return value is a local and thus sized")
    let ret_ptr ← unwrapOr "return local is not live" (frame.locals.get? frame.func.ret)
    let ret_val ← typed_load ret_ptr callee_ty align .None
    -- Deallocate everything.
    deallocate_locals frame
    -- Inform the memory model that this call has ended.
    memEndCall frame.extra
    -- Perform the stack pop action.
    match frame.stack_pop_action with
    | .BottomOfStack =>
      -- Only the bottom frame in a stack has no caller. The thread must terminate now.
      terminate_active_thread
    | .BackToCaller next_block _ caller_ret_ptr => do
      -- There must be a caller.
      let t ← liftResult (← get).activeThread
      if t.stack.isEmpty then specPanic "Return: there must be a caller"
      -- Store the return value where the caller wanted it.
      typed_store caller_ret_ptr ret_val callee_ty align .None
      -- Jump to where the caller wants us to jump.
      match next_block with
      | some next_block => jump_to_block next_block
      | none => throwUB "return from a function where caller did not specify next block"
  | .StartUnwind unwind_payload unwind_block => do
    let (.Ptr unwind_payload, .Ptr (.Raw .None)) ← eval_value unwind_payload
      | specPanic "StartUnwind: the unwind payload is not a raw pointer"
    mutateActiveThread fun t =>
      { t with unwind_payloads := unwind_payload.thin_pointer :: t.unwind_payloads }
    jump_to_block unwind_block
  | .StopUnwind block_name => do
    let t ← liftResult (← get).activeThread
    match t.unwind_payloads with
    | _ :: rest => mutateActiveThread fun t => { t with unwind_payloads := rest }
    | [] => throwUB "StopUnwind: the payload stack is empty"
    jump_to_block block_name
  | .ResumeUnwind => do
    let frame ← popFrame
    -- Deallocate everything.
    deallocate_locals frame
    -- Inform the memory model that this call has ended.
    memEndCall frame.extra
    -- Perform the stack pop action.
    match frame.stack_pop_action with
    | .BottomOfStack =>
      throwUB "the function at the bottom of the stack must not unwind"
    | .BackToCaller _ unwind_block _ =>
      match unwind_block with
      | some unwind_block => jump_to_block unwind_block
      | none =>
        throwUB "unwinding from a function where the caller did not specify an unwind_block"
  | .Intrinsic intrinsic arguments ret_expr next_block => do
    -- First evaluate return place (left-to-right evaluation).
    let (ret_place, ret_ty) ← eval_place ret_expr
    -- Evaluate all arguments.
    let arguments ← arguments.mapM eval_value
    -- Run the actual intrinsic.
    let value ← eval_intrinsic intrinsic arguments ret_ty
    -- Store return value.
    place_store ret_place value ret_ty
    -- Jump to next block.
    match next_block with
    | some next_block => jump_to_block next_block
    | none => throwUB "return from an intrinsic where caller did not specify next block"

end Machine
end MiniRust
