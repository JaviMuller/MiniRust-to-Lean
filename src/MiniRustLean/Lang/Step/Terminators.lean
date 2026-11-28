import MiniRustLean.Lang.Step.Intrinsics

/-!
# Terminators

Port of `upstream/minirust/spec/lang/step/terminators.md`.

Map equality: libspecr's `Map` equality ignores order. Where the spec compares maps
(`tagger`, the `children` of a `Discriminator`), this module compares them as unordered maps.
-/

namespace MiniRust

/-- libspecr `Map` equality (order-independent), for maps with unique keys. -/
def Map.beqUnordered {K V : Type} [BEq K] [BEq V] (a b : Map K V) : Bool :=
  a.length == b.length && a.all (fun (k, v) => match Map.get? b k with
    | some v' => v == v'
    | none => false)

/-- libspecr equality on `Discriminator` (its `children` map compared without order). -/
def Discriminator.specEq : Discriminator → Discriminator → Bool
  | .Known a, .Known b => a == b
  | .Invalid, .Invalid => true
  | .Branch o1 t1 f1 c1, .Branch o2 t2 f2 c2 =>
    o1 == o2 && t1 == t2 && specEq f1 f2 && c1.length == c2.length &&
      c1.attach.all (fun ⟨(r, d), _⟩ => match List.lookup r c2 with
        | some d' => specEq d d'
        | none => false)
  | _, _ => false
termination_by d => sizeOf d
decreasing_by
  all_goals simp_wf
  · omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ c1›
    simp at this
    omega

/-- `check_abi_compatibility` (spec/lang/step/terminators.md). -/
def check_abi_compatibility : Ty → Ty → Bool
  | .Int caller_ty, .Int callee_ty => caller_ty == callee_ty
  | .Bool, .Bool => true
  | .Ptr caller_ty, .Ptr callee_ty => caller_ty.meta_kind == callee_ty.meta_kind
  | .Tuple caller_fields caller_head_layout _, .Tuple callee_fields callee_head_layout _ =>
    let (caller_size, caller_align) := caller_head_layout.head_size_and_align
    let (callee_size, callee_align) := callee_head_layout.head_size_and_align
    caller_fields.length == callee_fields.length &&
      (caller_fields.attach.zip callee_fields).all (fun (⟨(co, cty), _⟩, (eo, ety)) =>
        co == eo && check_abi_compatibility cty ety) &&
      caller_size == callee_size && caller_align == callee_align
  | .Array caller_elem caller_count, .Array callee_elem callee_count =>
    check_abi_compatibility caller_elem callee_elem && caller_count == callee_count
  | .Union caller_fields caller_chunks caller_size caller_align,
    .Union callee_fields callee_chunks callee_size callee_align =>
    caller_fields.length == callee_fields.length &&
      (caller_fields.attach.zip callee_fields).all (fun (⟨(co, cty), _⟩, (eo, ety)) =>
        co == eo && check_abi_compatibility cty ety) &&
      caller_chunks == callee_chunks && caller_size == callee_size && caller_align == callee_align
  | .Enum caller_variants caller_discriminant_ty caller_discriminator caller_size caller_align,
    .Enum callee_variants callee_discriminant_ty callee_discriminator callee_size callee_align =>
    caller_variants.length == callee_variants.length &&
      caller_variants.attach.all (fun ⟨(d, .mk caller_ty caller_tagger), _⟩ =>
        match List.lookup d callee_variants with
        | some callee_variant =>
          check_abi_compatibility caller_ty callee_variant.ty &&
            Map.beqUnordered caller_tagger callee_variant.tagger
        | none => false) &&
      caller_discriminator.specEq callee_discriminator &&
      caller_discriminant_ty == callee_discriminant_ty &&
      caller_size == callee_size && caller_align == callee_align
  | _, _ => false
termination_by caller => sizeOf caller
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_field_lt (by assumption); omega)
    | (have := sizeOf_variant_ty_lt (by assumption); omega)

namespace Machine

/-- `Machine::jump_to_block`. -/
def jump_to_block (block : BbName) : MachineM Unit :=
  tryMutateCurFrame fun frame => pure ((), frame.jumpToBlock block)

/-- `Machine::prepare_for_inplace_passing`. -/
def prepare_for_inplace_passing (place : Plc) (ty : Ty) : MachineM Unit := do
  let size ← liftResult (ty.expectSize "WF ensures arguments and return types are sized")
  let align ← liftResult (ty.expectAlign "WF ensures arguments and return types are sized")
  memDeinit place.ptr.thin_pointer size align

/-- `Machine::eval_argument`. -/
def eval_argument : ArgumentExpr → MachineM (Val × Ty)
  | .ByValue value => eval_value value
  | .InPlace place => do
    let (place, ty) ← eval_place place
    -- Fetch the actual value, WF ensures all Call arguments are sized.
    let value ← place_load place ty
    -- Make sure we can use it in-place.
    prepare_for_inplace_passing place ty
    pure (value, ty)

/-- `Machine::create_frame`. -/
def create_frame (func : Function) (stack_pop_action : StackPopAction)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty) (caller_args : List (Val × Ty)) :
    MachineM StackFrame := do
  let mut frame : StackFrame :=
    { func, locals := [], stack_pop_action, next_block := func.start, next_stmt := 0 }
  -- Allocate all the initially live locals.
  frame ← storage_live frame func.ret
  for arg_local in func.args do
    frame ← storage_live frame arg_local
  -- Check calling convention.
  if caller_conv != func.calling_convention then
    throwUB "call ABI violation: calling conventions are not the same"
  -- Check return place compatibility.
  let callee_ret_ty ← unwrapOr "return local does not exist" (func.locals.get? func.ret)
  if !check_abi_compatibility caller_ret_ty callee_ret_ty then
    throwUB "call ABI violation: return types are not compatible"
  -- Pass arguments and check their compatibility.
  if func.args.length != caller_args.length then
    throwUB "call ABI violation: number of arguments does not agree"
  for (callee_local, (caller_val, caller_ty)) in func.args.zip caller_args do
    let callee_ty ← unwrapOr "argument local does not exist" (func.locals.get? callee_local)
    if !check_abi_compatibility caller_ty callee_ty then
      throwUB "call ABI violation: argument types are not compatible"
    let align ← liftResult (caller_ty.expectAlign "WF ensures function arguments are sized")
    let ptr ← unwrapOr "argument local is not live" (frame.locals.get? callee_local)
    -- The local is freshly allocated so there should be no reason the store can fail.
    tryCatch (typed_store ptr caller_val caller_ty align .None)
      (fun _ => specPanic "create_frame: storing an argument failed")
  pure frame

/-- `Machine::eval_call`. -/
def eval_call (callee : Function) (caller_conv : CallingConvention) (arguments : List (Val × Ty))
    (caller_ret : Plc × Ty) (next_block unwind_block : Option BbName) : MachineM Unit := do
  let (caller_ret_place, caller_ret_ty) := caller_ret
  -- Set up the stack frame.
  let stack_pop_action :=
    StackPopAction.BackToCaller next_block unwind_block caller_ret_place.ptr.thin_pointer
  let frame ← create_frame callee stack_pop_action caller_conv caller_ret_ty arguments
  -- Push new stack frame, so it is executed next.
  pushFrame frame

/-- `Machine::terminate_active_thread`. -/
def terminate_active_thread : MachineM Unit := do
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
def deallocate_locals (frame : StackFrame) : MachineM Unit := do
  let mut frame := frame
  for local_ in frame.locals.keys do
    frame ← storage_dead frame local_

/-- `Machine::eval_terminator` (spec/lang/step/terminators.md). -/
def eval_terminator : Terminator → MachineM Unit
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
    -- Inform the memory model that this call has ended (no-op for the basic model).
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
