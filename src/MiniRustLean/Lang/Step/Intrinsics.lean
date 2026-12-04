import MiniRustLean.Lang.Step.Statements

/-!
# Intrinsics

Port of `upstream/minirust/spec/lang/step/intrinsics.md`.

Also the lock operations of `upstream/minirust/spec/lang/step/locks.md`, and (because `Spawn`
needs them) `check_abi_compatibility`/`create_frame` (terminators.md) and `new_thread`
(machine.md). `PointerWithExposedProvenance` predicts the provenance through the oracle
(`IntPtrCast.int2ptr`, angelic `predict`: `docs/DECISIONS.md` 2026-12-04).
-/

namespace MiniRust
variable {M : Type} [Memory M]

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
      caller_discriminator == callee_discriminator &&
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

/-- `Machine::create_frame` (spec/lang/step/terminators.md). -/
def create_frame (func : Function) (stack_pop_action : StackPopAction M)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty) (caller_args : List ((Val M) × Ty)) :
    MachineM M (StackFrame M) := do
  let mut frame : StackFrame M :=
    { func, locals := [], stack_pop_action, next_block := func.start, next_stmt := 0,
      extra := Memory.new_call }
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

/-- `Machine::new_thread` (spec/lang/machine.md): create a new thread whose first frame calls `func` with `args`. -/
def new_thread (func : Function) (args : List ((Val M) × Ty)) : MachineM M ThreadId := do
  -- The bottom of a stack must have a 1-ZST return type.
  let init_frame ← create_frame func .BottomOfStack .C unit_type args
  let thread : Thread M := { state := .Enabled, stack := [init_frame], unwind_payloads := [] }
  let m ← get
  let thread_id := m.threads.length
  set { m with threads := m.threads ++ [thread] }
  pure thread_id


/-- `Machine::exit`. -/
def exit {α : Type} : MachineM M α := do
  -- Check for memory leaks.
  liftResult (← get).mem.leak_check
  -- No leak found -- good, stop the machine.
  throwMachineStop

/-- `Machine::eval_print`. -/
def eval_print (toStderr : Bool) (arguments : List ((Val M) × Ty)) : MachineM M Unit := do
  for (arg, _) in arguments do
    let s ← match arg with
      | .Int i => pure s!"{i}\n"
      | .Bool b => pure s!"{b}\n"
      | _ => throwUB "unsupported value for printing"
    if toStderr then modify fun m => { m with stderr := m.stderr ++ s }
    else modify fun m => { m with stdout := m.stdout ++ s }

/-- `Machine::load_raw_data` (RawEq). -/
def load_raw_data (ptr : Ptr M) (ptr_ty : PtrType) : MachineM M (List UInt8) := do
  let .Ref _ pointee := ptr_ty | throwUB "invalid argument to `RawEq` intrinsic: not a reference"
  let .Sized size align := pointee.layout
    | throwUB "invalid argument to `RawEq` intrinsic: unsized pointee"
  let bytes ← memLoad ptr.thin_pointer size align .None
  let some data := bytes.mapM AbstractByte.data
    | throwUB "invalid argument to `RawEq` intrinsic: byte is uninitialized"
  pure data

/-- `synchronized_threads.insert(id)` (a libspecr `Set`, kept as a list without duplicates). -/
def syncThread (id : ThreadId) : MachineM M Unit :=
  modify fun m => if m.synchronized_threads.contains id then m
    else { m with synchronized_threads := m.synchronized_threads ++ [id] }

/-- `Machine::spawn` (spec/lang/step/intrinsics.md). -/
def spawn (func : Function) (data_pointer : Val M) (data_ptr_ty : Ty) : MachineM M ThreadId := do
  -- Create the thread.
  let args := [(data_pointer, data_ptr_ty)]
  let thread_id ← new_thread func args
  -- This thread got synchronized because its existence started with this.
  syncThread thread_id
  pure thread_id

/-- `Machine::join` (spec/lang/step/intrinsics.md). The spec's `ThreadId` is an `Int`; a negative
id names no thread. -/
def join (thread_id : Int) : MachineM M Unit := do
  let m ← get
  let some thread := (if thread_id < 0 then none else m.threads[thread_id.toNat]?)
    | throwUB "`Join` intrinsic: join non existing thread"
  match thread.state with
  | .Terminated => pure ()
  | _ => mutateActiveThread fun t => { t with state := .BlockedOnJoin thread_id.toNat }

/-- `Machine::lock_create` (spec/lang/step/locks.md). -/
def lock_create : MachineM M Nat := do
  let m ← get
  let id := m.locks.length
  set { m with locks := m.locks ++ [LockState.Unlocked] }
  pure id

/-- `Machine::lock_acquire` (spec/lang/step/locks.md). -/
def lock_acquire (lock_id : Int) : MachineM M Unit := do
  let m ← get
  let active := m.active_thread
  let some lock := (if lock_id < 0 then none else m.locks[lock_id.toNat]?)
    | throwUB "acquiring non-existing lock"
  -- If the lock is not taken, the lock gets acquired by the current (active) thread.
  -- Otherwise, the active thread gets blocked.
  match lock with
  | .Unlocked => set { m with locks := m.locks.set lock_id.toNat (.LockedBy active) }
  | .LockedBy _ => mutateActiveThread fun t => { t with state := .BlockedOnLock lock_id.toNat }

/-- `Machine::lock_release` (spec/lang/step/locks.md). The test oracle's hint for the thread that
gets the lock is the first blocked thread. -/
def lock_release (lock_id : Int) : MachineM M Unit := do
  let m ← get
  let active := m.active_thread
  let some lock := (if lock_id < 0 then none else m.locks[lock_id.toNat]?)
    | throwUB "releasing non-existing lock"
  let lid := lock_id.toNat
  match lock with
  | .LockedBy thread_id =>
    if thread_id == active then
      let blocked (id : Int) : Bool :=
        if id < 0 then false else
        match m.threads[id.toNat]? with
        | some thread => thread.state == .BlockedOnLock lid
        | none => false
      -- If any thread is blocked waiting for this lock, we want to unblock one of those.
      if m.threads.any (fun thread => thread.state == .BlockedOnLock lid) then
        -- We pick the thread that gets the lock.
        let distr : IntDistribution := { start := 0, «end» := m.threads.length, divisor := 1 }
        let hint : Int := ((List.range m.threads.length).find? fun (i : Nat) => blocked (i : Int)).getD 0
        let acquirer_id ← MonadPick.pick distr hint blocked
        let acquirer := acquirer_id.toNat
        -- We unblock the selected thread.
        modify fun m => { m with threads := m.threads.modify acquirer fun t => { t with state := .Enabled } }
        -- The acquirer got synchronized because it got enabled by this thread.
        syncThread acquirer
        -- Rather than unlock and lock again we just change the lock owner.
        modify fun m => { m with locks := m.locks.set lid (.LockedBy acquirer) }
      else
        modify fun m => { m with locks := m.locks.set lid .Unlocked }
    else throwUB "releasing non-acquired lock"
  | _ => throwUB "releasing non-acquired lock"

/-- The value of an integer type as an integer (`let Value::Int(x) = v else { unreachable!() }`). -/
def expectInt (v : Val M) : MachineM M Int :=
  match v with
  | .Int i => pure i
  | _ => specPanic "a value of integer type is an integer"

/-- `Machine::eval_intrinsic` (spec/lang/step/intrinsics.md). -/
def eval_intrinsic (intrinsic : IntrinsicOp) (arguments : List ((Val M) × Ty)) (ret_ty : Ty) :
    MachineM M (Val M) :=
  match intrinsic with
  | .PointerExposeProvenance => do
    if arguments.length != 1 then
      throwUB "invalid number of arguments for `PointerExposeProvenance` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid argument for `PointerExposeProvenance` intrinsic: not a thin pointer"
    if !(ret_ty == .Int { signed := .Unsigned, size := T.PTR_SIZE }) then
      throwUB "invalid return type for `PointerExposeProvenance` intrinsic"
    modify fun m => { m with intptrcast := m.intptrcast.expose ptr }
    pure (.Int ptr.addr)
  | .PointerWithExposedProvenance => do
    if arguments.length != 1 then
      throwUB "invalid number of arguments for `PointerWithExposedProvenance` intrinsic"
    let (.Int addr, _) := arguments[0]!
      | throwUB "invalid argument for `PointerWithExposedProvenance` intrinsic: not an integer"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUB "invalid return type for `PointerWithExposedProvenance` intrinsic"
    if ret_ptr_ty.meta_kind != .None then
      throwUB "unsized pointee requested for `PointerWithExposedProvenance` intrinsic"
    let ptr ← (← get).intptrcast.int2ptr addr
    pure (.Ptr (ptr.widen none))
  | .Exit => exit
  | .Abort => throwAbort
  | .Assume => do
    if arguments.length != 1 then throwUB "invalid number of arguments for `Assume` intrinsic"
    let (.Bool b, _) := arguments[0]!
      | throwUB "invalid argument for `Assume` intrinsic: not a Boolean"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `Assume` intrinsic"
    if !b then throwUB "`Assume` intrinsic called on condition that is violated"
    pure unit_value
  | .PrintStdout => do
    if !(ret_ty == unit_type) then throwUB "invalid return type for `PrintStdout` intrinsic"
    eval_print false arguments
    pure unit_value
  | .PrintStderr => do
    if !(ret_ty == unit_type) then throwUB "invalid return type for `PrintStderr` intrinsic"
    eval_print true arguments
    pure unit_value
  | .Allocate => do
    if arguments.length != 2 then throwUB "invalid number of arguments for `Allocate` intrinsic"
    let (.Int size, _) := arguments[0]!
      | throwUB "invalid first argument to `Allocate` intrinsic: not an integer"
    let some size := Size.fromBytes? size
      | throwUB "invalid size for `Allocate` intrinsic: negative size"
    let (.Int align, _) := arguments[1]!
      | throwUB "invalid second argument to `Allocate` intrinsic: not an integer"
    let some align := Align.fromBytes? align
      | throwUB "invalid alignment for `Allocate` intrinsic: not a power of 2"
    let .Ptr ret_ptr_ty := ret_ty | throwUB "invalid return type for `Allocate` intrinsic"
    if ret_ptr_ty.meta_kind != .None then
      throwUB "unsized pointee requested for `Allocate` intrinsic"
    let alloc ← memAllocate .Heap size align
    pure (.Ptr (alloc.widen none))
  | .Deallocate => do
    if arguments.length != 3 then
      throwUB "invalid number of arguments for `Deallocate` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid first argument to `Deallocate` intrinsic: not a thin pointer"
    let (.Int size, _) := arguments[1]!
      | throwUB "invalid second argument to `Deallocate` intrinsic: not an integer"
    let some size := Size.fromBytes? size
      | throwUB "invalid size for `Deallocate` intrinsic: negative size"
    let (.Int align, _) := arguments[2]!
      | throwUB "invalid third argument to `Deallocate` intrinsic: not an integer"
    let some align := Align.fromBytes? align
      | throwUB "invalid alignment for `Deallocate` intrinsic: not a power of 2"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `Deallocate` intrinsic"
    memDeallocate ptr .Heap size align
    pure unit_value
  | .RawEq => do
    if arguments.length != 2 then throwUB "invalid number of arguments for `RawEq` intrinsic"
    if !(ret_ty == .Bool) then throwUB "invalid return type for `RawEq` intrinsic"
    let (left, l_ty) := arguments[0]!
    let (right, r_ty) := arguments[1]!
    if !(l_ty == r_ty) then
      throwUB "invalid arguments to `RawEq` intrinsic: types of arguments are not identical"
    let .Ptr left := left | throwUB "invalid first argument to `RawEq` intrinsic: not a pointer"
    let .Ptr right := right | throwUB "invalid second argument to `RawEq` intrinsic: not a pointer"
    let .Ptr l_ty := l_ty | throwUB "invalid argument type to `RawEq` intrinsic: not a pointer"
    let left_data ← load_raw_data left l_ty
    let right_data ← load_raw_data right l_ty
    pure (.Bool (left_data == right_data))
  | .GetUnwindPayload => do
    if arguments.length != 0 then
      throwUB "invalid number of arguments for `GetUnwindPayload` intrinsic"
    let .Ptr ret_ptr_ty := ret_ty | throwUB "invalid return type for `GetUnwindPayload` intrinsic"
    if ret_ptr_ty.meta_kind != .None then
      throwUB "invalid return type for `GetUnwindPayload` intrinsic"
    let thread ← liftResult (← get).activeThread
    let some thin_pointer := thread.unwind_payloads.head?
      | throwUB "GetUnwindPayload: the payload stack is empty"
    pure (.Ptr { thin_pointer, metadata := none })
  | .Spawn => do
    if arguments.length != 2 then throwUB "invalid number of arguments for `Spawn` intrinsic"
    let fn_ptr := arguments[0]!.1
    let func ← liftResult ((← get).fn_from_ptr fn_ptr)
    let (data_ptr, data_ptr_ty) := arguments[1]!
    let .Ptr _ := data_ptr_ty
      | throwUB "invalid second argument to `Spawn` intrinsic: not a pointer"
    let .Int _ := ret_ty | throwUB "invalid return type for `Spawn` intrinsic"
    let thread_id ← spawn func data_ptr data_ptr_ty
    pure (.Int thread_id)
  | .Join => do
    if arguments.length != 1 then throwUB "invalid number of arguments for `Join` intrinsic"
    let (.Int thread_id, _) := arguments[0]!
      | throwUB "invalid first argument to `Join` intrinsic: not an integer"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `Join` intrinsic"
    join thread_id
    pure unit_value
  | .AtomicStore => do
    if arguments.length != 2 then
      throwUB "invalid number of arguments for `AtomicStore` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid first argument to `AtomicStore` intrinsic: not a thin pointer"
    let (val, ty) := arguments[1]!
    let .Sized size _ := ty.layout T
      | throwUB "invalid second argument to `AtomicStore` intrinsic: unsized type"
    let some align := Align.fromBytes? size
      | throwUB "invalid second argument to `AtomicStore` intrinsic: size not power of two"
    if size > T.MAX_ATOMIC_SIZE then
      throwUB "invalid second argument to `AtomicStore` intrinsic: size too big"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `AtomicStore` intrinsic"
    typed_store ptr val ty align .Atomic
    pure unit_value
  | .AtomicLoad => do
    if arguments.length != 1 then
      throwUB "invalid number of arguments for `AtomicLoad` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid first argument to `AtomicLoad` intrinsic: not a thin pointer"
    let size ← liftResult (ret_ty.expectSize "WF ensures intrinsic return types are sized")
    let some align := Align.fromBytes? size
      | throwUB "invalid return type for `AtomicLoad` intrinsic: size not power of two"
    if size > T.MAX_ATOMIC_SIZE then
      throwUB "invalid return type for `AtomicLoad` intrinsic: size too big"
    -- `ret_ty` is ensured to be sized above.
    typed_load ptr ret_ty align .Atomic
  | .AtomicCompareExchange => do
    if arguments.length != 3 then
      throwUB "invalid number of arguments for `AtomicCompareExchange` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid first argument to `AtomicCompareExchange` intrinsic: not a thin pointer"
    let (current, curr_ty) := arguments[1]!
    if !(curr_ty == ret_ty) then
      throwUB "invalid second argument to `AtomicCompareExchange` intrinsic: not same type as return value"
    let (next, next_ty) := arguments[2]!
    if !(next_ty == ret_ty) then
      throwUB "invalid third argument to `AtomicCompareExchange` intrinsic: not same type as return value"
    let .Int _ := ret_ty
      | throwUB "invalid return type for `Intrinis::AtomicCompareExchange`: only works with integers"
    -- All integers are sized with a power of two size.
    let size ← liftResult (ret_ty.expectSize "`ret_ty` is an integer")
    let align ← unwrapOr "integer sizes are powers of two" (Align.fromBytes? size)
    if size > T.MAX_ATOMIC_SIZE then
      throwUB "invalid return type for `AtomicCompareExchange` intrinsic: size too big"
    -- The value at the location right now.
    let before ← typed_load ptr ret_ty align .Atomic
    -- If the expected before value at ptr is the current value, then we exchange it for the
    -- next value. (`current == before`: both are values of the integer type `ret_ty`.)
    if (← expectInt current) == (← expectInt before) then
      typed_store ptr next ret_ty align .Atomic
    else
      -- We do *not* do a store on a failing AtomicCompareExchange. This means that races
      -- between a non-atomic load and a failing AtomicCompareExchange are not considered UB!
      pure ()
    pure before
  | .AtomicFetchAndOp op => do
    if arguments.length != 2 then
      throwUB "invalid number of arguments for `AtomicFetchAndOp` intrinsic"
    let (.Ptr ⟨ptr, none⟩, _) := arguments[0]!
      | throwUB "invalid first argument to `AtomicFetchAndOp` intrinsic: not a thin pointer"
    let (other, other_ty) := arguments[1]!
    if !(other_ty == ret_ty) then
      throwUB "invalid second argument to `AtomicFetchAndOp` intrinsic: not same type as return value"
    let .Int int_ty := ret_ty
      | throwUB "invalid return type for `AtomicFetchAndOp` intrinsic: only works with integers"
    -- All integers are sized with a power of two size.
    let size ← liftResult (ret_ty.expectSize "`ret_ty` is an integer")
    let align ← unwrapOr "integer sizes are powers of two" (Align.fromBytes? size)
    if size > T.MAX_ATOMIC_SIZE then
      throwUB "invalid return type for `AtomicFetchAndOp` intrinsic: size too big"
    -- The value at the location right now.
    let previous ← typed_load ptr ret_ty align .Atomic
    -- Convert to integers.
    let other_int ← expectInt other
    let previous_int ← expectInt previous
    -- Perform operation.
    let next_int ← liftResult (eval_int_bin_op op previous_int other_int int_ty)
    -- Store it again.
    typed_store ptr (.Int next_int) ret_ty align .Atomic
    pure previous
  | .Lock .Create => do
    if arguments.length > 0 then
      throwUB "invalid number of arguments for `Create` lock intrinsic"
    let .Int _ := ret_ty | throwUB "invalid return type for `Create` lock intrinsic"
    let lock_id ← lock_create
    pure (.Int lock_id)
  | .Lock .Acquire => do
    if arguments.length != 1 then
      throwUB "invalid number of arguments for `Acquire` lock intrinsic"
    let (.Int lock_id, _) := arguments[0]!
      | throwUB "invalid first argument to `Acquire` lock intrinsic"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `Acquire` lock intrinsic"
    lock_acquire lock_id
    pure unit_value
  | .Lock .Release => do
    if arguments.length != 1 then
      throwUB "invalid number of arguments for `Release` lock intrinsic"
    let (.Int lock_id, _) := arguments[0]!
      | throwUB "invalid first argument to `Release` lock intrinsic"
    if !(ret_ty == unit_type) then throwUB "invalid return type for `Release` lock intrinsic"
    lock_release lock_id
    pure unit_value

end Machine
end MiniRust
