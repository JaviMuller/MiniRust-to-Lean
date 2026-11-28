import MiniRustLean.Lang.Step.Statements

/-!
# Intrinsics

Port of `upstream/minirust/spec/lang/step/intrinsics.md`.

Not ported yet (reported as `unsupported`): `Spawn`, `Join`, the atomic intrinsics, `Lock`
(spec/lang/step/locks.md) and `PointerWithExposedProvenance` (needs the angelic `predict`).
-/

namespace MiniRust
namespace Machine

/-- `Machine::exit`. -/
def exit {α : Type} : MachineM α := do
  -- Check for memory leaks.
  liftResult (← get).mem.leak_check
  -- No leak found -- good, stop the machine.
  throwMachineStop

/-- `Machine::eval_print`. -/
def eval_print (toStderr : Bool) (arguments : List (Val × Ty)) : MachineM Unit := do
  for (arg, _) in arguments do
    let s ← match arg with
      | .Int i => pure s!"{i}\n"
      | .Bool b => pure s!"{b}\n"
      | _ => throwUB "unsupported value for printing"
    if toStderr then modify fun m => { m with stderr := m.stderr ++ s }
    else modify fun m => { m with stdout := m.stdout ++ s }

/-- `Machine::load_raw_data` (RawEq). -/
def load_raw_data (ptr : Ptr) (ptr_ty : PtrType) : MachineM (List UInt8) := do
  let .Ref _ pointee := ptr_ty | throwUB "invalid argument to `RawEq` intrinsic: not a reference"
  let .Sized size align := pointee.layout
    | throwUB "invalid argument to `RawEq` intrinsic: unsized pointee"
  let bytes ← memLoad ptr.thin_pointer size align .None
  let some data := bytes.mapM AbstractByte.data
    | throwUB "invalid argument to `RawEq` intrinsic: byte is uninitialized"
  pure data

/-- `Machine::eval_intrinsic` (spec/lang/step/intrinsics.md). -/
def eval_intrinsic (intrinsic : IntrinsicOp) (arguments : List (Val × Ty)) (ret_ty : Ty) :
    MachineM Val :=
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
    let ptr ← liftResult ((← get).intptrcast.int2ptr addr)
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
  | .Spawn => unsupported "intrinsic Spawn (threads)"
  | .Join => unsupported "intrinsic Join (threads)"
  | .AtomicStore => unsupported "intrinsic AtomicStore"
  | .AtomicLoad => unsupported "intrinsic AtomicLoad"
  | .AtomicCompareExchange => unsupported "intrinsic AtomicCompareExchange"
  | .AtomicFetchAndOp _ => unsupported "intrinsic AtomicFetchAndOp"
  | .Lock _ => unsupported "intrinsic Lock (locks.md)"

end Machine
end MiniRust
