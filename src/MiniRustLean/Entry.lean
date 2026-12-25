import MiniRustLean.Interp

/-!
# Calling one function of a program

`Entry.call` runs one function of a program on arguments placed in memory, and stops when that
function returns: VerificationGym's Rust adapter (`docs/PLAN-VG-SUPPORT.md`, "C6") is built on it.
The adapter states a problem's theorem over this call. A proof of it is a summary of the entry
function: from the machine right after its `Call` to its return (`MiniRustCore/Logic/Call.lean`).

**The call**, for an entry function `f` and an `Image` (what to place, and the arguments):
1. `Machine.init` (spec/lang/machine.md, `Machine::new`): the globals, the function and vtable
   pointers, and the start thread, whose only frame is the start function's before its first
   step. That step is the start function's `Call` of `main`: it continues at block `next` when
   `main` returns, and its unwind block aborts.
2. `place`: allocates each of the image's cells (`memAllocate`, a `Heap` or a `Stack`
   allocation, sized and aligned by its type), then writes each one's value with `typed_store`,
   MiniRust's own encoding of a value at a type. The values may point into any cell: they are
   given once all cells have their addresses.
3. A stack allocation for the return value, then `eval_call`, the spec's own `Call` (it builds
   `f`'s frame with `create_frame`, which allocates the argument locals and stores the
   arguments), with the start function's calling convention, `next` and unwind block: `f` is
   called as the start function calls `main`. A panic in `f` unwinds to the start function's
   unwind block, which aborts, as in a whole program.
4. `runToReturn`: `Machine.step`, the one `interp` runs, until the start function's frame is the
   only one left (`f` has returned) or the fuel runs out.

Nothing else runs: no code of the program before the call, and none after it (not `main`, not
the start function's `Exit` and its leak check). What `call` returns is the outcome of the run
(`.ok` when `f` returned) and the last machine, in which the adapter reads the results
(`read`).

**Not in the spec** (`docs/DEVIATIONS.md`): steps 2-4 replace running the start function, `main`
and the code that builds the arguments. Each of them is the spec's own operation, run on a
machine of the shape the spec's own run reaches at a `Call` of `f`.
-/

namespace MiniRust
namespace Entry
variable {M : Type} [Memory M]

/-- What `call` places in memory before the call. `cells` are the allocations, with their type
and kind; `contents` gives their values and `args` the entry function's arguments (by value),
once the addresses of all cells are known (in the order of `cells`). -/
structure Image (M : Type) [Memory M] where
  cells : List (Ty × AllocationKind)
  contents : List (TPtr M) → List (Val M)
  args : List (TPtr M) → List (Val M)

/-- The size and alignment of a type whose values `call` places. -/
def sizeAlign (ty : Ty) : Result (Size × Align) := do
  pure (← ty.expectSize "placed values have sized types",
    ← ty.expectAlign "placed values have sized types")

/-- Allocate the cells, in order. -/
def allocCells : List (Ty × AllocationKind) → MachineM M (List (TPtr M))
  | [] => pure []
  | (ty, kind) :: cs => do
    let (size, align) ← liftResult (sizeAlign ty)
    let p ← Machine.memAllocate kind size align
    let ps ← allocCells cs
    pure (p :: ps)

/-- Store each value at its cell, at the cell's type. -/
def storeCells : List (Ty × AllocationKind) → List (TPtr M) → List (Val M) → MachineM M Unit
  | (ty, _) :: cs, p :: ps, v :: vs => do
    let (_, align) ← liftResult (sizeAlign ty)
    Machine.typed_store p v ty align .None
    storeCells cs ps vs
  | [], [], [] => pure ()
  | _, _, _ => specPanic "Entry.place: as many values as cells"

/-- Step 2: allocate the image's cells, then store their contents. Returns the cells'
addresses. -/
def place (img : Image M) : MachineM M (List (TPtr M)) := do
  let ps ← allocCells img.cells
  storeCells img.cells ps (img.contents ps)
  pure ps

/-- The start function's `Call` of `main`, the current terminator of the start thread after
`Machine.init`: its calling convention, the block it continues at and its unwind block. -/
def startCall : MachineM M (CallingConvention × Option BbName × Option BbName) := do
  let frame ← Machine.getCurFrame
  let block ← unwrapOr "the start function's first block exists"
    (frame.func.blocks.get? frame.next_block)
  match block.terminator with
  | .Call _ conv _ _ next unwind => pure (conv, next, unwind)
  | _ => specPanic "the start function begins with a call of main"

/-- Steps 1-3: initialise, place the image, and call the function `entry` as the start function
calls `main`. Returns the cells' addresses and the return place. -/
def begin (entry : FnName) (img : Image M) : MachineM M (List (TPtr M) × TPtr M) := do
  Machine.init
  let ps ← place img
  let f ← unwrapOr "the entry function exists" ((← get).prog.functions.get? entry)
  let retTy ← unwrapOr "the return local has a type" (f.locals.get? f.ret)
  let (size, align) ← liftResult (sizeAlign retTy)
  let ret ← Machine.memAllocate .Stack size align
  let argTys ← f.args.mapM fun a => unwrapOr "an argument local has a type" (f.locals.get? a)
  let args := img.args ps
  if args.length != argTys.length then specPanic "Entry.call: as many arguments as parameters"
  let (conv, next, unwind) ← startCall
  Machine.eval_call f conv (args.zip argTys) (⟨⟨ret, none⟩, true⟩, retTy) next unwind
  pure (ps, ret)

/-- The number of frames of the start thread. -/
def depth (m : Machine M) : Nat :=
  match m.threads[0]? with
  | some t => t.stack.length
  | none => 0

/-- Step 4: `Machine.step` until only the start function's frame is left, with at most `fuel`
steps. -/
def runToReturn : Nat → MachineM M Unit
  | 0 => throwThe Outcome .outOfFuel
  | fuel + 1 => do
    if depth (← get) ≤ 1 then pure ()
    else
      Machine.step
      runToReturn fuel

/-- **Call** the function `entry` of `prog` on the image `img`, with at most `fuel` steps after
the call, resolving non-determinism with `oracle` (allocation addresses included). Returns `.ok`
with the cells' addresses and the return place when `entry` returned, else the outcome that
ended the run; and the last machine. -/
def call (M : Type) [Memory M] (params : Memory.Params M) (prog : Program) (entry : FnName)
    (img : Image M) (oracle : Oracle) (fuel : Nat) :
    Except Outcome (List (TPtr M) × TPtr M) × Machine M :=
  ((do
      let r ← begin entry img
      runToReturn fuel
      pure r).run oracle).run (Machine.empty prog params) |>.run

/-- Read a value of type `ty` at `p` in the machine `m` (`typed_load`, without changing `m`):
how the adapter reads the results after `call`. -/
def read (m : Machine M) (oracle : Oracle) (p : TPtr M) (ty : Ty) : Result (Val M) := do
  let (_, align) ← sizeAlign ty
  (((Machine.typed_load p ty align .None).run oracle).run m).run.1

end Entry
end MiniRust
