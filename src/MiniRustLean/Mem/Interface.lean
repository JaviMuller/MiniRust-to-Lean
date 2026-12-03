import MiniRustLean.Prelude.Target

/-!
# MiniRust memory interface: abstract bytes and allocation kinds

Port of the data types of `upstream/minirust/spec/mem/interface.md`, and the monads its
operations run in. The `Memory` trait itself is in `MiniRustLean.Mem.Memory`: its `retag_ptr`
takes a vtable lookup returning the language's `VTable`, which is defined after the pointer
types (`docs/DEVIATIONS.md`).
-/

namespace MiniRust

/-- `ProvenanceFrag` (spec/mem/interface.md): a one-byte fragment of a pointer's provenance,
with the position of that byte within the pointer. -/
structure ProvenanceFrag (Provenance : Type) where
  provenance : Provenance
  position : Int
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `AbstractByte` (spec/mem/interface.md). -/
inductive AbstractByte (Provenance : Type) where
  /-- An uninitialized byte. -/
  | Uninit
  /-- An initialized byte, optionally with some provenance (if it is encoding a pointer). -/
  | Init (data : UInt8) (frag : Option (ProvenanceFrag Provenance))
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace AbstractByte
variable {P : Type}

/-- `AbstractByte::data`. -/
def data : AbstractByte P → Option UInt8
  | .Uninit => none
  | .Init d _ => some d

/-- `AbstractByte::provenance_frag`. -/
def provenance_frag : AbstractByte P → Option (ProvenanceFrag P)
  | .Uninit => none
  | .Init _ f => f

end AbstractByte

/-- `AllocationKind` (spec/mem/interface.md). -/
inductive AllocationKind where
  /-- Memory for a stack variable. -/
  | Stack
  /-- Memory allocated with the AM heap intrinsics. -/
  | Heap
  /-- Memory for a global variable. -/
  | Global
  /-- Memory for a function. -/
  | Function
  /-- Memory for a vtable. -/
  | VTable
  deriving DecidableEq, Repr, Inhabited

/-- Rust `Debug` rendering of `AllocationKind`, used in UB messages. -/
def AllocationKind.debug : AllocationKind → String
  | .Stack => "Stack" | .Heap => "Heap" | .Global => "Global"
  | .Function => "Function" | .VTable => "VTable"

/-- A memory operation, as the spec's `&mut self` methods returning `Result<T>`: it may change
the memory and fail, and a change made before the failure persists, as in Rust. The memory comes
back in both cases: `MemM M α` is `M → Except Outcome α × M`. (This also lets the machine hand
the memory to an operation without keeping a second reference to it, so that arrays are updated
in place.) -/
abbrev MemM (M : Type) := ExceptT Outcome (StateM M)

/-- A memory operation with non-determinism (`NdResult`, the spec's `allocate`), in the monad `m`
that answers `pick`. -/
abbrev NdMemM (M : Type) (m : Type → Type) := ExceptT Outcome (StateT M m)

instance {σ : Type} {m : Type → Type} [Monad m] [MonadPick m] : MonadPick (StateT σ m) where
  pick d hint pred := StateT.lift (MonadPick.pick d hint pred)

instance {ε : Type} {m : Type → Type} [Monad m] [MonadPick m] : MonadPick (ExceptT ε m) where
  pick d hint pred := ExceptT.lift (MonadPick.pick d hint pred)

/-- Run a `Result` computation inside a memory operation (an `&self` method called from a
`&mut self` one). -/
def MemM.ofResult {M α : Type} (r : Result α) : MemM M α := liftResult r

end MiniRust
