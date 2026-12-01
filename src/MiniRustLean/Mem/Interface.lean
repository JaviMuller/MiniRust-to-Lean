import MiniRustLean.Prelude.Target

/-!
# MiniRust memory interface: abstract bytes and allocation kinds

Port of the data types of `upstream/minirust/spec/mem/interface.md`. The `Memory` trait
itself is not a Lean typeclass yet: the machine is fixed to the basic memory model
(`MiniRustLean.Mem.Basic`), and Tree Borrows (plan step 7) will introduce the abstraction.
See `docs/DEVIATIONS.md`.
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

end MiniRust
