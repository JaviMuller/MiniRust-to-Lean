import MiniRustLean.Mem.Pointer

/-!
# MiniRust integer-pointer cast model

Port of `upstream/minirust/spec/mem/intptrcast.md`. `int2ptr` uses the spec's angelic
`predict`, which an oracle that theorems quantify over (a daemonic choice) cannot express; it is
reported as unsupported for now (`docs/DEVIATIONS.md`).
-/

namespace MiniRust

/-- `IntPtrCast<Provenance>` (spec/mem/intptrcast.md): the set of exposed provenances. -/
structure IntPtrCast (Provenance : Type) where
  exposed : List Provenance
  deriving Repr, Inhabited

namespace IntPtrCast
variable {P : Type} [DecidableEq P]

/-- `IntPtrCast::new`. -/
def new : IntPtrCast P := { exposed := [] }

/-- `IntPtrCast::expose`. -/
def expose (c : IntPtrCast P) (ptr : ThinPointer P) : IntPtrCast P :=
  match ptr.provenance with
  | some p => if c.exposed.contains p then c else { exposed := c.exposed ++ [p] }
  | none => c

/-- `IntPtrCast::int2ptr`: not ported yet (angelic `predict`). -/
def int2ptr (_c : IntPtrCast P) (_addr : Int) : Result (ThinPointer P) :=
  unsupported "int2ptr (PointerWithExposedProvenance): angelic predict"

end IntPtrCast

end MiniRust
