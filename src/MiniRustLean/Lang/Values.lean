import MiniRustLean.Lang.Syntax

/-!
# MiniRust values

Port of `upstream/minirust/spec/lang/values.md`. Values are parameterised by the provenance
type of the memory model (`M::Provenance` in the spec).
-/

namespace MiniRust

/-- `Value` (spec/lang/values.md). -/
inductive Value (Provenance : Type) where
  /-- A mathematical integer, used for `i*`/`u*` types. -/
  | Int (i : Int)
  /-- A Boolean value, used for `bool`. -/
  | Bool (b : Bool)
  /-- A pointer value, used for references and raw pointers. -/
  | Ptr (p : Pointer Provenance)
  /-- An n-tuple, used for arrays, structs, tuples (including unit). -/
  | Tuple (vals : List (Value Provenance))
  /-- A variant of a sum type, used for enums. -/
  | Variant (discriminant : Int) (data : Value Provenance)
  /-- Unions are represented as "lists of chunks", where each chunk is a raw list of bytes. -/
  | Union (chunks : List (List (AbstractByte Provenance)))
  deriving Repr

instance {P : Type} : Inhabited (Value P) := ⟨.Tuple []⟩

/-- `Place` (spec/lang/values.md): a pointer, and whether it was sufficiently aligned when
the place was created. -/
structure Place (Provenance : Type) where
  ptr : Pointer Provenance
  aligned : Bool
  deriving Repr, Inhabited

/-- `unit_value()` (spec/lang/step/intrinsics.md). -/
def unit_value {P : Type} : Value P := .Tuple []

end MiniRust
