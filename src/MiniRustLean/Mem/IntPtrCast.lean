import MiniRustLean.Mem.Pointer

/-!
# MiniRust integer-pointer cast model

Port of `upstream/minirust/spec/mem/intptrcast.md`. `int2ptr` uses the spec's angelic
`predict`, answered by the oracle's `predict` stream (`Oracle`); its angelic meaning is stated in
`MiniRustLean.Proof.Angelic`.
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

/-- `IntPtrCast::int2ptr`: predict a provenance that is `None` or already exposed, and
construct a pointer with it. The candidates of the spec's predicate are `none` and every exposed
provenance (in the order they were exposed). -/
def int2ptr {m : Type → Type} [Monad m] [MonadPredict m] (c : IntPtrCast P) (addr : Int) :
    m (ThinPointer P) := do
  let provenance ← MonadPredict.predict (none :: c.exposed.map some)
  pure { addr, provenance }

end IntPtrCast

end MiniRust
