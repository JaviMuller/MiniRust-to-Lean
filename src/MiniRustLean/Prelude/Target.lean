import MiniRustLean.Prelude.Main

/-!
# MiniRust target specification

Port of `upstream/minirust/spec/prelude/target.md`. The spec's `Target` trait becomes a
structure; `minirun` (and therefore this interpreter) always uses the spec's `x86_64` target
(`tooling/miniutil/src/lib.rs`: `BasicMemory<x86_64>`).
-/

namespace MiniRust

/-- `trait Target` (spec/prelude/target.md). -/
structure Target where
  /-- The size and align of a pointer. -/
  PTR_SIZE : Size
  PTR_ALIGN : Align
  /-- The maximum alignment of integer types. -/
  INT_MAX_ALIGN : Align
  /-- The endianess used for encoding multi-byte integer values (and pointers). -/
  ENDIANNESS : Endianness
  /-- Maximum size of an atomic operation. -/
  MAX_ATOMIC_SIZE : Size

/-- `Target::valid_size` for the targets of this file: `size.bytes().in_bounds(Signed, PTR_SIZE)`. -/
def Target.valid_size (T : Target) (size : Size) : Bool :=
  Int.inBounds size .Signed T.PTR_SIZE

/-- `impl Target for x86_64` (spec/prelude/target.md). -/
def x86_64 : Target where
  PTR_SIZE := 8
  PTR_ALIGN := 8
  INT_MAX_ALIGN := 16
  ENDIANNESS := .LittleEndian
  MAX_ATOMIC_SIZE := 8

/-- The target the machine runs on (`M::T`). Fixed to `x86_64`, like `minirun`. -/
abbrev T : Target := x86_64

end MiniRust
