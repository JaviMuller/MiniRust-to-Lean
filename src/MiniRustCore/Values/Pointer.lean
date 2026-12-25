import MiniRustCore.Equations.Attr
import MiniRustCore.Values.Slice
import MiniRustCore.Values.IntRange

/-!
# Bytes of pointers and of `i64` values, and writes to one allocation

* `ptrBytes k a`, `optPtrBytes p`: the 8 bytes of a thin pointer to allocation `k` at address `a` (each byte carries the provenance), or of the
  null pointer (`None` of `Option<Box<T>>` and `Option<&T>`), in the form symbolic execution produces.
* `i64Bytes v`: the 8 bytes of an `i64`.
* `BoxAddr a size`: an address where a `Box` to a value of `size` bytes may point.
* `List.set` lemmas in `minirust_simps`: a callee's store into one of its caller's allocations (`pre.set k a`) and the lookups of other
  allocations after it.
-/

namespace MiniRust

/-- Writing back what an allocation already holds changes nothing. `BasicMemory::load` writes
the allocation it reads back (with its extra state, `()`): for an allocation of the caller whose
contents a hypothesis gives (`pre[k]? = some a`), this removes the write from the machine. -/
theorem List.set_of_getElem?_eq {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · next hij => subst hij; rw [h]; simp [(List.getElem?_eq_some_iff.mp h).1]
  · rfl

-- A store into the caller's allocation `k`, then lookups of `k` and of other allocations.
attribute [minirust_simps] List.length_set List.getElem?_set_ne List.getElem_set_ne
  List.getElem_set_self List.getElem?_set_self List.set_set List.set_of_getElem?_eq

/-- The 8 bytes of a thin pointer to allocation `k` at address `a` (little endian, each byte
with the pointer's provenance and its position), in the form symbolic execution produces when it
encodes a pointer with `0 ≤ a < 2^64`. -/
def ptrBytes (k : Nat) (a : Int) : List (AbstractByte BasicProvenance) :=
  [.Init (UInt8.ofNat (a.toNat % 256)) (some ⟨(⟨k⟩, ()), 0⟩),
   .Init (UInt8.ofNat (a.toNat / 256 % 256)) (some ⟨(⟨k⟩, ()), 1⟩),
   .Init (UInt8.ofNat (a.toNat / 65536 % 256)) (some ⟨(⟨k⟩, ()), 2⟩),
   .Init (UInt8.ofNat (a.toNat / 16777216 % 256)) (some ⟨(⟨k⟩, ()), 3⟩),
   .Init (UInt8.ofNat (a.toNat / U32_MOD % 256)) (some ⟨(⟨k⟩, ()), 4⟩),
   .Init (UInt8.ofNat (a.toNat / 1099511627776 % 256)) (some ⟨(⟨k⟩, ()), 5⟩),
   .Init (UInt8.ofNat (a.toNat / 281474976710656 % 256)) (some ⟨(⟨k⟩, ()), 6⟩),
   .Init (UInt8.ofNat (a.toNat / 72057594037927936)) (some ⟨(⟨k⟩, ()), 7⟩)]

/-- A nullable pointer (`Option<Box<T>>`, `Option<&T>`): `none` is null (8 zero bytes without
provenance), `some (k, a)` a pointer to allocation `k` at address `a`. -/
def optPtrBytes : Option (Nat × Int) → List (AbstractByte BasicProvenance)
  | none => List.replicate 8 (.Init 0 none)
  | some (k, a) => ptrBytes k a

/-- The 8 bytes of an `i64` (two's complement, little endian, no provenance). -/
def i64Bytes (v : Int) : List (AbstractByte BasicProvenance) :=
  (i64LE v).map fun b => .Init b none

attribute [minirust_length] u64Bytes_toList_length List.length_set List.length_append
  List.length_cons List.length_nil

@[minirust_length] theorem ptrBytes_length (k : Nat) (a : Int) : (ptrBytes k a).length = 8 := rfl

/-- `optPtrBytes` of a known pointer: rewriting with these (not unfolding `optPtrBytes`) keeps
the fields that are not known yet folded. -/
theorem optPtrBytes_none :
    optPtrBytes none = List.replicate 8 (AbstractByte.Init 0 none) := rfl
theorem optPtrBytes_some (k : Nat) (a : Int) : optPtrBytes (some (k, a)) = ptrBytes k a := rfl

@[minirust_length] theorem optPtrBytes_length (p : Option (Nat × Int)) : (optPtrBytes p).length = 8 := by
  cases p with
  | none => rfl
  | some p => rfl

@[minirust_length] theorem i64Bytes_length (v : Int) : (i64Bytes v).length = 8 := rfl

-- The size of a node whose pointer fields are not known yet (a case split comes when a field is
-- read).
attribute [minirust_simps] optPtrBytes_length ptrBytes_length i64Bytes_length

/-- An address where a `Box` (or reference) to a value of `size` bytes and alignment 8 may
point: aligned, not null, and the value fits below `2^64`. -/
def BoxAddr (a : Int) (size : Nat) : Prop :=
  a % 8 = 0 ∧ 0 < a ∧ a + size < U64_MOD

end MiniRust
