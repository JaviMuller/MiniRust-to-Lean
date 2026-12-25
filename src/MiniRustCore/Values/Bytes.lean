import MiniRustCore.Values.Constants
import MiniRustLean.Lang.Representation
import MiniRustLean.Mem.Basic
import Mathlib.Tactic.Ring

/-!
# Bytes of integer values in loop invariants

A loop invariant has to say what is stored in a local, e.g. "the 8 bytes of `r` encode `j!`".
`u64Bytes v` is exactly the form symbolic execution produces when it stores a `u64` value `v`
with `0 ≤ v < 2^64` (`encodeInt`, then `simp`), so an invariant can state `bytes = u64Bytes v`,
and the bytes read back decode to `v` (the `reduceIntByteRecompose` simproc).

* `i32Bytes v`: the same for a 4-byte integer (`i32`, `u32`), e.g. a function's argument or
  result in a summary (`MiniRustCore/Logic/Call.lean`).
* `u64Bytes_small`: for `v < 256`, the form `simp` produces when it knows the bound (the upper
  bytes are `0`), as for a small constant or a counter.
-/

-- `BasicProvenance` must be the memory model's, never an auto-bound implicit.

namespace MiniRust

/-- The 8 bytes of a `u64` value `v` (little endian, no provenance), in the form symbolic
execution produces for `encodeInt` when `0 ≤ v < 2^64`. -/
def u64Bytes (v : Int) : Array (AbstractByte BasicProvenance) :=
  #[.Init (UInt8.ofNat (v.toNat % 256)) none, .Init (UInt8.ofNat (v.toNat / 256 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 65536 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 16777216 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / U32_MOD % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 1099511627776 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 281474976710656 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 72057594037927936)) none]

/-- The 4 bytes of an `i32` (or `u32`) value `v` (little endian, two's complement, no
provenance), in the form symbolic execution produces for `encodeInt` of a 4-byte integer. -/
def i32Bytes (v : Int) : Array (AbstractByte BasicProvenance) :=
  #[.Init (UInt8.ofNat ((v % U32_MOD).toNat % 256)) none,
    .Init (UInt8.ofNat ((v % U32_MOD).toNat / 256 % 256)) none,
    .Init (UInt8.ofNat ((v % U32_MOD).toNat / 65536 % 256)) none,
    .Init (UInt8.ofNat ((v % U32_MOD).toNat / 16777216)) none]

/-- A `u64` below 256: one data byte, then zeros. -/
theorem u64Bytes_small {v : Int} (h0 : 0 ≤ v) (h : v < 256) :
    u64Bytes v = (#[.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] : Array (AbstractByte BasicProvenance)) := by
  have hv : v.toNat < 256 := by omega
  simp only [u64Bytes, Nat.mod_eq_of_lt hv, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hv (by decide : 256 ≤ 256)),
    Nat.div_eq_of_lt (by omega : v.toNat < 65536), Nat.div_eq_of_lt (by omega : v.toNat < 16777216),
    Nat.div_eq_of_lt (by omega : v.toNat < U32_MOD), Nat.div_eq_of_lt (by omega : v.toNat < 1099511627776),
    Nat.div_eq_of_lt (by omega : v.toNat < 281474976710656),
    Nat.div_eq_of_lt (by omega : v.toNat < 72057594037927936), Nat.zero_mod]
  rfl

/-- The length of `u64Bytes n` as a list: what a node's offsets need when its count field is
folded (`(u64Bytes s).toList ++ …`). -/
theorem u64Bytes_toList_length (n : Int) : (u64Bytes n).toList.length = 8 := by
  simp [u64Bytes]

/-- The size of `u64Bytes n`. -/
theorem u64Bytes_size (n : Int) : (u64Bytes n).size = 8 := by
  simp [u64Bytes]

end MiniRust
