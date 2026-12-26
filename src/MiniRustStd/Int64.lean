import MiniRustEntry.Values.Layout
import MiniRustStd.Vec.ScalarFns

/-!
# The 64-bit integer types as one parameter

A summary that holds for `i64` and for `u64` (`usize`) takes the sign `sg`; `IntIn sg v` says that `v` is a value of the type. Its bytes are
`intBytes sg v`, or `i64Bytes v` for both signs: these are the bytes of `v` modulo `2^64` (`intBytes_eq`). A proof that moves such a value takes
the facts of `IntIn.typedBytes` and needs no case for each sign.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The 8 bytes of a zero. -/
def zero8 : Bytes := [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]

/-- `v` is a value of `i64` or of `u64` (`usize`). -/
def IntIn : Signedness → Int → Prop
  | .Unsigned, v => 0 ≤ v ∧ v < U64_MOD
  | .Signed, v => I64 v

/-- Its 8 bytes. -/
def intBytes : Signedness → Int → Bytes
  | .Unsigned, v => (u64Bytes v).toList
  | .Signed, v => i64Bytes v

theorem intBytes_length : ∀ (sg : Signedness) (v : Int), (intBytes sg v).length = 8
  | .Unsigned, _ => rfl
  | .Signed, _ => rfl

theorem intBytes_zero : ∀ sg : Signedness, intBytes sg 0 = zero8
  | .Unsigned => rfl
  | .Signed => rfl

theorem IntIn.typed {v : Int} (pre : List Allocation) : ∀ {sg : Signedness}, IntIn sg v → TypedAt pre (.Int ⟨sg, 8⟩) (.Int v) (intBytes sg v)
  | .Unsigned, h => TypedAt.int pre (Entry.encodeInt_u64 h.1 h.2) (by decide)
  | .Signed, h => TypedAt.int pre (encodeInt_i64 h) (by decide)

theorem IntIn.inBounds {sg : Signedness} {v : Int} (h : IntIn sg v) : Int.inBounds v sg 8 = true := by
  rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
  cases sg with
  | Unsigned =>
    simp only [IntIn] at h
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  | Signed =>
    simp only [IntIn, I64] at h
    simp only [show (8 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow, Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

theorem IntIn.encode {sg : Signedness} {v : Int} (h : IntIn sg v) : Endianness.encode .LittleEndian sg 8 v = some (i64LE v) := by
  simp only [Endianness.encode, h.inBounds, Bool.not_true, Bool.false_eq_true,
    ite_false, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [i64LE, UInt8.ofNat_mod256]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one]
  rfl

theorem IntIn.encode' {sg : Signedness} {v : Int} (h : IntIn sg v) : Endianness.encode .LittleEndian sg 8 v =
    some [UInt8.ofNat ((v % U64_MOD).toNat % 256), UInt8.ofNat ((v % U64_MOD).toNat / 256 % 256), UInt8.ofNat ((v % U64_MOD).toNat / 65536 % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 16777216 % 256), UInt8.ofNat ((v % U64_MOD).toNat / U32_MOD % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 1099511627776 % 256), UInt8.ofNat ((v % U64_MOD).toNat / 281474976710656 % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 72057594037927936)] := h.encode

theorem IntIn.decode {sg : Signedness} {v : Int} (h : IntIn sg v) : Endianness.decode .LittleEndian sg
    [UInt8.ofNat ((v % U64_MOD).toNat % 256), UInt8.ofNat ((v % U64_MOD).toNat / 256 % 256), UInt8.ofNat ((v % U64_MOD).toNat / 65536 % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 16777216 % 256), UInt8.ofNat ((v % U64_MOD).toNat / U32_MOD % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 1099511627776 % 256), UInt8.ofNat ((v % U64_MOD).toNat / 281474976710656 % 256),
      UInt8.ofNat ((v % U64_MOD).toNat / 72057594037927936)] = v := Entry.decode_encode (by decide) h.encode

theorem IntIn.encodeInt {sg : Signedness} {v : Int} (h : IntIn sg v) : MiniRust.encodeInt (P := BasicProvenance) ⟨sg, 8⟩ v = .ok (i64Bytes v) := by
  simp only [MiniRust.encodeInt, T, x86_64, h.encode, unwrapOr, pure_bind]
  rfl

theorem IntIn.typedBytes {sg : Signedness} {v : Int} (h : IntIn sg v) : TypedBytes (.Int ⟨sg, 8⟩) (.Int v) (i64Bytes v) :=
  TypedBytes.int h.encodeInt (Nat.zero_lt_succ 7)

theorem IntIn.typed64 {sg : Signedness} {v : Int} (h : IntIn sg v) (pre : List Allocation) : TypedAt pre (.Int ⟨sg, 8⟩) (.Int v) (i64Bytes v) :=
  TypedAt.int pre h.encodeInt (Nat.zero_lt_succ 7)

/-- The bytes of a `u64` in the form that holds for both signs. -/
theorem u64Bytes_eq_i64Bytes {v : Int} (h : 0 ≤ v ∧ v < U64_MOD) : (u64Bytes v).toList = i64Bytes v := by
  have h1 := Entry.encodeInt_u64 h.1 h.2
  rw [IntIn.encodeInt (sg := .Unsigned) h] at h1
  exact (Except.ok.inj h1).symm

/-- The two ways to write the bytes agree. -/
theorem intBytes_eq : ∀ {sg : Signedness} {v : Int}, IntIn sg v → intBytes sg v = i64Bytes v
  | .Unsigned, _, h => u64Bytes_eq_i64Bytes h
  | .Signed, _, _ => rfl

end MiniRust.Library
