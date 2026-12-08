import MiniRustLean.Lang.Types

/-!
# Integer ranges by Rust type: `I8` … `I128`, `Isize`, `U8` … `U128`, `Usize`

A theorem about a program states the range of an integer input by its Rust type:
`(ha : I32 a)`, `(hb : ∀ x ∈ xs, I64 x)`. Each predicate is the type's bounds,
`lo ≤ i ∧ i ≤ hi`. These are VerificationGym's names (`VG.Rust.I32` & co. in
`adapters/rust/VGRust/Binding.lean`), defined there through `IntTy.Fits`, with the same bounds,
so a statement reads the same in both projects. `isize` and `usize` have 64 bits, as on every
target the tools here use (`x86_64`).

* `I32_iff` & co. (`@[simp]`): the bounds as numerals, the form `omega` reads.
* `I32_iff_can_represent` & co.: the predicate is the spec's `IntType::can_represent` for that
  type (`spec/lang/types.md`), so a hypothesis says exactly that the value is one of the type's.
* `I32.bounds` & co.: the bounds in the form `-2147483648 ≤ i ∧ i < 2147483648` (strict upper
  bound), the form the example proofs work with.
-/

namespace MiniRust

/-- `i` is a value of `i8`. -/
abbrev I8 (i : Int) : Prop := -2^7 ≤ i ∧ i ≤ 2^7 - 1
/-- `i` is a value of `i16`. -/
abbrev I16 (i : Int) : Prop := -2^15 ≤ i ∧ i ≤ 2^15 - 1
/-- `i` is a value of `i32`. -/
abbrev I32 (i : Int) : Prop := -2^31 ≤ i ∧ i ≤ 2^31 - 1
/-- `i` is a value of `i64`. -/
abbrev I64 (i : Int) : Prop := -2^63 ≤ i ∧ i ≤ 2^63 - 1
/-- `i` is a value of `i128`. -/
abbrev I128 (i : Int) : Prop := -2^127 ≤ i ∧ i ≤ 2^127 - 1
/-- `i` is a value of `isize` (64 bits). -/
abbrev Isize (i : Int) : Prop := -2^63 ≤ i ∧ i ≤ 2^63 - 1
/-- `i` is a value of `u8`. -/
abbrev U8 (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^8 - 1
/-- `i` is a value of `u16`. -/
abbrev U16 (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^16 - 1
/-- `i` is a value of `u32`. -/
abbrev U32 (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^32 - 1
/-- `i` is a value of `u64`. -/
abbrev U64 (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^64 - 1
/-- `i` is a value of `u128`. -/
abbrev U128 (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^128 - 1
/-- `i` is a value of `usize` (64 bits). -/
abbrev Usize (i : Int) : Prop := 0 ≤ i ∧ i ≤ 2^64 - 1

/-! ### The bounds as numerals (for `omega`) -/

@[simp] theorem I8_iff (i : Int) : I8 i ↔ -128 ≤ i ∧ i ≤ 127 := Iff.rfl
@[simp] theorem I16_iff (i : Int) : I16 i ↔ -32768 ≤ i ∧ i ≤ 32767 := Iff.rfl
@[simp] theorem I32_iff (i : Int) : I32 i ↔ -2147483648 ≤ i ∧ i ≤ 2147483647 := Iff.rfl
@[simp] theorem I64_iff (i : Int) : I64 i ↔ -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 :=
  Iff.rfl
@[simp] theorem I128_iff (i : Int) : I128 i ↔
    -170141183460469231731687303715884105728 ≤ i ∧ i ≤ 170141183460469231731687303715884105727 :=
  Iff.rfl
@[simp] theorem Isize_iff (i : Int) : Isize i ↔
    -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 := Iff.rfl
@[simp] theorem U8_iff (i : Int) : U8 i ↔ 0 ≤ i ∧ i ≤ 255 := Iff.rfl
@[simp] theorem U16_iff (i : Int) : U16 i ↔ 0 ≤ i ∧ i ≤ 65535 := Iff.rfl
@[simp] theorem U32_iff (i : Int) : U32 i ↔ 0 ≤ i ∧ i ≤ 4294967295 := Iff.rfl
@[simp] theorem U64_iff (i : Int) : U64 i ↔ 0 ≤ i ∧ i ≤ 18446744073709551615 := Iff.rfl
@[simp] theorem U128_iff (i : Int) : U128 i ↔
    0 ≤ i ∧ i ≤ 340282366920938463463374607431768211455 := Iff.rfl
@[simp] theorem Usize_iff (i : Int) : Usize i ↔ 0 ≤ i ∧ i ≤ 18446744073709551615 := Iff.rfl

/-! ### The same as the spec's `IntType::can_represent` -/

/-- `can_represent` of an unsigned type of `n` bytes: `0 ≤ i < 2^(8n)`. -/
theorem IntType.can_represent_unsigned (n : Size) (i : Int) :
    IntType.can_represent ⟨.Unsigned, n⟩ i = true ↔ 0 ≤ i ∧ i < 2 ^ (8 * n) := by
  simp only [IntType.can_represent, Int.inBounds_eq_fast, Int.inBoundsFast, Size.pow2Bits_eq,
    Size.bits, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_comm n 8]

/-- `can_represent` of a signed type of `n > 0` bytes: `-2^(8n)/2 ≤ i < 2^(8n)/2`. -/
theorem IntType.can_represent_signed (n : Size) (hn : n ≠ 0) (i : Int) :
    IntType.can_represent ⟨.Signed, n⟩ i = true ↔ -(2 ^ (8 * n) / 2) ≤ i ∧ i < 2 ^ (8 * n) / 2 := by
  simp only [IntType.can_represent, Int.inBounds_eq_fast, Int.inBoundsFast, hn, ite_false,
    Size.pow2Bits_eq, Size.bits, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_comm n 8]

theorem I8_iff_can_represent (i : Int) : I8 i ↔ IntType.can_represent ⟨.Signed, 1⟩ i = true := by
  rw [IntType.can_represent_signed 1 (by decide)]; simp only [I8_iff]; omega
theorem I16_iff_can_represent (i : Int) : I16 i ↔ IntType.can_represent ⟨.Signed, 2⟩ i = true := by
  rw [IntType.can_represent_signed 2 (by decide)]; simp only [I16_iff]; omega
theorem I32_iff_can_represent (i : Int) : I32 i ↔ IntType.can_represent ⟨.Signed, 4⟩ i = true := by
  rw [IntType.can_represent_signed 4 (by decide)]; simp only [I32_iff]; omega
theorem I64_iff_can_represent (i : Int) : I64 i ↔ IntType.can_represent ⟨.Signed, 8⟩ i = true := by
  rw [IntType.can_represent_signed 8 (by decide)]; simp only [I64_iff]; omega
theorem I128_iff_can_represent (i : Int) :
    I128 i ↔ IntType.can_represent ⟨.Signed, 16⟩ i = true := by
  rw [IntType.can_represent_signed 16 (by decide)]; simp only [I128_iff]; omega
theorem Isize_iff_can_represent (i : Int) :
    Isize i ↔ IntType.can_represent ⟨.Signed, 8⟩ i = true := by
  rw [IntType.can_represent_signed 8 (by decide)]; simp only [Isize_iff]; omega
theorem U8_iff_can_represent (i : Int) : U8 i ↔ IntType.can_represent ⟨.Unsigned, 1⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [U8_iff]; omega
theorem U16_iff_can_represent (i : Int) : U16 i ↔ IntType.can_represent ⟨.Unsigned, 2⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [U16_iff]; omega
theorem U32_iff_can_represent (i : Int) : U32 i ↔ IntType.can_represent ⟨.Unsigned, 4⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [U32_iff]; omega
theorem U64_iff_can_represent (i : Int) : U64 i ↔ IntType.can_represent ⟨.Unsigned, 8⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [U64_iff]; omega
theorem U128_iff_can_represent (i : Int) :
    U128 i ↔ IntType.can_represent ⟨.Unsigned, 16⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [U128_iff]; omega
theorem Usize_iff_can_represent (i : Int) :
    Usize i ↔ IntType.can_represent ⟨.Unsigned, 8⟩ i = true := by
  rw [IntType.can_represent_unsigned]; simp only [Usize_iff]; omega

/-! ### With a strict upper bound -/

theorem I32.bounds {i : Int} (h : I32 i) : -2147483648 ≤ i ∧ i < 2147483648 := by
  simp only [I32_iff] at h; omega
theorem I64.bounds {i : Int} (h : I64 i) : -9223372036854775808 ≤ i ∧ i < 9223372036854775808 := by
  simp only [I64_iff] at h; omega

end MiniRust
