import MiniRustStd.Bundles.StrWide
import MiniRustStd.Common

/-!
# The UTF-8 bytes of a `char`

The bit operations of `encode_utf8` as arithmetic, and the encoding (`utf8Of`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

theorem lt_bitwiseWidth (a b : Nat) : a < 2 ^ (Int.bitwiseWidth a b - 1) ∧ b < 2 ^ (Int.bitwiseWidth a b - 1) ∧ Int.bitwiseWidth a b = (Int.bitwiseWidth a b - 1) + 1 := by
  have h : ∀ x : Nat, x < 2 ^ (x.log2 + 1) := fun x => Nat.lt_log2_self
  have e : Int.bitwiseWidth a b - 1 = max a.log2 b.log2 + 1 := by simp [Int.bitwiseWidth]
  refine ⟨?_, ?_, by simp [Int.bitwiseWidth]⟩
  · rw [e]; exact Nat.lt_of_lt_of_le (h a) (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [e]; exact Nat.lt_of_lt_of_le (h b) (Nat.pow_le_pow_right (by omega) (by omega))

theorem bitwise_toInt {w m : Nat} (hw : w = m + 1) (x : BitVec w) (h : x.toNat < 2 ^ m) : x.toInt = x.toNat := by
  subst hw
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left]
  rw [Nat.pow_succ]; omega

theorem ofInt_toNat {w m a : Nat} (hw : w = m + 1) (h : a < 2 ^ m) : (BitVec.ofInt w (a : Int)).toNat = a := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [hw, Nat.pow_succ]; omega

/-- `&` of natural numbers. -/
theorem Int.land'_natCast (a b : Nat) : Int.land' a b = ((a &&& b : Nat) : Int) := by
  obtain ⟨h1, h2, hw⟩ := lt_bitwiseWidth a b
  rw [Int.land', Int.bitwise, bitwise_toInt hw] <;> rw [BitVec.toNat_and, ofInt_toNat hw h1, ofInt_toNat hw h2]
  exact Nat.lt_of_le_of_lt Nat.and_le_left h1

/-- `|` of natural numbers. -/
theorem Int.lor'_natCast (a b : Nat) : Int.lor' a b = ((a ||| b : Nat) : Int) := by
  obtain ⟨h1, h2, hw⟩ := lt_bitwiseWidth a b
  rw [Int.lor', Int.bitwise, bitwise_toInt hw] <;> rw [BitVec.toNat_or, ofInt_toNat hw h1, ofInt_toNat hw h2]
  exact Nat.or_lt_two_pow h1 h2

theorem land_63 {x : Int} (h : 0 ≤ x) : Int.land' x 63 = x % 64 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have := Int.land'_natCast a 63
  rw [Nat.and_two_pow_sub_one_eq_mod a 6] at this
  simpa using this

theorem lor_high {x : Int} {b k : Nat} (h : 0 ≤ x) (h' : x < 2 ^ k) (hb : 2 ^ k ∣ b) : Int.lor' x b = x + b := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  obtain ⟨c, rfl⟩ := hb
  have ha : a < 2 ^ k := by exact_mod_cast h'
  have := Int.lor'_natCast a (2 ^ k * c)
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha] at this
  rw [this, Int.natCast_add, Int.add_comm]

theorem lor_128 {x : Int} (h : 0 ≤ x) (h' : x < 64) : Int.lor' x 128 = x + 128 := lor_high (k := 6) (b := 128) h (by simpa using h') (by decide)
/-- The first byte of a character: the bits above, over a byte that has bit 7 set already. -/
theorem lor_192 {x : Int} (h : 0 ≤ x) (h' : x < 32) : Int.lor' (x + 128) 192 = x + 192 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have h1 : a < 32 := by exact_mod_cast h'
  have := Int.lor'_natCast (a + 128) 192
  have e : ∀ a : Nat, a < 32 → (a + 128) ||| 192 = a + 192 := by decide
  rw [e a h1] at this
  simpa using this
theorem lor_224 {x : Int} (h : 0 ≤ x) (h' : x < 16) : Int.lor' (x + 128) 224 = x + 224 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have h1 : a < 16 := by exact_mod_cast h'
  have := Int.lor'_natCast (a + 128) 224
  have e : ∀ a : Nat, a < 16 → (a + 128) ||| 224 = a + 224 := by decide
  rw [e a h1] at this
  simpa using this
theorem lor_240 {x : Int} (h : 0 ≤ x) (h' : x < 8) : Int.lor' x 240 = x + 240 := lor_high (k := 4) (b := 240) h (by simp; omega) (by decide)
theorem shr_nat {x : Int} {n : Nat} : Int.shiftRight x n = x / 2 ^ n := Int.shiftRight_eq_div_pow x n

theorem red32 {x : Int} (h : 0 ≤ x) (h' : x < 4294967296) : x % 4294967296 / 256 * 256 + x % 256 = x := by omega

/-- The UTF-8 encoding of the character `c`. -/
def utf8Of (c : Nat) : List UInt8 :=
  if c < 128 then [.ofNat c]
  else if c < 2048 then [.ofNat (192 + c / 64), .ofNat (128 + c % 64)]
  else if c < 65536 then [.ofNat (224 + c / 4096), .ofNat (128 + c / 64 % 64), .ofNat (128 + c % 64)]
  else [.ofNat (240 + c / 262144), .ofNat (128 + c / 4096 % 64), .ofNat (128 + c / 64 % 64), .ofNat (128 + c % 64)]

/-- The bytes of a `char`, as the executor writes them. -/
theorem i32Bytes_char {ch : Nat} (h : ch < 1114112) : i32Bytes (ch : Int) =
    #[.Init (UInt8.ofNat (ch % 256)) none, .Init (UInt8.ofNat (ch / 256 % 256)) none, .Init (UInt8.ofNat (ch / 65536)) none, .Init 0 none] := by
  have e : ((ch : Int) % 4294967296).toNat = ch := by omega
  unfold i32Bytes
  rw [e, show ch / 65536 % 256 = ch / 65536 by omega, show ch / 16777216 = 0 by omega]
  rfl

theorem utf8Of_length {ch : Nat} (h : 128 ≤ ch) : 2 ≤ (utf8Of ch).length ∧ (utf8Of ch).length ≤ 4 := by
  unfold utf8Of; rw [ite_eq_right (by omega)]; split
  · simp
  · split <;> simp

theorem utf8Of_ends {ch : Nat} (h : 128 ≤ ch) (h' : ch < 1114112) : (utf8Of ch).getLast? ≠ (utf8Of ch).head? := by
  have key : ∀ a b : Nat, a < 192 → 192 ≤ b → b < 256 → UInt8.ofNat a ≠ UInt8.ofNat b := by
    intro a b h1 h2 h3 e
    have := congrArg UInt8.toNat e
    simp only [UInt8.toNat_ofNat'] at this
    omega
  unfold utf8Of; rw [ite_eq_right (by omega)]
  split
  · exact fun e => key (128 + ch % 64) (192 + ch / 64) (by omega) (by omega) (by omega) (Option.some.inj e)
  · split
    · exact fun e => key (128 + ch % 64) (224 + ch / 4096) (by omega) (by omega) (by omega) (Option.some.inj e)
    · exact fun e => key (128 + ch % 64) (240 + ch / 262144) (by omega) (by omega) (by omega) (Option.some.inj e)

end MiniRust.Library
