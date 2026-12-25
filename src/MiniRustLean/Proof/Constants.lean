import Lean

/-!
# Names for the integer bounds

Statements and proofs write `U64_MOD` instead of `18446744073709551616`. The names are notation: `U64_MOD` *is* the literal, so `omega`,
`simp` and the kernel see the number, and goals show the name.
-/

namespace MiniRust

/-- `2^64`: an address or a `usize` is below it. -/
notation "U64_MOD" => 18446744073709551616
/-- The largest `u64`, `2^64 - 1`. -/
notation "U64_MAX" => 18446744073709551615
/-- `2^63`: a non-negative `i64` is below it. -/
notation "TWO_POW_63" => 9223372036854775808
/-- The smallest `i64`, `-2^63`. -/
notation "I64_MIN" => -9223372036854775808
/-- The largest `i64` and `isize`, `2^63 - 1`. -/
notation "I64_MAX" => 9223372036854775807
/-- The largest size of a buffer of 8-byte aligned elements, `2^63 - 8` bytes: Rust's allocations stay within `isize::MAX`. -/
notation "VEC_BYTES_MAX" => 9223372036854775800
/-- The most elements of 8 bytes that such a buffer holds, `2^60 - 1`. -/
notation "VEC_WORDS_MAX" => 1152921504606846975
/-- `2^60` -/
notation "TWO_POW_60" => 1152921504606846976
/-- `2^62`: the size of a single object (what a `Box` or an `Rc` holds) stays below it in the summaries. -/
notation "OBJECT_BYTES_SUP" => 4611686018427387904
/-- `2^32` -/
notation "U32_MOD" => 4294967296
/-- The largest `u32`, `2^32 - 1`. -/
notation "U32_MAX" => 4294967295
/-- `2^31`: a non-negative `i32` is below it. -/
notation "TWO_POW_31" => 2147483648
/-- The smallest `i32`, `-2^31`. -/
notation "I32_MIN" => -2147483648
/-- The largest `i32`, `2^31 - 1`. -/
notation "I32_MAX" => 2147483647

open Lean PrettyPrinter Delaborator SubExpr

/-- Shows the literals by their names. -/
@[delab app.OfNat.ofNat] def delabBound : Delab := do
  let .lit (.natVal n) := (← getExpr).getArg! 1 | failure
  match n with
  | 18446744073709551616 => `(U64_MOD)
  | 18446744073709551615 => `(U64_MAX)
  | 9223372036854775808 => `(TWO_POW_63)
  | 9223372036854775807 => `(I64_MAX)
  | 9223372036854775800 => `(VEC_BYTES_MAX)
  | 1152921504606846975 => `(VEC_WORDS_MAX)
  | 1152921504606846976 => `(TWO_POW_60)
  | 4611686018427387904 => `(OBJECT_BYTES_SUP)
  | 4294967296 => `(U32_MOD)
  | 4294967295 => `(U32_MAX)
  | 2147483648 => `(TWO_POW_31)
  | 2147483647 => `(I32_MAX)
  | _ => failure

/-- Shows `-2^63` and `-2^31` by their names. -/
@[delab app.Neg.neg] def delabMinBound : Delab := do
  let e := (← getExpr).getArg! 2
  unless e.isAppOfArity ``OfNat.ofNat 3 do failure
  match e.getArg! 1 with
  | .lit (.natVal 9223372036854775808) => `(I64_MIN)
  | .lit (.natVal 2147483648) => `(I32_MIN)
  | _ => failure

end MiniRust
