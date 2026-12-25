import MiniRustCore.Start.Summary
import MiniRustTools.Calls.Lookup
import MiniRustTools.Types.VecLayout

/-!
# The bundles of the integer methods, and of `Option`s of integers

The functions of `core` on integers (comparisons, arithmetic through references, conversions, powers) and on `Option`s of
integers that VerificationGym's translations call, from `rust/int3.rs`, one bundle per integer type. The bodies are the same
for every integer type of a shape, so another type needs only its own bundle and the same proof. `usize` is `u64`:
MiniRust has one type for both, and a program's function at `usize` is an instance of the bundle at `u64`.

Also here: the bytes the summaries share (`optI64Bytes`, `byteOf`), and the facts about `/` of the division summaries.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000


/-! ## `Option` of an integer -/

-- `std::option::Option::<u64>::unwrap`.
minirust_library OptU64Unwrap from "../rust/int3.json" fn 40
-- `std::option::Option::<i64>::unwrap`.
minirust_library OptI64Unwrap from "../rust/int3.json" fn 29
-- `std::option::Option::<u64>::is_some`.
minirust_library OptU64IsSome from "../rust/int3.json" fn 42
-- `std::option::Option::<u64>::is_none`.
minirust_library OptU64IsNone from "../rust/int3.json" fn 43 uses OptU64IsSome
-- `<std::option::Option<u64> as std::cmp::PartialEq>::eq`.
minirust_library OptU64Eq from "../rust/int3.json" fn 44
-- `<std::option::Option<u64> as std::cmp::PartialEq>::ne`.
minirust_library OptU64Ne from "../rust/int3.json" fn 45 uses OptU64Eq

/-! ## Comparisons, `clone`, `default` -/

-- `<i64 as std::cmp::Ord>::max`.
minirust_library I64Max from "../rust/int3.json" fn 60
-- `<u64 as std::cmp::Ord>::max`.
minirust_library U64Max from "../rust/int3.json" fn 71
-- `<u64 as std::cmp::Ord>::min`.
minirust_library U64Min from "../rust/int3.json" fn 72
-- `std::cmp::impls::<impl std::cmp::Ord for i64>::cmp`.
minirust_library I64Cmp from "../rust/int3.json" fn 62
-- `std::clone::impls::<impl std::clone::Clone for i64>::clone`.
minirust_library I64Clone from "../rust/int3.json" fn 38
-- `<i64 as std::default::Default>::default`.
minirust_library I64Default from "../rust/int3.json" fn 39
-- `std::cmp::impls::<impl std::cmp::PartialEq for i64>::eq`.
minirust_library I64Eq from "../rust/int3.json" fn 64
-- `std::cmp::impls::<impl std::cmp::PartialEq for &i64>::eq`.
minirust_library I64RefEq from "../rust/int3.json" fn 65 uses I64Eq
-- `std::cmp::impls::<impl std::cmp::PartialOrd for &i64>::lt`.
minirust_library I64RefLt from "../rust/int3.json" fn 67
-- `std::cmp::impls::<impl std::cmp::PartialOrd for &i64>::le`.
minirust_library I64RefLe from "../rust/int3.json" fn 68

/-! ## Arithmetic -/

-- `<i64 as std::ops::Add<&i64>>::add`.
minirust_library I64AddRef from "../rust/int3.json" fn 14
-- `<i64 as std::ops::AddAssign<&i64>>::add_assign`.
minirust_library I64AddAssignRef from "../rust/int3.json" fn 16
-- `<&u64 as std::ops::Rem<u64>>::rem`.
minirust_library U64RefRem from "../rust/int3.json" fn 15
-- `<&u8 as std::ops::Add<u8>>::add`.
minirust_library U8RefAdd from "../rust/int3.json" fn 18
-- `<&u8 as std::ops::Add>::add`.
minirust_library U8RefAddRef from "../rust/int3.json" fn 19

/-! ## Conversions -/

-- `std::convert::num::<impl std::convert::From<u8> for u16>::from`.
minirust_library U16FromU8 from "../rust/int3.json" fn 20
-- `std::char::convert::<impl std::convert::From<u8> for char>::from`.
minirust_library CharFromU8 from "../rust/int3.json" fn 22
-- `std::convert::num::<impl std::convert::TryFrom<i64> for u8>::try_from`.
minirust_library U8TryFromI64 from "../rust/int3.json" fn 24
-- `std::convert::num::<impl std::convert::TryFrom<u64> for u32>::try_from`.
minirust_library U32TryFromU64 from "../rust/int3.json" fn 26
-- `std::result::Result::<u8, std::num::TryFromIntError>::unwrap`, without the panic of an `Err`.
minirust_generic_library ResU8Unwrap from "../rust/int3.json" fn 25 leaving 97
-- `std::result::Result::<u32, std::num::TryFromIntError>::unwrap`, without the panic of an `Err`.
minirust_generic_library ResU32Unwrap from "../rust/int3.json" fn 27 leaving 97

/-! ## Division and powers -/

-- `core::num::<impl i64>::div_euclid`.
minirust_library I64DivEuclid from "../rust/int3.json" fn 12
-- `core::num::<impl u64>::div_ceil`.
minirust_library U64DivCeil from "../rust/int3.json" fn 13
-- `core::num::<impl u64>::pow`.
minirust_library U64Pow from "../rust/int3.json" fn 11
-- `core::num::<impl i64>::pow`.
minirust_library I64Pow from "../rust/int3.json" fn 10

/-! ## Bytes and facts -/

/-- The 16 bytes of an `Option<i64>`: the tag (0 for `None`, 1 for `Some`), then the value (`optU64Bytes` for `i64`). -/
def optI64Bytes : Option Int → Array (AbstractByte BasicProvenance)
  | none => u64Bytes 0 ++ Array.replicate 8 .Uninit
  | some v => u64Bytes 1 ++ (i64Bytes v).toArray

/-- The byte of a `u8` value `v`. -/
def byteOf (v : Int) : AbstractByte BasicProvenance := .Init (UInt8.ofNat v.toNat) none

/-- `callFrame1` (`MiniRustTools/Calls/Frames.lean`) for a function without arguments. -/
def callFrame0 (f : Function) (b : Nat) (k : Nat) (x0 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- `/` (rounded down) for a positive divisor from `Int.tdiv` and `Int.tmod`, which `div_euclid`'s body computes. -/
theorem ediv_of_tdiv (a m : Int) (hm : 0 < m) :
    a / m = if a.tmod m < 0 then a.tdiv m - 1 else a.tdiv m := by
  have h1 := Int.mul_tdiv_add_tmod a m
  have h2 := Int.lt_tmod_of_pos a hm
  have h3 := Int.tmod_lt_of_pos a hm
  split_ifs with h
  · exact ((Int.ediv_emod_unique (r := a.tmod m + m) hm).2 ⟨by rw [Int.mul_sub]; omega, by omega, by omega⟩).1
  · exact ((Int.ediv_emod_unique (r := a.tmod m) hm).2 ⟨by omega, by omega, by omega⟩).1

/-- `Int.tdiv` of a negative remainder is above `i64::MIN`, so `div_euclid` can subtract 1. -/
theorem tdiv_sub_one_bounds (a m : Int) (hm : 0 < m) (h0 : I64_MIN ≤ a) :
    a.tmod m < 0 → I64_MIN < a.tdiv m := by
  intro h
  have h1 := Int.mul_tdiv_add_tmod a m
  by_contra hc
  have h4 : a.tdiv m ≤ I64_MIN := by omega
  have h5 : m * a.tdiv m ≤ 1 * a.tdiv m := Int.mul_le_mul_of_nonpos_right (by omega) (by omega)
  omega

-- `core::num::<impl i64>::rem_euclid` and what it calls (`rust/int.json`, function 2).
minirust_library I64RemEuclid from "../rust/int.json" fn 2

-- `core::num::<impl i64>::abs` and what it calls (`rust/int.json`, function 3).
minirust_library I64Abs from "../rust/int.json" fn 3

-- `core::num::<impl u64>::checked_div` (`rust/int2.json`, function 2).
minirust_library U64CheckedDiv from "../rust/int2.json" fn 2

-- `core::num::<impl u64>::checked_rem` (function 4).
minirust_library U64CheckedRem from "../rust/int2.json" fn 4

-- `core::num::<impl u64>::saturating_sub` (function 5).
minirust_library U64SaturatingSub from "../rust/int2.json" fn 5

-- `Option::<u64>::unwrap_or` (function 3).
minirust_library OptU64UnwrapOr from "../rust/int2.json" fn 3

-- `core::num::<impl i64>::signum` (function 7).
minirust_library I64Signum from "../rust/int2.json" fn 7

-- `core::num::<impl i64>::unsigned_abs` (function 8).
minirust_library I64UnsignedAbs from "../rust/int2.json" fn 8

end MiniRust.Library
