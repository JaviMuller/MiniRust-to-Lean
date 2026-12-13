import MiniRustLean.Proof.Bytes
import MiniRustLean.Mem.Basic
import MiniRustLean.Lang.Machine

/-!
# Slices of any length in proofs

A theorem about every input slice abstracts the global that holds its elements: its bytes are
`(xs.flatMap i64LE).map some` for a list `xs` of any length (plan part C). This file has what
symbolic execution needs to run over such a global:

* `foldl_setIfInBounds_range`: storing all the bytes of a global into its fresh allocation
  (`BasicMemory::store` at offset 0, a loop over `List.range n` with `n` symbolic) gives exactly
  those bytes;
* `i64LE`: the 8 bytes of an `i64` in the form `encodeInt` and `simp` produce, and
  `flatMap_i64LE_slice`: the 8 bytes of element `i` of the encoded list, so that loading `v[i]`
  reads `i64LE xs[i]` (then `decode_signed64_emod`, `Proof/SignedDecode.lean`);
* `i64Data ys`: the data of an allocation holding the `i64` values `ys`, what `Machine.init` makes
  of such a global (`map_some_flatMap_i64LE`); a load of element `k` (`i64Data_load`) and a store
  to it (`i64Data_set`: the 8 single-byte updates are `i64Data (ys.set k v)`);
* `globalData m g`: the data of global `g` in machine `m`, for postconditions about the final
  contents of a global;
* `toI64`: wrapping to `i64`, the result of `wrapping_add` and friends.
-/

namespace MiniRust

/-- Storing the first `k` of the `n` bytes of `L` into a fresh allocation of `n` bytes `x`. -/
theorem foldl_setIfInBounds_take {α : Type} [Inhabited α] (L : List α) (x : α) (n : Nat)
    (hn : L.length = n) :
    ∀ k, k ≤ n → List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
      (Array.replicate n x) (List.range k) = (L.take k ++ List.replicate (n - k) x).toArray := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.setIfInBounds_toArray]
    congr 1
    have hk' : k < L.length := by omega
    rw [List.getElem?_eq_getElem hk', Option.getD_some]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_set, List.getElem_append, List.length_take, List.getElem_take,
        List.getElem_replicate]
      by_cases hik : i = k
      · subst hik; simp; omega
      · simp only [Ne.symm hik, ite_false]
        by_cases hi : i < k
        · simp [Nat.min_eq_left (by omega : k ≤ L.length), hi, show i < k + 1 by omega]
          intro; omega
        · simp [Nat.min_eq_left (by omega : k ≤ L.length), hi, show ¬ i < k + 1 by omega]

/-- Storing all the bytes of a global into its fresh allocation gives exactly those bytes (the
store loop of `BasicMemory::store` at offset 0, with a symbolic length). -/
theorem foldl_setIfInBounds_range {α : Type} [Inhabited α] (L : List α) (x : α) (n : Nat)
    (hn : L.length = n) :
    List.foldl (fun d i => d.setIfInBounds i (L[i]?.getD default))
      (Array.replicate n x) (List.range n) = L.toArray := by
  rw [foldl_setIfInBounds_take L x n hn n (Nat.le_refl n)]
  simp [← hn]

/-- Little-endian bytes of an `i64` (two's complement), in the form symbolic execution produces
when it encodes an 8-byte integer (as `u64Bytes`/`i32Bytes` of `Proof/Bytes.lean`). -/
def i64LE (x : Int) : List UInt8 :=
  [UInt8.ofNat ((x % 18446744073709551616).toNat % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 256 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 65536 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 16777216 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 4294967296 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 1099511627776 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 281474976710656 % 256),
   UInt8.ofNat ((x % 18446744073709551616).toNat / 72057594037927936)]

theorem i64LE_length (x : Int) : (i64LE x).length = 8 := rfl

theorem flatMap_i64LE_length (xs : List Int) : (xs.flatMap i64LE).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, i64LE_length, ih, List.length_cons]; omega

theorem flatMap_i64LE_eq_nil (xs : List Int) : (xs.flatMap i64LE = []) ↔ xs = [] := by
  constructor
  · intro h
    have := congrArg List.length h
    rw [flatMap_i64LE_length] at this
    cases xs with
    | nil => rfl
    | cons _ _ => simp at this
  · rintro rfl; rfl

/-- The 8 bytes of element `i` of the encoded list. -/
theorem flatMap_i64LE_slice (xs : List Int) : ∀ i (hi : i < xs.length),
    ((xs.flatMap i64LE).drop (8 * i)).take 8 = i64LE (xs[i]'hi) := by
  induction xs with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.drop_zero, Nat.mul_zero, List.getElem_cons_zero]
      exact List.take_left' (i64LE_length x)
    | succ k =>
      have hk : k < xs.length := by simpa using hi
      have h1 : List.drop (8 * (k + 1)) (i64LE x) = [] :=
        List.drop_eq_nil_of_le (by simp [i64LE_length])
      simp only [List.flatMap_cons, List.drop_append, h1, List.nil_append, i64LE_length,
        show 8 * (k + 1) - 8 = 8 * k by omega, List.getElem_cons_succ]
      exact ih k hk

/-- The bytes of element `j` as a load reads them: the 8 bytes at offset `j * 8` of the global's
data, for any map from stored bytes to abstract bytes. -/
theorem flatMap_i64LE_load {β : Type} (xs : List Int) (j : Nat) (hj : j < xs.length)
    (f : Option UInt8 → β) :
    List.take 8 (List.drop ((j : Int) * 8).toNat (List.map f (List.map some (xs.flatMap i64LE)))) =
      List.map f (List.map some (i64LE xs[j])) := by
  rw [show ((j : Int) * 8).toNat = 8 * j by omega, ← List.map_drop, ← List.map_take, ← List.map_drop,
    ← List.map_take, flatMap_i64LE_slice xs j hj]

/-- The data of an allocation holding the `i64` values `ys` (no provenance). -/
def i64Data (ys : List Int) : List (AbstractByte (BasicProvenance Unit)) :=
  (ys.flatMap i64LE).map fun b => .Init b none

theorem i64Data_length (ys : List Int) : (i64Data ys).length = 8 * ys.length := by
  rw [i64Data, List.length_map, flatMap_i64LE_length]

/-- `n` zeros as `i64`s are `8 * n` zero bytes: the data of a zeroed allocation. -/
theorem i64Data_replicate_zero (m : Nat) :
    i64Data (List.replicate m 0) = List.replicate (8 * m) (AbstractByte.Init 0 none) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, show 8 * (m + 1) = 8 + 8 * m by omega,
      ← List.replicate_append_replicate, ← ih]
    simp only [i64Data, List.flatMap_cons, List.map_append]
    rfl

/-- The data of a global holding `ys`, as `Machine.init` builds it (`f` is its `match`). -/
theorem map_some_flatMap_i64LE (ys : List Int) (f : Option UInt8 → AbstractByte (BasicProvenance Unit))
    (hf : ∀ b, f (some b) = .Init b none) :
    List.map f (List.map some (ys.flatMap i64LE)) = i64Data ys := by
  simp only [i64Data, List.map_map, Function.comp_def, hf]

/-- The 8 bytes of element `k`, as a load reads them. -/
theorem i64Data_load (ys : List Int) (k : Nat) (hk : k < ys.length) :
    List.take 8 (List.drop ((k : Int) * 8).toNat (i64Data ys)) =
      (i64LE ys[k]).map (fun b => AbstractByte.Init (Provenance := BasicProvenance Unit) b none) := by
  rw [show ((k : Int) * 8).toNat = 8 * k by omega, i64Data, ← List.map_drop, ← List.map_take,
    flatMap_i64LE_slice ys k hk]

/-- Updating position `r` of the middle block of `A ++ B ++ C`. -/
theorem set_append_mid {α : Type} (A B C : List α) (r : Nat) (x : α) (h : r < B.length) :
    (A ++ B ++ C).set (A.length + r) x = A ++ B.set r x ++ C := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ h, ← List.append_assoc]

theorem set_append_mid0 {α : Type} (A B C : List α) (x : α) (h : 0 < B.length) :
    (A ++ B ++ C).set A.length x = A ++ B.set 0 x ++ C := by
  simpa using set_append_mid A B C 0 x h

/-- Storing the 8 bytes of `v` (in the form symbolic execution produces) at element `k`. -/
theorem i64Data_set (ys : List Int) (k : Nat) (hk : k < ys.length) (v : Int) :
    ((((((((i64Data ys).set ((k : Int) * 8).toNat
      (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat % 256)) none)).set
      (((k : Int) * 8).toNat + 1) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 256 % 256)) none)).set
      (((k : Int) * 8).toNat + 2) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 65536 % 256)) none)).set
      (((k : Int) * 8).toNat + 3) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 16777216 % 256)) none)).set
      (((k : Int) * 8).toNat + 4) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 4294967296 % 256)) none)).set
      (((k : Int) * 8).toNat + 5) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 1099511627776 % 256)) none)).set
      (((k : Int) * 8).toNat + 6) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 281474976710656 % 256)) none)).set
      (((k : Int) * 8).toNat + 7) (.Init (UInt8.ofNat ((v % 18446744073709551616).toNat / 72057594037927936)) none) =
    i64Data (ys.set k v) := by
  have hsplit : ys = ys.take k ++ ys[k] :: ys.drop (k + 1) := by
    simp
  have hset : ys.set k v = ys.take k ++ v :: ys.drop (k + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hk]
  rw [hset, show ((k : Int) * 8).toNat = 8 * k by omega]
  conv => lhs; rw [hsplit]
  simp only [i64Data, List.flatMap_append, List.flatMap_cons, List.map_append, ← List.append_assoc]
  have hA : (List.map (fun b => AbstractByte.Init (Provenance := BasicProvenance Unit) b none)
      ((List.take k ys).flatMap i64LE)).length = 8 * k := by
    rw [List.length_map, flatMap_i64LE_length, List.length_take, Nat.min_eq_left (by omega)]
  generalize (List.map (fun b => AbstractByte.Init (Provenance := BasicProvenance Unit) b none)
    ((List.take k ys).flatMap i64LE)) = A at hA ⊢
  generalize (List.map (fun b => AbstractByte.Init (Provenance := BasicProvenance Unit) b none)
    ((List.drop (k + 1) ys).flatMap i64LE)) = C
  rw [← hA]
  simp only [i64LE, List.map_cons, List.map_nil]
  rw [set_append_mid0 _ _ _ _ (by simp)]
  repeat rw [set_append_mid _ _ _ _ _ (by simp)]
  simp only [List.set_cons_succ, List.set_cons_zero]

/-- The data of global `g`'s allocation in machine `m` (basic memory model): what a postcondition
about the final contents of a global reads, e.g. a slice changed in place. -/
def globalData (m : Machine BasicMemory) (g : GlobalName) :
    Option (Array (AbstractByte (BasicProvenance Unit))) :=
  match m.global_ptrs.get? g with
  | some { provenance := some (id, _), .. } => (m.mem.memory.allocations.arr[id.id]?).map (·.data)
  | _ => none

/-- The 8 bytes of an `i64` value as an allocation holds them (no provenance). -/
def i64Arr (v : Int) : Array (AbstractByte (BasicProvenance Unit)) :=
  ((i64LE v).map fun b => AbstractByte.Init b none).toArray

/-- `z` wrapped to `i64` (two's complement), as `wrapping_add` and friends compute it. -/
def toI64 (z : Int) : Int := (z + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

theorem toI64_bounds (z : Int) : -9223372036854775808 ≤ toI64 z ∧ toI64 z < 9223372036854775808 := by
  unfold toI64; omega

/-- `toI64` in the form the signed decode produces (`decode_signed64_emod`). -/
theorem toI64_eq_emod (z : Int) :
    toI64 z = (if 9223372036854775808 ≤ z % 18446744073709551616 then
      z % 18446744073709551616 - 18446744073709551616 else z % 18446744073709551616) := by
  unfold toI64; split <;> omega

end MiniRust
