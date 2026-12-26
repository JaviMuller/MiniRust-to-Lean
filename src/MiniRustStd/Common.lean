import MiniRustStd.Memory.UncheckedLayout

/-!
# Definitions that the summaries of several topics share

How small values lie in memory, and facts about them. They are here and not beside the summary that needed them first, so that a module which
only wants the definition does not depend on that summary's proof.
-/

namespace MiniRust.Library
open MiniRust

open scoped MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-! ## Bytes of integers and layouts -/

/-- The dangling pointer of a `Vec` as the bytes of an alignment. -/
theorem u64Bytes_align {al : Nat} (h : ElemAlign al) : (u64Bytes al).toList = alignBytes al := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem u64Bytes_zero : (u64Bytes 0).toList = List.replicate 8 (.Init 0 none) := by decide

/-- The 16 bytes of an `Option<u64>`: the tag (0 for `None`, 1 for `Some`), then the value. -/
def optU64Bytes : Option Int → Array (AbstractByte BasicProvenance)
  | none => u64Bytes 0 ++ Array.replicate 8 .Uninit
  | some v => u64Bytes 1 ++ u64Bytes v

/-- The 4 bytes of a `u32` value, or of a `char`'s code point (little endian). -/
def u32Bytes (v : Int) : Bytes :=
  [.Init (UInt8.ofNat (v.toNat % 256)) none, .Init (UInt8.ofNat (v.toNat / 256 % 256)) none,
    .Init (UInt8.ofNat (v.toNat / 65536 % 256)) none, .Init (UInt8.ofNat (v.toNat / 16777216)) none]

theorem u32Bytes_ascii {v : Int} (h0 : 0 ≤ v) (h1 : v < 128) :
    u32Bytes v = [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] := by
  have e0 : v.toNat % 256 = v.toNat := by omega
  have e1 : v.toNat / 256 % 256 = 0 := by omega
  have e2 : v.toNat / 65536 % 256 = 0 := by omega
  have e3 : v.toNat / 16777216 = 0 := by omega
  simp only [u32Bytes, e0, e1, e2, e3]
  rfl

/-- The bytes of a `str` (or `[u8]`) in memory. -/
def strBytes (hs : List UInt8) : List (AbstractByte BasicProvenance) := hs.map fun b => .Init b none

/-! ## Arrays of known length, byte by byte -/

/-! ## Iterators in memory -/

/-- `slice::Iter<T>`'s fields: the pointer to the first element, the end's, the marker. -/
abbrev sliceIterF : List (Nat × Ty) :=
  [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, .Ptr (.Raw .None)), (16, .Tuple [] ⟨0, 1, none⟩ none)]

/-- The bytes of a `std::vec::IntoIter<T>` that owns the buffer `p` of capacity `cap` and has yielded none of its `n` elements:
buffer, first element, capacity, end (`library/alloc/src/vec/into_iter.rs`). -/
def intoIterV (sz al : Nat) (p : Option (Nat × Int)) (cap n : Int) : Bytes :=
  vecPtr al p ++ (vecPtr al p ++ ((u64Bytes cap).toList ++ vecPtrAt al p (sz * n)))

theorem intoIterV_length (sz al : Nat) (p : Option (Nat × Int)) (cap n : Int) : (intoIterV sz al p cap n).length = 32 := by
  rcases p with _ | ⟨kb, ab⟩ <;> simp [intoIterV, vecPtr, vecPtrAt, ptrBytes, u64Bytes]

/-! ## Arithmetic -/

theorem int_compare_lt {a b : Int} (h : a < b) : compare a b = .lt := Int.compare_eq_lt.mpr h

theorem int_compare_eq {a b : Int} (h : a = b) : compare a b = .eq := Int.compare_eq_eq.mpr h

theorem int_compare_gt {a b : Int} (h : b < a) : compare a b = .gt := Int.compare_eq_gt.mpr h

theorem natCast_lt_zero (n : Nat) : ((n : Int) < 0) = False := by simp

theorem flatten_length {sz : Nat} : ∀ {xs : List Bytes}, (∀ x ∈ xs, x.length = sz) → xs.flatten.length = sz * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatten_cons, List.length_append, flatten_length fun a ha => h a (List.mem_cons_of_mem _ ha), h x (List.mem_cons_self ..), List.length_cons, Nat.mul_add]
    omega

/-- The last byte of an `i64` in the form that its decoding takes. -/
theorem emod_top_byte' (x : Int) :
    (x % U64_MOD).toNat / 72057594037927936 % 256 = (x % U64_MOD).toNat / 72057594037927936 := Nat.mod_eq_of_lt (by omega)

/-! ## Memory -/

/-- A slot whose bytes the postcondition does not name, only their number. -/
theorem slot_size {A : List Allocation} {i n al : Nat} {a : Int} {w : Array (AbstractByte BasicProvenance)}
    (h : A[i]? = some ⟨w, a, al, .Stack, true, ()⟩) (hw : w.size = n) :
    ∃ w : Array (AbstractByte BasicProvenance), w.size = n ∧ A[i]? = some ⟨w, a, al, .Stack, true, ()⟩ := ⟨w, hw, h⟩

end MiniRust.Library
