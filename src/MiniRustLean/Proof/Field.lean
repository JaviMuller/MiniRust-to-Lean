import MiniRustLean.Proof.Layout

/-!
# A field of a value stored in an allocation

The library summaries (`Library/`) state an allocation's bytes as a list with the value's fields
in it (`dl ++ vecHdr cap p n ++ dr`). Symbolic execution reads a field by `drop`/`take` at its
offset, and writes one byte by byte: a store of an 8-byte value is eight `List.set`s. This file
has the lemmas that turn both back into the field, and the simp sets that add them to
`minirust_simps`, for a summary to open (`open scoped MiniRust.Simps.Field`):

* `Simps.Field`: the offset of a field inside a value at offset `n` (`Int.toNat_add_add_sub`)
  and `drop` past the prefix before it (`List.drop_length_add`).
* `Simps.Sublist`: `take`/`drop` of an append at the boundary.
* `Simps.Prefix`: reads and writes in the part of the allocation list before the new ones.

They are scoped, not global: the step `simp` of a proof that does not open them is unchanged.
The writes (`List.set8`, …) are stated for explicit `rw`: which form applies depends on what the
caller knows of the list. `signed64_emod_emod` (`signed32_emod_emod`) is the `i64` (`i32`) that a
store writes back unchanged.
-/

namespace MiniRust

/-- `drop` past a prefix (a field after the prefix `dl`). -/
theorem List.drop_length_add {α} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).drop (l₁.length + i) = l₂.drop i := by
  simp [List.drop_append]

theorem List.drop_add_length {α} (l₁ l₂ : List α) (i : Nat) :
    (l₁ ++ l₂).drop (i + l₁.length) = l₂.drop i := by
  rw [Nat.add_comm]; exact List.drop_length_add l₁ l₂ i

/-- The offset of a field at `c` inside a value at offset `n` of an allocation at `a`. -/
theorem Int.toNat_add_add_sub (a : Int) (n : Nat) (c : Int) (hc : 0 ≤ c) :
    (a + ↑n + c - a).toNat = n + c.toNat := by omega

/-- Eight consecutive `set`s from `i` write the list `[b0, …, b7]` over `l` at `i`. -/
theorem List.set8 {α} (l : List α) (i : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : α) (h : i + 8 ≤ l.length) :
    ((((((((l.set i b0).set (i + 1) b1).set (i + 2) b2).set (i + 3) b3).set (i + 4) b4).set
      (i + 5) b5).set (i + 6) b6).set (i + 7) b7) =
      l.take i ++ [b0, b1, b2, b3, b4, b5, b6, b7] ++ l.drop (i + 8) := by
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j i with hj | hj
  · rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega)]
    simp (disch := omega) only [List.getElem?_set_ne, List.getElem?_take_of_lt]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hl : (l.take i).length = i := by rw [List.length_take]; omega
    rw [List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ 8 ≤ d)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hd
    all_goals try (simp (disch := first | omega | (simp only [List.length_set]; omega)) only [List.getElem?_set_ne,
      List.getElem?_set_self, Nat.add_zero, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ]; done)
    rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp (disch := omega) only [List.getElem?_set_ne, List.getElem?_drop, List.length_cons,
      List.length_nil]
    congr 1; omega

/-- Eight consecutive `set`s at `a - d`, …, `a + 7 - d` (a write at `a` into the part of a list
after a prefix of length `d`) write `[b0, …, b7]` at `a - d`. -/
theorem List.set8_sub {α} (l : List α) (a d : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : α) (hd : d ≤ a)
    (h : a - d + 8 ≤ l.length) :
    ((((((((l.set (a - d) b0).set (a + 1 - d) b1).set (a + 2 - d) b2).set (a + 3 - d) b3).set
      (a + 4 - d) b4).set (a + 5 - d) b5).set (a + 6 - d) b6).set (a + 7 - d) b7) =
      l.take (a - d) ++ [b0, b1, b2, b3, b4, b5, b6, b7] ++ l.drop (a - d + 8) := by
  simp only [Nat.sub_add_comm hd]
  exact List.set8 l (a - d) b0 b1 b2 b3 b4 b5 b6 b7 h

/-- Eight `set`s at `0, …, 7` of a list of length 8 replace it (a store over a field whose old
bytes are unknown). -/
theorem List.set8_of_length {α} (l : List α) (h : l.length = 8) (b0 b1 b2 b3 b4 b5 b6 b7 : α) :
    ((((((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).set 5 b5).set 6 b6).set 7 b7) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- Eight `set`s at `0, …, 7` of a list of at least 8 elements replace its first eight (a store at
the start of a buffer). -/
theorem List.set8_zero {α} (l : List α) (h : 8 ≤ l.length) (b0 b1 b2 b3 b4 b5 b6 b7 : α) :
    ((((((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).set 5 b5).set 6 b6).set 7 b7) =
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: l.drop 8 := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => simp at h

/-- The sign wrap of a decoded `i64`, re-encoded (`decode_signed64_emod`, then `% 2^64`), is the
encoding of the value: a stored `i64` written back unchanged. In the executor's simp set, so that
a machine that stored a decoded `i64` matches a summary's entry machine with `i64Bytes v`. -/
@[minirust_simps] theorem signed64_emod_emod (z : Int) :
    (if 9223372036854775808 ≤ z % 18446744073709551616 then
      z % 18446744073709551616 - 18446744073709551616 else z % 18446744073709551616) %
        18446744073709551616 = z % 18446744073709551616 := by
  split <;> omega

/-- `signed64_emod_emod` for `i32`. -/
@[minirust_simps] theorem signed32_emod_emod (z : Int) :
    (if 2147483648 ≤ z % 4294967296 then z % 4294967296 - 4294967296 else z % 4294967296) %
        4294967296 = z % 4294967296 := by
  split <;> omega

namespace Simps.Field
attribute [scoped minirust_simps] Int.toNat_add_add_sub Nat.add_sub_add_left List.drop_length_add
  List.drop_add_length
end Simps.Field

namespace Simps.Sublist
attribute [scoped minirust_simps] List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length
end Simps.Sublist

namespace Simps.Prefix
attribute [scoped minirust_simps] List.getElem_append_left List.getElem?_append_left
  List.set_append_left
end Simps.Prefix

end MiniRust
