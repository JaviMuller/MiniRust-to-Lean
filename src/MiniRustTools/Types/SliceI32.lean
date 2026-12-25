import MiniRustCore.Values.Slice

/-!
# Slices of `i32` in proofs

`i32Data ys`: the data of an allocation that holds the `i32` values `ys`, as `i64Data` (`MiniRustCore/Values/Slice.lean`) for `i64`. A load of
element `k` gives `i32Bytes ys[k]` (`i32Data_load`) and a store to it gives `i32Data (ys.set k v)` (`i32Data_set`: the 4
single-byte updates of a store). Both take the byte offset as any `o = 4 * k`: a caller states them at the offset that the
execution produces, for an element of a part of an array as well.
-/

namespace MiniRust

/-- The data of an allocation holding the `i32` values `ys`. -/
def i32Data (ys : List Int) : List (AbstractByte BasicProvenance) := ys.flatMap fun y => (i32Bytes y).toList

theorem i32Bytes_length (y : Int) : (i32Bytes y).toList.length = 4 := rfl

theorem i32Data_length (ys : List Int) : (i32Data ys).length = 4 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have : i32Data (y :: ys) = (i32Bytes y).toList ++ i32Data ys := rfl
    rw [this, List.length_append, ih, i32Bytes_length, List.length_cons]; omega

/-- The values around element `k`. -/
theorem i32Data_split (ys : List Int) (k : Nat) (hk : k < ys.length) :
    i32Data ys = i32Data (ys.take k) ++ (i32Bytes ys[k]).toList ++ i32Data (ys.drop (k + 1)) := by
  have h : ys = ys.take k ++ ys[k] :: ys.drop (k + 1) := by simp
  conv => lhs; rw [h]
  simp only [i32Data, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem i32Data_take_length (ys : List Int) (k : Nat) (hk : k < ys.length) : (i32Data (ys.take k)).length = 4 * k := by
  rw [i32Data_length, List.length_take, Nat.min_eq_left (by omega)]

/-- **A load of element `k`**, at the byte offset `o`. -/
theorem i32Data_load (ys : List Int) (k : Nat) (hk : k < ys.length) (o : Nat) (ho : o = 4 * k) :
    List.take 4 (List.drop o (i32Data ys)) = (i32Bytes ys[k]).toList := by
  rw [i32Data_split ys k hk, List.append_assoc, List.drop_left' (by rw [i32Data_take_length ys k hk, ho]), List.take_left' (i32Bytes_length _)]

/-- **A store of `v` to element `k`**, at the byte offset `o`: the bytes `b0`, …, `b3` of `v`. -/
theorem i32Data_set (ys : List Int) (k : Nat) (hk : k < ys.length) (v : Int) (o : Nat) (ho : o = 4 * k) {b0 b1 b2 b3 : AbstractByte BasicProvenance}
    (hv : (i32Bytes v).toList = [b0, b1, b2, b3]) :
    ((((i32Data ys).set o b0).set (o + 1) b1).set (o + 2) b2).set (o + 3) b3 = i32Data (ys.set k v) := by
  have hset : ys.set k v = ys.take k ++ v :: ys.drop (k + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hk]
  have h2 : i32Data (ys.set k v) = i32Data (ys.take k) ++ [b0, b1, b2, b3] ++ i32Data (ys.drop (k + 1)) := by
    rw [hset, ← hv]; simp only [i32Data, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [h2, i32Data_split ys k hk, ho, ← i32Data_take_length ys k hk]
  simp only [i32Bytes]
  rw [set_append_mid0 _ _ _ _ (by simp)]
  repeat rw [set_append_mid _ _ _ _ _ (by simp)]
  simp only [List.set_cons_succ, List.set_cons_zero]

end MiniRust
