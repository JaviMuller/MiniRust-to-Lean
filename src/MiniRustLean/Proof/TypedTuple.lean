import MiniRustLean.Proof.BoxPayload

/-!
# Tuples and structs of one or two fields of opaque types

`TypedAt` of a struct from that of its fields (`TypedAt.tuple`), for the tuples in which std passes the arguments of
closures: `(x,)`, and `((), x)` and `(a, x)` for the closure of a `fold`.
-/

set_option autoImplicit false

namespace MiniRust

theorem alignTo_self {sz al : Nat} (hal : 0 < al) (hsa : sz % al = 0) : Size.alignTo sz al = sz := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hsa
  simp only [Size.alignTo, if_neg (Nat.pos_iff_ne_zero.mp hal)]
  rw [show al * q + al - 1 = al - 1 + al * q by omega, Nat.add_mul_div_left _ _ hal, Nat.div_eq_of_lt (by omega), Nat.zero_add,
    Nat.mul_comm]

/-- The size of a struct whose fields end at a multiple of its alignment, as the executor computes it. -/
theorem size_padded {s a : Nat} (h : s % a = 0) (ha : 0 < a) : (s + a - 1) / a * a = s := by
  have := alignTo_self ha h
  simpa only [Size.alignTo, if_neg (Nat.pos_iff_ne_zero.mp ha)] using this

namespace Simps.TypedTuple
attribute [scoped minirust_simps] size_padded
end Simps.TypedTuple

/-- A struct with one field, which fills it. -/
theorem TypedAt.tuple1 {pre : List Allocation} {pt : Ty} {sz al : Nat} {v : Val BasicMemory} {y : Bytes}
    (h : TypedAt pre pt v y) (hpt : pt.layout T = .Sized sz al) (hal : 0 < al) (hsa : sz % al = 0) (hl : y.length = sz) :
    TypedAt pre (.Tuple [(0, pt)] ⟨sz, al, none⟩ none) (.Tuple [v]) y := by
  have hs : (pt.layout T).size? = some sz := by rw [hpt]; rfl
  have hn : pt.sizeN = sz := by simp [Ty.sizeN, hs]
  refine TypedAt.tuple (hf := FieldsAt.cons h hs (by omega) ?_ trivial) (hl := by rw [hl]; exact (alignTo_self hal hsa).symm) (hpad := ?_)
  · rw [List.drop_zero, List.take_of_length_le (by omega)]
  · intro i hi hf
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, hn] at hf
    have := inRange_false.mp hf
    omega

/-- A struct with a zero-sized field before the one that fills it. -/
theorem TypedAt.tuple01 {pre : List Allocation} {ta pt : Ty} {la sz al : Nat} {va v : Val BasicMemory} {y : Bytes}
    (ha : TypedAt pre ta va []) (h : TypedAt pre pt v y) (hta : ta.layout T = .Sized 0 la)
    (hpt : pt.layout T = .Sized sz al) (hal : 0 < al) (hsa : sz % al = 0) (hl : y.length = sz) :
    TypedAt pre (.Tuple [(0, ta), (0, pt)] ⟨sz, al, none⟩ none) (.Tuple [va, v]) y := by
  have hs : (pt.layout T).size? = some sz := by rw [hpt]; rfl
  have hs0 : (ta.layout T).size? = some 0 := by rw [hta]; rfl
  have hn : pt.sizeN = sz := by simp [Ty.sizeN, hs]
  refine TypedAt.tuple (hf := FieldsAt.cons ha hs0 (by omega) rfl (FieldsAt.cons h hs (by omega) ?_ trivial)) (hl := by rw [hl]; exact (alignTo_self hal hsa).symm)
    (hpad := ?_)
  · rw [List.drop_zero, List.take_of_length_le (by omega)]
  · intro i hi hf
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, hn] at hf
    have := inRange_false.mp hf.2
    omega

/-- `()`. -/
theorem TypedAt.unit (pre : List Allocation) : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
  TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi _ => absurd hi (by simp))

end MiniRust
