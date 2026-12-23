import MiniRustLean.Proof.VecLayout

/-!
# A reference to a slice, for every element type

The memory a `&[T]` or `&mut [T]` of `n` elements needs, `T` of `sz` bytes aligned to `al`: `SliceRef sz al A n q`,
where the pointer `q` is `some (k, a)` (the address `a`, in the allocation `k`) or `none` (dangling, the address `al`:
the slice of a `Vec` that never allocated). Its bytes are `vecPtr al q ++ u64Bytes n`, those of the pointer behind
which its elements end `vecPtrAt al q (sz * n)`. The slice of a `Vec` is one (`VecBuf.sliceRef`), and so is any part of
an array of a caller.
-/

namespace MiniRust

/-- **The memory `A` holds a slice of `n` elements behind the pointer `q`**: `sz * n` bytes from the address `a` on in
the live allocation `k` (the bytes `S`, between `sl` and `sr`). -/
def SliceRef (sz al : Nat) (A : List Allocation) (n : Nat) : Option (Nat × Int) → Prop
  | none => n = 0
  | some (k, a) => ∃ (sa : Int) (als : Nat) (kd : AllocationKind) (sl S sr : Bytes),
      A[k]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kd, true, ()⟩ ∧ S.length = sz * n ∧ a = sa + sl.length ∧
      a % al = 0 ∧ LocalAddr sa 1 (sl.length + S.length + sr.length) ∧ sz * n ≤ 9223372036854775807

theorem SliceRef.append {sz al : Nat} {A : List Allocation} {n : Nat} (L : List Allocation) :
    ∀ {q : Option (Nat × Int)}, SliceRef sz al A n q → SliceRef sz al (A ++ L) n q
  | none, h => h
  | some (k, a), ⟨sa, als, kd, sl, S, sr, h, h'⟩ =>
    ⟨sa, als, kd, sl, S, sr, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, h'⟩

/-- The slice reads one allocation only. -/
theorem SliceRef.frame {sz al : Nat} {A B : List Allocation} {n : Nat} :
    ∀ {q : Option (Nat × Int)}, SliceRef sz al A n q → (∀ k a, q = some (k, a) → B[k]? = A[k]?) → SliceRef sz al B n q
  | none, h, _ => h
  | some (k, a), ⟨sa, als, kd, sl, S, sr, h, h'⟩, hk => ⟨sa, als, kd, sl, S, sr, (hk k a rfl).trans h, h'⟩

/-- **The first `n` elements of a `Vec`'s buffer are a slice**: what `Vec::deref` returns. -/
theorem VecBuf.sliceRef {sz al : Nat} {A : List Allocation} {cap n : Nat} {p : Option (Nat × Int)} {d : Bytes}
    (h : VecBuf sz al A cap p d) (hn : n ≤ cap) : SliceRef sz al A n p := by
  rcases p with _ | ⟨k, a⟩
  · have := h.1; show n = 0; omega
  · obtain ⟨-, h1, hk, ⟨h2, h3, h4⟩, hl⟩ := h
    have hm : sz * n ≤ sz * cap := Nat.mul_le_mul_left _ hn
    have ht : (d.take (sz * n)).length = sz * n := by simp; omega
    have hd : (d.drop (sz * n)).length = d.length - sz * n := by simp
    refine ⟨a, al, .Heap, [], d.take (sz * n), d.drop (sz * n), by simpa using hk, ht, by simp, h2, ⟨by simp, h3, ?_⟩,
      by omega⟩
    rw [ht, hd]; simp only [List.length_nil]; omega

/-- `minirust_call`'s discharger for a callee's `SliceRef` hypothesis: the caller's, in `pre ++ …`, or its `Vec`'s. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      repeat (first
        | assumption
        | refine SliceRef.append _ ?_
        | (refine VecBuf.sliceRef (by assumption) ?_; omega))
      done))

/-- … and for `q ≠ r`: the return place, an allocation of the caller itself, is not the slice's. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      intro k a h
      first | (cases h; done) | (cases h; minirust_facts; omega)))

end MiniRust
