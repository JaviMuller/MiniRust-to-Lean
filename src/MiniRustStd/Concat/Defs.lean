import MiniRustStd.Iter.SumCall
import MiniRustStd.Bundles.Concat
import MiniRustStd.Iter.MapAdaptor
import MiniRustStd.Slice.IterNext
import MiniRustStd.Iter.SliceFoldLoop
import MiniRustStd.Slice.Basic
import MiniRustStd.Vec.WithCapacity
import MiniRustStd.Vec.DropAny

/-!
# The memory of `concat`

The `Vec` that `concat` fills, its iterator over the sequences and its frame at the head of the loop; what the first `i` sequences
contribute to length and contents.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The fields of `Map<slice::Iter<V>, F>` for a closure without environment. -/
abbrev concatMapF : List (Nat × Ty) := [(0, (iterV sliceIterF).ty), (16, .Tuple [] ⟨0, 1, none⟩ none)]

/-- `&[T]`. -/
abbrev sliceRefV (sz al : Nat) : VTy := ⟨.Ptr (.Ref .Immutable ⟨.Slice sz al, true, .Slice [], true, true⟩), 16, 8⟩

/-- The number of elements in the first `i` of the sequences, `m i` in each. -/
def concatLen (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => concatLen m i + m i

/-- The buffer `d` with the elements of the first `i` sequences (`s i` their bytes) written. -/
def concatFill (sz : Nat) (m : Nat → Nat) (s : Nat → Bytes) (d : Bytes) : Nat → Bytes
  | 0 => d
  | i + 1 => (concatFill sz m s d i).take (sz * concatLen m i) ++ (s i ++ (concatFill sz m s d i).drop (sz * concatLen m i + sz * m i))

/-- The memory `A` with the header (at `k7`) and the buffer of a `Vec` of capacity `N` changed: length `len`, bytes `d`. -/
def vecMem (al N k7 : Nat) (a7 : Int) (p : Option (Nat × Int)) (A : List Allocation) (len : Nat) (d : Bytes) : List Allocation :=
  (match p with
    | none => A
    | some (kb, ab) => A.set kb ⟨d.toArray, ab, al, .Heap, true, ()⟩).set k7 ⟨(vecHdr N (vecPtr al p) len).toArray, a7, 8, .Stack, true, ()⟩

/-- `concat`'s memory when `i` sequences are copied: the `Vec`, the iterator (at `k12`) and the last discriminant (at `k18`). -/
def concatMem (es ks0 : Nat) (a0 : Int) (n al N k7 k12 k18 : Nat) (a7 a12 a18 : Int) (p : Option (Nat × Int)) (A : List Allocation) (i len : Nat) (d : Bytes)
    (d18 : Array (AbstractByte BasicProvenance)) : List Allocation :=
  vecMem al N k7 a7 p ((A.set k12 ⟨(ptrBytes ks0 (a0 + es * i) ++ ptrBytes ks0 (a0 + es * n)).toArray, a12, 8, .Stack, true, ()⟩).set k18 ⟨d18, a18, 8, .Stack, true, ()⟩) len d

/-- `concat`'s frame at statement `t` of block `b`, for its live locals. -/
def concatFrame (f : Function) (v0 v1 v13 v19 v2 v9 v10 : ThinPointer BasicProvenance) (k7 k12 k18 : Nat) (a7 a12 a18 : Int) (spa : StackPopAction BasicMemory) (b t : Nat) :
    StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, v0), (⟨1⟩, v1), (⟨13⟩, v13), (⟨18⟩, ⟨a18, some (⟨k18⟩, ())⟩), (⟨19⟩, v19), (⟨2⟩, v2), (⟨7⟩, ⟨a7, some (⟨k7⟩, ())⟩), (⟨9⟩, v9),
      (⟨10⟩, v10), (⟨12⟩, ⟨a12, some (⟨k12⟩, ())⟩)]
    stack_pop_action := spa
    next_block := ⟨b⟩
    next_stmt := t
    extra := () }

/-- The bytes of the first `i` sequences. -/
def concatBytes (s : Nat → Bytes) : Nat → Bytes
  | 0 => []
  | i + 1 => concatBytes s i ++ s i

theorem vecMem_length {al N k7 : Nat} {a7 : Int} {p : Option (Nat × Int)} {A : List Allocation} {len : Nat} {d : Bytes} : (vecMem al N k7 a7 p A len d).length = A.length := by
  rcases p with _ | ⟨kb, ab⟩ <;> simp [vecMem]

theorem concatMem_length {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} : (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18).length = A.length := by
  simp [concatMem, vecMem_length]

theorem concatMem_get7 {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (h : k7 < A.length) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18)[k7]? = some ⟨(vecHdr N (vecPtr al p) len).toArray, a7, 8, .Stack, true, ()⟩ := by
  rcases p with _ | ⟨kb, ab⟩ <;> simp [concatMem, vecMem, h]

theorem concatMem_get12 {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (h : k12 < A.length) (n1 : k7 ≠ k12) (n3 : k12 ≠ k18) (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18)[k12]? = some ⟨(ptrBytes ks0 (a0 + es * i) ++ ptrBytes ks0 (a0 + es * n)).toArray, a12, 8, .Stack, true, ()⟩ := by
  rcases p with _ | ⟨kb, ab⟩
  · simp [concatMem, vecMem, List.getElem?_set, h, n1, n3.symm]
  · have := (gb kb ab rfl).2.2.1
    simp [concatMem, vecMem, List.getElem?_set, h, n1, n3.symm, this]

theorem concatMem_get18 {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (h : k18 < A.length) (n2 : k7 ≠ k18) (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18)[k18]? = some ⟨d18, a18, 8, .Stack, true, ()⟩ := by
  rcases p with _ | ⟨kb, ab⟩
  · simp [concatMem, vecMem, List.getElem?_set, h, n2]
  · have := (gb kb ab rfl).2.2.2
    simp [concatMem, vecMem, List.getElem?_set, h, n2, this]

theorem concatMem_getb {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} {kb : Nat} {ab : Int} (hp : p = some (kb, ab)) (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18)[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩ := by
  subst hp
  obtain ⟨h1, h2, -, -⟩ := gb kb ab rfl
  simp [concatMem, vecMem, List.getElem?_set, h1, h2.symm]

/-- The next iterator and discriminant. -/
theorem concatMem_set {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (n1 : k7 ≠ k12) (n2 : k7 ≠ k18) (n3 : k12 ≠ k18) (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) (i' : Nat) (d' : Array (AbstractByte BasicProvenance)) :
    ((concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18).set k12 ⟨(ptrBytes ks0 (a0 + es * i') ++ ptrBytes ks0 (a0 + es * n)).toArray, a12, 8, .Stack, true, ()⟩).set k18 ⟨d', a18, 8, .Stack, true, ()⟩ =
      concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i' len d d' := by
  rcases p with _ | ⟨kb, ab⟩
  · simp only [concatMem, vecMem]
    rw [List.set_comm _ _ n1, List.set_comm _ _ n2, List.set_comm _ _ n3.symm, List.set_set, List.set_set]
  · obtain ⟨-, -, h12, h18⟩ := gb kb ab rfl
    simp only [concatMem, vecMem]
    rw [List.set_comm _ _ n1, List.set_comm _ _ n2, List.set_comm _ _ h12, List.set_comm _ _ h18, List.set_comm _ _ n3.symm, List.set_set, List.set_set]

/-- The next discriminant. -/
theorem concatMem_set18 {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (n2 : k7 ≠ k18) (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) (d' : Array (AbstractByte BasicProvenance)) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18).set k18 ⟨d', a18, 8, .Stack, true, ()⟩ = concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d' := by
  rcases p with _ | ⟨kb, ab⟩
  · simp only [concatMem, vecMem]
    rw [List.set_comm _ _ n2, List.set_set]
  · obtain ⟨-, -, -, h18⟩ := gb kb ab rfl
    simp only [concatMem, vecMem]
    rw [List.set_comm _ _ n2, List.set_comm _ _ h18, List.set_set]

/-- The next contents of the `Vec`. -/
theorem vecMem_concatMem {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (gb : ∀ kb ab, p = some (kb, ab) → kb < A.length ∧ kb ≠ k7 ∧ kb ≠ k12 ∧ kb ≠ k18) (len' : Nat) (d1 : Bytes) :
    vecMem al N k7 a7 p (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18) len' d1 = concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len' d1 d18 := by
  rcases p with _ | ⟨kb, ab⟩
  · simp only [concatMem, vecMem, List.set_set]
  · obtain ⟨-, h7, -, -⟩ := gb kb ab rfl
    simp only [concatMem, vecMem]
    rw [List.set_comm _ _ h7.symm, List.set_set, List.set_set]

/-- What lies before the locals does not change. -/
theorem concatMem_prefix {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {P L0 : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (h7 : P.length ≤ k7) (h12 : P.length ≤ k12) (h18 : P.length ≤ k18) (gb : ∀ kb ab, p = some (kb, ab) → P.length ≤ kb) :
    ∃ L, concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p (P ++ L0) i len d d18 = P ++ L := by
  rcases p with _ | ⟨kb, ab⟩
  · exact ⟨_, by simp only [concatMem, vecMem]; rw [List.set_append_right _ _ h12, List.set_append_right _ _ h18, List.set_append_right _ _ h7]⟩
  · have hb := gb kb ab rfl
    exact ⟨_, by simp only [concatMem, vecMem]; rw [List.set_append_right _ _ h12, List.set_append_right _ _ h18, List.set_append_right _ _ hb, List.set_append_right _ _ h7]⟩

/-- The memory at the head of the loop, before the first sequence. -/
theorem concatMem_self {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} (h7 : A[k7]? = some ⟨(vecHdr N (vecPtr al p) len).toArray, a7, 8, .Stack, true, ()⟩)
    (h12 : A[k12]? = some ⟨(ptrBytes ks0 (a0 + es * i) ++ ptrBytes ks0 (a0 + es * n)).toArray, a12, 8, .Stack, true, ()⟩)
    (h18 : A[k18]? = some ⟨d18, a18, 8, .Stack, true, ()⟩) (hb : ∀ kb ab, p = some (kb, ab) → A[kb]? = some ⟨d.toArray, ab, al, .Heap, true, ()⟩) :
    concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18 = A := by
  have key : ∀ (B : List Allocation) (j : Nat) (x : Allocation), B[j]? = some x → B.set j x = B := by
    intro B j x h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact List.set_getElem_self hj
  simp only [concatMem, vecMem]
  rw [key _ _ _ h12, key _ _ _ h18]
  rcases p with _ | ⟨kb, ab⟩
  · exact key _ _ _ h7
  · dsimp only
    rw [key _ _ _ (hb kb ab rfl), key _ _ _ h7]

theorem concatLen_succ (m : Nat → Nat) (i : Nat) : concatLen m (i + 1) = concatLen m i + m i := rfl

theorem concatLen_mono (m : Nat → Nat) {i j : Nat} (h : i ≤ j) : concatLen m i ≤ concatLen m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem concatBytes_length {sz : Nat} {m : Nat → Nat} {s : Nat → Bytes} : ∀ {n : Nat}, (∀ i, i < n → (s i).length = sz * m i) → (concatBytes s n).length = sz * concatLen m n
  | 0, _ => by simp [concatBytes, concatLen]
  | n + 1, h => by
    rw [concatBytes, List.length_append, concatBytes_length (fun i hi => h i (by omega)), h n (by omega), concatLen, Nat.mul_add]

/-- The buffer after the first `i` sequences: their bytes in front, the rest as it was. -/
theorem concatFill_eq {sz : Nat} {m : Nat → Nat} {s : Nat → Bytes} {d : Bytes} {n : Nat} (h : ∀ i, i < n → (s i).length = sz * m i) :
    concatFill sz m s d n = concatBytes s n ++ d.drop (sz * concatLen m n) := by
  induction n with
  | zero => simp [concatFill, concatBytes, concatLen]
  | succ n ih =>
    replace ih := ih (fun i hi => h i (by omega))
    have hl := concatBytes_length (fun i hi => h i (show i < n + 1 by omega)) (n := n)
    simp only [concatFill, concatBytes, concatLen]
    rw [ih, ← hl, List.take_left, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_drop, Nat.mul_add, hl]

/-- A buffer of the right size is full at the end. -/
theorem concatFill_full {sz : Nat} {m : Nat → Nat} {s : Nat → Bytes} {d : Bytes} {n : Nat} (h : ∀ i, i < n → (s i).length = sz * m i)
    (hd : d.length = sz * concatLen m n) : concatFill sz m s d n = concatBytes s n := by
  rw [concatFill_eq h, List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem concatFill_length {sz : Nat} {m : Nat → Nat} {s : Nat → Bytes} {d : Bytes} {n i : Nat} (h : ∀ i, i < n → (s i).length = sz * m i) (hi : i ≤ n)
    (hd : sz * concatLen m n ≤ d.length) : (concatFill sz m s d i).length = d.length := by
  have hl := concatBytes_length (fun j hj => h j (show j < n by omega)) (n := i)
  have := Nat.mul_le_mul_left sz (concatLen_mono m hi)
  rw [concatFill_eq (fun j hj => h j (by omega)), List.length_append, List.length_drop, hl]; omega

/-- The bounds of a slice's size, for the products as `omega` meets them. -/
theorem sizeFacts {sz n : Nat} (hs : 0 < sz) (h : sz * n ≤ 9223372036854775807) :
    (0 : Int) ≤ (n : Int) * sz ∧ (n : Int) * sz ≤ 9223372036854775807 ∧ (0 : Int) ≤ (sz : Int) * n ∧ (sz : Int) * n ≤ 9223372036854775807 ∧ (n : Int) ≤ (sz : Int) * n ∧ (n : Int) ≤ (n : Int) * sz := by
  have h1 : (sz : Int) * n ≤ 9223372036854775807 := by exact_mod_cast h
  have h2 : (n : Int) ≤ (sz : Int) * n := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  have e : (n : Int) * sz = (sz : Int) * n := Int.mul_comm _ _
  rw [e]
  omega

/-- A slice of `n` elements at `q` in `A` whose bytes are `s`. -/
def SliceBytes (sz al : Nat) (A : List Allocation) (n : Nat) (s : Bytes) : Option (Nat × Int) → Prop
  | none => n = 0 ∧ s = []
  | some (k, a) => ∃ (sa : Int) (als : Nat) (kd : AllocationKind) (sl sr : Bytes),
      A[k]? = some ⟨(sl ++ s ++ sr).toArray, sa, als, kd, true, ()⟩ ∧ s.length = sz * n ∧ a = sa + sl.length ∧
      a % al = 0 ∧ LocalAddr sa 1 (sl.length + s.length + sr.length) ∧ sz * n ≤ 9223372036854775807

theorem SliceBytes.ref {sz al : Nat} {A : List Allocation} {n : Nat} {s : Bytes} : ∀ {q : Option (Nat × Int)}, SliceBytes sz al A n s q → SliceRef sz al A n q
  | none, h => h.1
  | some (_, _), ⟨sa, als, kd, sl, sr, h1, h2, h3, h4, h5, h6⟩ => ⟨sa, als, kd, sl, s, sr, h1, h2, h3, h4, h5, h6⟩

theorem SliceBytes.length {sz al : Nat} {A : List Allocation} {n : Nat} {s : Bytes} : ∀ {q : Option (Nat × Int)}, SliceBytes sz al A n s q → s.length = sz * n
  | none, h => by rw [h.1, h.2]; rfl
  | some (_, _), ⟨_, _, _, _, _, _, h2, _⟩ => h2

theorem getElem?_set_or {α : Type} {L : List α} {j k : Nat} {a x : α} (h : (L.set k x)[j]? = some a) : (j = k ∧ x = a) ∨ (j ≠ k ∧ L[j]? = some a) := by
  rw [List.getElem?_set] at h
  split at h
  · rename_i e
    split at h
    · exact .inl ⟨e.symm, Option.some.inj h⟩
    · cases h
  · rename_i e
    exact .inr ⟨fun g => e g.symm, h⟩

theorem concatMem_ne {es ks0 : Nat} {a0 : Int} {n al N k7 k12 k18 : Nat} {a7 a12 a18 : Int} {p : Option (Nat × Int)} {A : List Allocation} {i len : Nat} {d : Bytes}
    {d18 : Array (AbstractByte BasicProvenance)} {k : Nat} (h7 : k ≠ k7) (h12 : k ≠ k12) (h18 : k ≠ k18) (hb : ∀ kb ab, p = some (kb, ab) → k ≠ kb) :
    (concatMem es ks0 a0 n al N k7 k12 k18 a7 a12 a18 p A i len d d18)[k]? = A[k]? := by
  rcases p with _ | ⟨kb, ab⟩
  · simp only [concatMem, vecMem]
    rw [List.getElem?_set_ne h7.symm, List.getElem?_set_ne h18.symm, List.getElem?_set_ne h12.symm]
  · have := hb kb ab rfl
    simp only [concatMem, vecMem]
    rw [List.getElem?_set_ne h7.symm, List.getElem?_set_ne this.symm, List.getElem?_set_ne h18.symm, List.getElem?_set_ne h12.symm]

/-- Every allocation of `L`, whose first has the id `n`, satisfies `R` with its id. -/
def EachAt (n : Nat) (R : Allocation → Nat → Prop) (L : List Allocation) : Prop := ∀ (j : Nat) (a : Allocation), L[j]? = some a → R a (n + j)

theorem EachAt.nil {n : Nat} {R : Allocation → Nat → Prop} : EachAt n R [] := fun j a h => by simp at h

theorem EachAt.cons_iff {n : Nat} {R : Allocation → Nat → Prop} {a : Allocation} {L : List Allocation} : EachAt n R (a :: L) ↔ R a n ∧ EachAt (n + 1) R L := by
  constructor
  · intro h
    exact ⟨h 0 a rfl, fun j b hb => by have := h (j + 1) b (by simpa using hb); rwa [show n + 1 + j = n + (j + 1) by omega]⟩
  · rintro ⟨h0, h⟩ (_ | j) b hb
    · simp at hb; subst hb; exact h0
    · have := h j b (by simpa using hb); rwa [show n + (j + 1) = n + 1 + j by omega]

theorem EachAt.append_iff {n : Nat} {R : Allocation → Nat → Prop} {L1 L2 : List Allocation} : EachAt n R (L1 ++ L2) ↔ EachAt n R L1 ∧ EachAt (n + L1.length) R L2 := by
  constructor
  · intro h
    refine ⟨fun j b hb => h j b ?_, fun j b hb => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb
    · have := h (L1.length + j) b (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hb)
      rwa [Nat.add_assoc]
  · rintro ⟨h1, h2⟩ j b hb
    rcases Nat.lt_or_ge j L1.length with hj | hj
    · exact h1 j b (by rwa [List.getElem?_append_left hj] at hb)
    · have := h2 (j - L1.length) b (by rwa [List.getElem?_append_right hj] at hb)
      rwa [show n + L1.length + (j - L1.length) = n + j by omega] at this

theorem EachAt.of_dead {n : Nat} {R : Allocation → Nat → Prop} {L : List Allocation} (h : ∀ a ∈ L, a.live = false ∧ a.kind = .Stack)
    (hR : ∀ a k, a.live = false ∧ a.kind = .Stack → R a k) : EachAt n R L := fun _ a ha => hR a _ (h a (List.mem_of_getElem? ha))

theorem concatLen_sum (m : Nat → Nat) : ∀ n, sumFrom (fun i => (m i : Int)) 0 n = concatLen m n
  | 0 => rfl
  | n + 1 => by
    rw [sumFrom_succ, concatLen_sum m n, Nat.zero_add]
    exact (Int.natCast_add _ _).symm

theorem concatLen_le (m : Nat → Nat) : ∀ {i n : Nat}, i ≤ n → concatLen m i ≤ concatLen m n
  | i, 0, h => by rw [Nat.le_zero.mp h]
  | i, n + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact Nat.le_trans (concatLen_le m (Nat.le_of_lt_succ h)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

end MiniRust.Library
