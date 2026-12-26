import MiniRustStd.Iter.MaxCall
import MiniRustStd.Iter.MinCall
/-!
# The rows of calls of the closures of `max` and `min`

`maxIdx g n` is the place of the greatest of `g 0`, …, `g n` (of equal ones the last, as `max` takes it), `minIdx g n` the first place of the smallest.
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The element `x` of an integer type of 8 bytes is in the memory `A` at the address `a`** in the allocation `k`. -/
def IntAt (sg : Signedness) (A : List Allocation) (k : Nat) (a x : Int) : Prop :=
  ∃ (sa : Int) (als : Nat) (kd : AllocationKind) (dl dr : Bytes), EnvIn A k sa als kd dl (intBytes sg x) dr 8 ∧ a = sa + dl.length

/-- The elements of a slice of integers, from the bytes of its allocation. -/
theorem IntAt.of_data {sg : Signedness} {A : List Allocation} {k : Nat} {sa : Int} {als : Nat} {kd : AllocationKind} {sl sr : Bytes} {xs : List Int}
    (h : A[k]? = some ⟨(sl ++ (xs.flatMap (intBytes sg) ++ sr)).toArray, sa, als, kd, true, ()⟩) (hal : (sa + sl.length) % 8 = 0)
    (hax : LocalAddr sa 1 (sl.length + 8 * xs.length + sr.length)) (i : Nat) (hi : i < xs.length) :
    IntAt sg A k (sa + sl.length + 8 * (i : Nat)) xs[i] := by
  have hlen : ∀ ys : List Int, (ys.flatMap (intBytes sg)).length = 8 * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; rw [intBytes_length]; omega
  have hs : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have h1 := hlen (xs.take i)
  have h2 := hlen (xs.drop (i + 1))
  rw [List.length_take, Nat.min_eq_left (by omega)] at h1
  rw [List.length_drop] at h2
  have h3 : (intBytes sg xs[i]).length = 8 := intBytes_length _ _
  refine ⟨sa, als, kd, sl ++ (xs.take i).flatMap (intBytes sg), (xs.drop (i + 1)).flatMap (intBytes sg) ++ sr, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h]
    congr 3
    conv => lhs; rw [hs]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · rw [List.length_append, h1]; omega
  · have e : (sl ++ (xs.take i).flatMap (intBytes sg)).length + (intBytes sg xs[i]).length + ((xs.drop (i + 1)).flatMap (intBytes sg) ++ sr).length
        = sl.length + 8 * xs.length + sr.length := by
      rw [List.length_append, List.length_append, h1, h2, h3]; omega
    obtain ⟨p, q, r⟩ := hax
    exact ⟨p, q, by omega⟩
  · rw [List.length_append, h1]; omega

/-- The pointer to an element is a valid `&T`. -/
theorem IntAt.typed {sg : Signedness} {A : List Allocation} {k : Nat} {a x : Int} (h : IntAt sg A k a x) : ∃ v, TypedAt A (sharedRefTy 8 8) v (ptrBytes k a) := by
  obtain ⟨sa, als, kd, dl, dr, ⟨h1, h2, h3⟩, rfl⟩ := h
  exact ⟨_, TypedAt.ref h1 (sz := 8) (al := 8) (intBytes_length sg x) (by omega) (by omega) h2 h3 _⟩

/-- The index of the greatest of `g 0`, …, `g j`, the last one if there are several: what `max` returns. -/
def maxIdx (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | j + 1 => if g (j + 1) < g (maxIdx g j) then maxIdx g j else j + 1

theorem maxIdx_le (g : Nat → Int) : ∀ j, maxIdx g j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by have := maxIdx_le g j; simp only [maxIdx]; split <;> omega

theorem le_maxIdx (g : Nat → Int) : ∀ j i, i ≤ j → g i ≤ g (maxIdx g j)
  | 0, i, h => by obtain rfl : i = 0 := by omega
                  exact Int.le_refl _
  | j + 1, i, h => by
    simp only [maxIdx]
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · have := le_maxIdx g j i (by omega)
      split <;> omega
    · obtain rfl : i = j + 1 := by omega
      split <;> omega

/-- The index of the least of `g 0`, …, `g j`, the first one if there are several: what `min` returns. -/
def minIdx (g : Nat → Int) : Nat → Nat
  | 0 => 0
  | j + 1 => if g (minIdx g j) ≤ g (j + 1) then minIdx g j else j + 1

theorem minIdx_le (g : Nat → Int) : ∀ j, minIdx g j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by have := minIdx_le g j; simp only [minIdx]; split <;> omega

theorem minIdx_ge (g : Nat → Int) : ∀ j i, i ≤ j → g (minIdx g j) ≤ g i
  | 0, i, h => by obtain rfl : i = 0 := by omega
                  exact Int.le_refl _
  | j + 1, i, h => by
    simp only [minIdx]
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · have := minIdx_ge g j i (by omega)
      split <;> omega
    · obtain rfl : i = j + 1 := by omega
      split <;> omega

/-- The row of calls of `max`’s closure on the elements behind the first. -/
theorem maxRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (sg : Signedness) (ns : MaxByCall.Names) (hb : MaxByCall.Body prog ns 8 sg) (hp : MaxByCall.Ptrs fp ns) (pre : List Allocation) (ks : Nat) (a : Int) (n : Nat) (g : Nat → Int)
    (hg : ∀ i, i ≤ n → IntIn sg (g i)) (hs : SliceRef 8 8 pre n (some (ks, a + 8))) (hE : ∀ i, i ≤ n → IntAt sg pre ks (a + 8 * (i : Nat)) (g i)) :
    ∀ (j i : Nat), i + j = n →
      FoldRow o prog gp fp vp (fun A => SliceRef 8 8 A n (some (ks, a + 8))) ns.cmp___closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩
        (fun i => ptrBytes ks (a + 8 + (8 : Nat) * (i : Nat))) (ptrBytes ks (a + 8 * (maxIdx g n : Nat))) [] pre j i (ptrBytes ks (a + 8 * (maxIdx g i : Nat))) [] pre
  | 0, i, h => by
    obtain rfl : i = n := by omega
    exact ⟨rfl, rfl, rfl⟩
  | j + 1, i, h => by
    have hc := maxIdx_le g i
    have hn : a + 8 + (8 : Nat) * (i : Nat) = a + 8 * ((i + 1 : Nat) : Int) := by omega
    have hr : ptrBytes ks (a + 8 * (maxIdx g (i + 1) : Nat)) = if g (i + 1) < g (maxIdx g i) then ptrBytes ks (a + 8 * (maxIdx g i : Nat)) else ptrBytes ks (a + 8 * ((i + 1 : Nat) : Int)) := by
      simp only [maxIdx]; split <;> rfl
    have h1 := hE (maxIdx g i) (by omega)
    have h2 := hE (i + 1) (by omega)
    refine ⟨hs, ?_, ptrBytes ks (a + 8 * (maxIdx g (i + 1) : Nat)), [], pre, ?_, (hE _ (Nat.le_trans (maxIdx_le g (i + 1)) (by omega))).typed, rfl, maxRow o prog gp fp vp sg ns hb hp pre ks a n g hg hs hE j (i + 1) (by omega)⟩
    · beta_reduce; rw [hn]; exact h2.typed
    · rw [hr]
      simp only [hn]
      obtain ⟨a1, b1, kd1, dl1, dr1, he1, hq1⟩ := h1
      obtain ⟨a2, b2, kd2, dl2, dr2, he2, hq2⟩ := h2
      rw [hq1, hq2]
      exact maxCall o prog gp fp vp sg ns hb hp pre _ _ (hg _ (by omega)) (hg _ (by omega)) ks ks a1 a2 b1 b2 kd1 kd2 dl1 dr1 dl2 dr2 he1 he2

/-- The row of calls of `min`’s closure on the elements behind the first. -/
theorem minRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (sg : Signedness) (ns : MinByCall.Names) (hb : MinByCall.Body prog ns 8 sg) (hp : MinByCall.Ptrs fp ns) (pre : List Allocation) (ks : Nat) (a : Int) (n : Nat) (g : Nat → Int)
    (hg : ∀ i, i ≤ n → IntIn sg (g i)) (hs : SliceRef 8 8 pre n (some (ks, a + 8))) (hE : ∀ i, i ≤ n → IntAt sg pre ks (a + 8 * (i : Nat)) (g i)) :
    ∀ (j i : Nat), i + j = n →
      FoldRow o prog gp fp vp (fun A => SliceRef 8 8 A n (some (ks, a + 8))) ns.cmp___closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩
        (fun i => ptrBytes ks (a + 8 + (8 : Nat) * (i : Nat))) (ptrBytes ks (a + 8 * (minIdx g n : Nat))) [] pre j i (ptrBytes ks (a + 8 * (minIdx g i : Nat))) [] pre
  | 0, i, h => by
    obtain rfl : i = n := by omega
    exact ⟨rfl, rfl, rfl⟩
  | j + 1, i, h => by
    have hc := minIdx_le g i
    have hn : a + 8 + (8 : Nat) * (i : Nat) = a + 8 * ((i + 1 : Nat) : Int) := by omega
    have hr : ptrBytes ks (a + 8 * (minIdx g (i + 1) : Nat)) = if g (minIdx g i) ≤ g (i + 1) then ptrBytes ks (a + 8 * (minIdx g i : Nat)) else ptrBytes ks (a + 8 * ((i + 1 : Nat) : Int)) := by
      simp only [minIdx]; split <;> rfl
    have h1 := hE (minIdx g i) (by omega)
    have h2 := hE (i + 1) (by omega)
    refine ⟨hs, ?_, ptrBytes ks (a + 8 * (minIdx g (i + 1) : Nat)), [], pre, ?_, (hE _ (Nat.le_trans (minIdx_le g (i + 1)) (by omega))).typed, rfl, minRow o prog gp fp vp sg ns hb hp pre ks a n g hg hs hE j (i + 1) (by omega)⟩
    · beta_reduce; rw [hn]; exact h2.typed
    · rw [hr]
      simp only [hn]
      obtain ⟨a1, b1, kd1, dl1, dr1, he1, hq1⟩ := h1
      obtain ⟨a2, b2, kd2, dl2, dr2, he2, hq2⟩ := h2
      rw [hq1, hq2]
      exact minCall o prog gp fp vp sg ns hb hp pre _ _ (hg _ (by omega)) (hg _ (by omega)) ks ks a1 a2 b1 b2 kd1 kd2 dl1 dr1 dl2 dr2 he1 he2

end MiniRust.Library
