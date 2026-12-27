import MiniRustEntry.Values.Owned
import MiniRustTools.Calls.Heap
import MiniRustTools.Calls.KillAll

/-!
# Owned heap values between calls

A function that owns heap values (boxes, vectors, trees of them) hands some of them to a call and gets others back. What each
call and the function itself do to the heap is said once, on the whole memory, so that the proof of the function does not
name single allocations:

* `Left c p X M`: a call took the heap allocations `c` of the memory `X` and left the new or old ones `p`, in the memory `M`.
* `Holds X es S`: the values `es` (a layout predicate and the bytes of each) own the allocations `S` of `X`, no two the same one.
* `Own c pre X es`: the function that took the allocations `c` of its caller's memory `pre` owns, in its present memory `X`,
  exactly the values `es`: every live heap allocation it took or made is one of theirs. `Own.call`: after a call that took the
  first of them. `Own.exit`: at the return.
* `SameHeap X Y`: between two calls only stack allocations change.
* `Remains c n X M`: what of a memory `X` is still there after a call, segment by segment: the literal stack allocations (`Remains.cons`)
  and the caller's memory and earlier calls' allocations but for `c` (`Remains.app`).
-/

namespace MiniRust
open MiniRust.Entry (RepV LocalV GoodV)

/-- A call took the heap allocations `c` of `X` and left `p`. -/
structure Left (c p : List Nat) (X M : List Allocation) : Prop where
  len : X.length ≤ M.length
  keep : ∀ i, i < X.length → i ∉ c → M[i]? = X[i]?
  live : ∀ i a, M[i]? = some a → (i ∈ c ∨ X.length ≤ i) → a.live = true → i ∈ p
  nodup : p.Nodup
  src : ∀ i ∈ p, i ∈ c ∨ X.length ≤ i
  lt : ∀ i ∈ p, i < M.length
  heap : ∀ i ∈ c, ∀ a, M[i]? = some a → a.kind = .Heap
  heap' : ∀ i ∈ p, ∀ a, M[i]? = some a → a.kind = .Heap

/-- Between two calls: the heap allocations are the same, the stack allocations may differ. -/
def SameHeap (X Y : List Allocation) : Prop :=
  X.length ≤ Y.length ∧ ∀ (i : Nat) (a : Allocation), a.kind = .Heap → (X[i]? = some a ↔ Y[i]? = some a)

theorem SameHeap.refl (X : List Allocation) : SameHeap X X := ⟨Nat.le_refl _, fun _ _ _ => Iff.rfl⟩
theorem SameHeap.trans {X Y Z : List Allocation} (h : SameHeap X Y) (h' : SameHeap Y Z) : SameHeap X Z :=
  ⟨Nat.le_trans h.1 h'.1, fun i a ha => (h.2 i a ha).trans (h'.2 i a ha)⟩

theorem SameHeap.app {A X Y : List Allocation} (h : SameHeap X Y) : SameHeap (A ++ X) (A ++ Y) := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, fun i a ha => ?_⟩
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    exact h.2 _ a ha

theorem SameHeap.cons {x y : Allocation} {X Y : List Allocation} (hx : x.kind = .Stack) (hy : y.kind = .Stack) (h : SameHeap X Y) :
    SameHeap (x :: X) (y :: Y) := by
  refine ⟨by simpa using h.1, fun i a ha => ?_⟩
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq]; constructor <;> (rintro rfl; simp_all)
  | succ i => simpa using h.2 i a ha

/-- New stack allocations at the end. -/
theorem SameHeap.nil_cons {y : Allocation} {Y : List Allocation} (hy : y.kind = .Stack) (h : SameHeap [] Y) : SameHeap [] (y :: Y) := by
  refine ⟨by simp, fun i a ha => ?_⟩
  cases i with
  | zero => simp only [List.getElem?_nil, reduceCtorEq, List.getElem?_cons_zero, Option.some.injEq, false_iff]; rintro rfl; simp_all
  | succ i => simpa using h.2 i a ha

theorem SameHeap.nil_app {J Y : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) (h : SameHeap [] Y) : SameHeap [] (J ++ Y) := by
  induction J with
  | nil => exact h
  | cons x J ih => exact .nil_cons (hJ x (by simp)).2 (ih fun a ha => hJ a (by simp [ha]))

/-- The caller's return place is written. -/
theorem SameHeap.set {X : List Allocation} {r : Nat} {x y : Allocation} (hr : X[r]? = some x) (hx : x.kind = .Stack) (hy : y.kind = .Stack) :
    SameHeap X (X.set r y) := by
  refine ⟨by simp, fun i a ha => ?_⟩
  by_cases h : r = i
  · subst h
    rw [hr, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hr).1]
    constructor <;> (rintro ⟨⟩; simp_all)
  · rw [List.getElem?_set_ne h]

/-- The values `es`, each with its bytes, own the allocations `S` of `X`. -/
def Holds (X : List Allocation) : List (RepV × Bytes) → List Nat → Prop
  | [], S => S = []
  | e :: es, S => ∃ i j, S = i ++ j ∧ GoodV e.1 ∧ e.1 X i e.2 ∧ Holds X es j

theorem Holds.append {X : List Allocation} : ∀ {es fs : List (RepV × Bytes)} {S : List Nat},
    Holds X (es ++ fs) S ↔ ∃ i j, S = i ++ j ∧ Holds X es i ∧ Holds X fs j
  | [], fs, S => by
    constructor
    · exact fun h => ⟨[], S, rfl, rfl, h⟩
    · rintro ⟨i, j, rfl, rfl, h⟩; exact h
  | e :: es, fs, S => by
    simp only [List.cons_append, Holds]
    constructor
    · rintro ⟨i, j, rfl, h1, h2, h3⟩
      obtain ⟨i', j', rfl, h4, h5⟩ := Holds.append.mp h3
      exact ⟨i ++ i', j', by simp, ⟨i, i', rfl, h1, h2, h4⟩, h5⟩
    · rintro ⟨_, j, rfl, ⟨i, i', rfl, h1, h2, h4⟩, h5⟩
      exact ⟨i, i' ++ j, by simp, h1, h2, Holds.append.mpr ⟨i', j, rfl, h4, h5⟩⟩

theorem Holds.frame {X Y : List Allocation} : ∀ {es : List (RepV × Bytes)} {S : List Nat}, (∀ i ∈ S, Y[i]? = X[i]?) → Holds X es S → Holds Y es S
  | [], _, _, h => h
  | e :: es, _, hf, ⟨i, j, hS, h1, h2, h3⟩ => by
    subst hS
    exact ⟨i, j, rfl, h1, h1.local_ _ _ _ _ (fun k hk => hf k (by simp [hk])) h2, Holds.frame (fun k hk => hf k (by simp [hk])) h3⟩

/-- Every allocation of the values is there. -/
theorem Holds.lt {X : List Allocation} : ∀ {es : List (RepV × Bytes)} {S : List Nat}, Holds X es S → ∀ i ∈ S, i < X.length
  | [], _, h, i, hi => by rw [show _ = [] from h] at hi; simp at hi
  | e :: es, _, ⟨i, j, hS, h1, h2, h3⟩, k, hk => by
    subst hS
    rcases List.mem_append.mp hk with hk | hk
    · exact h1.bound _ _ _ h2 k hk
    · exact h3.lt k hk

/-- The function took the allocations `c` of `pre`, owns the values `es` in `X`, and nothing else on the heap that it took or made is live. -/
structure OwnS (c : List Nat) (pre X : List Allocation) (es : List (RepV × Bytes)) (S : List Nat) : Prop where
  len : pre.length ≤ X.length
  clt : ∀ i ∈ c, i < pre.length
  keep : ∀ i, i < pre.length → i ∉ c → X[i]? = pre[i]?
  live : ∀ i a, X[i]? = some a → (i ∈ c ∨ pre.length ≤ i) → a.kind = .Heap → a.live = true → i ∈ S
  nodup : S.Nodup
  src : ∀ i ∈ S, i ∈ c ∨ pre.length ≤ i
  heap : ∀ i ∈ c, ∀ a, X[i]? = some a → a.kind = .Heap
  heapS : ∀ i ∈ S, ∀ a, X[i]? = some a → a.kind = .Heap
  holds : Holds X es S

def Own (c : List Nat) (pre X : List Allocation) (es : List (RepV × Bytes)) : Prop := ∃ S, OwnS c pre X es S

/-- What a function leaves: `Left` for the allocations of the values `es`. -/
def LeftOwn (c : List Nat) (X M : List Allocation) (es : List (RepV × Bytes)) : Prop := ∃ p, Left c p X M ∧ Holds M es p

/-- At the function's start. -/
theorem Own.start {c : List Nat} {pre : List Allocation} {es : List (RepV × Bytes)} (hc : c.Nodup) (h : Holds pre es c)
    (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) : Own c pre pre es :=
  ⟨c, Nat.le_refl _, h.lt, fun _ _ _ => rfl, fun i a ha hi _ _ => hi.elim id fun h => by rw [List.getElem?_eq_none h] at ha; exact (nomatch ha),
    hc, fun _ h => .inl h, hh, hh, h⟩

/-- Another order of the values, or one of them taken apart. -/
theorem Own.of_holds {c : List Nat} {pre X : List Allocation} {es fs : List (RepV × Bytes)} (h : Own c pre X es)
    (hf : ∀ S, Holds X es S → ∃ S', S'.Perm S ∧ Holds X fs S') : Own c pre X fs := by
  obtain ⟨S, h⟩ := h
  obtain ⟨S', hp, h'⟩ := hf S h.holds
  exact ⟨S', h.len, h.clt, h.keep, fun i a h1 h2 h3 h4 => hp.mem_iff.mpr (h.live i a h1 h2 h3 h4), hp.nodup_iff.mpr h.nodup,
    fun i hi => h.src i (hp.mem_iff.mp hi), h.heap, fun i hi => h.heapS i (hp.mem_iff.mp hi), h'⟩

/-- The value `e` first. -/
theorem Own.front {c : List Nat} {pre X : List Allocation} {e : RepV × Bytes} {es fs : List (RepV × Bytes)} (h : Own c pre X (es ++ e :: fs)) :
    Own c pre X (e :: (es ++ fs)) :=
  h.of_holds fun S h => by
    obtain ⟨i, _, rfl, h1, k, j, rfl, g1, g2, g3⟩ := Holds.append.mp h
    refine ⟨k ++ (i ++ j), ?_, k, _, rfl, g1, g2, Holds.append.mpr ⟨i, j, rfl, h1, g3⟩⟩
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right j

/-- Only stack allocations of the function itself changed. -/
theorem Own.step {c : List Nat} {pre X Y : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es)
    (hk : ∀ i, i < pre.length → Y[i]? = X[i]?) (hs : SameHeap X Y) : Own c pre Y es := by
  obtain ⟨S, h⟩ := h
  have hx : ∀ i ∈ S, ∃ a, X[i]? = some a ∧ a.kind = .Heap := fun i hi =>
    ⟨_, List.getElem?_eq_getElem (h.holds.lt i hi), h.heapS i hi _ (List.getElem?_eq_getElem (h.holds.lt i hi))⟩
  have hS : ∀ i ∈ S, Y[i]? = X[i]? := fun i hi => by
    obtain ⟨a, h1, h2⟩ := hx i hi
    rw [h1]; exact (hs.2 i a h2).mp h1
  refine ⟨S, Nat.le_trans h.len hs.1, h.clt, fun i hi hc => (hk i hi).trans (h.keep i hi hc),
    fun i a h1 h2 h3 h4 => h.live i a ((hs.2 i a h3).mpr h1) h2 h3 h4, h.nodup, h.src,
    fun i hi a ha => h.heap i hi a (hk i (h.clt i hi) ▸ ha),
    fun i hi a ha => h.heapS i hi a (hS i hi ▸ ha), h.holds.frame hS⟩

/-- **After a call** that took the first values `es` and left `gs`; `Y`: the memory at the call, but for its return place. -/
theorem Own.call {c : List Nat} {pre X : List Allocation} {es fs : List (RepV × Bytes)} (h : Own c pre X (es ++ fs)) :
    ∃ c', Holds X es c' ∧ c'.Nodup ∧ (∀ i ∈ c', ∀ a, X[i]? = some a → a.kind = .Heap) ∧
      ∀ Y M gs, (∀ i, i < pre.length → Y[i]? = X[i]?) → SameHeap X Y → LeftOwn c' Y M gs → Own c pre M (gs ++ fs) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨c', d, rfl, h1, h2⟩ := Holds.append.mp h.holds
  have hN := List.nodup_append.mp h.nodup
  refine ⟨c', h1, hN.1, fun i hi => h.heapS i (by simp [hi]), fun Y M gs hk hs ⟨p, hL, hp⟩ => ?_⟩
  obtain ⟨S', h'⟩ := Own.step ⟨_, h⟩ hk hs
  have hY : ∀ i ∈ c' ++ d, Y[i]? = X[i]? := fun i hi => by
    have hl := h.holds.lt i hi
    have h3 := List.getElem?_eq_getElem hl
    rw [h3]; exact (hs.2 i _ (h.heapS i hi _ h3)).mp h3
  have hdY : ∀ i ∈ d, i < Y.length ∧ i ∉ c' := fun i hi =>
    ⟨Nat.lt_of_lt_of_le (h.holds.lt i (by simp [hi])) hs.1, fun hc => hN.2.2 _ hc _ hi rfl⟩
  have hdM : ∀ i ∈ d, M[i]? = X[i]? := fun i hi => by
    rw [hL.keep i (hdY i hi).1 (hdY i hi).2, hY i (by simp [hi])]
  have hcc : ∀ i, i < pre.length → i ∉ c → i ∉ c' := fun i hi hc hc' => (h.src i (by simp [hc'])).elim hc (by omega)
  have hpY : pre.length ≤ Y.length := Nat.le_trans h.len hs.1
  refine ⟨p ++ d, Nat.le_trans hpY hL.len, h.clt, fun i hi hc => ?_, fun i a h1 h2 h3 h4 => ?_, ?_, fun i hi => ?_, fun i hi a ha => ?_, fun i hi a ha => ?_, ?_⟩
  · rw [hL.keep i (by omega) (hcc i hi hc), hk i hi, h.keep i hi hc]
  · by_cases hc' : i ∈ c' ∨ Y.length ≤ i
    · exact List.mem_append_left _ (hL.live i a h1 hc' h4)
    · simp only [not_or, Nat.not_le] at hc'
      rw [hL.keep i hc'.2 hc'.1] at h1
      have := h.live i a ((hs.2 i a h3).mpr h1) h2 h3 h4
      simp only [List.mem_append, hc'.1, false_or] at this
      exact List.mem_append_right _ this
  · refine List.nodup_append.mpr ⟨hL.nodup, hN.2.1, fun a ha b hb hab => ?_⟩
    subst hab
    rcases hL.src a ha with h5 | h5
    · exact (hdY a hb).2 h5
    · have := (hdY a hb).1; omega
  · rcases List.mem_append.mp hi with hi | hi
    · rcases hL.src i hi with h5 | h5
      · exact h.src i (by simp [h5])
      · exact .inr (by omega)
    · exact h.src i (by simp [hi])
  · by_cases hc' : i ∈ c'
    · exact hL.heap i hc' a ha
    · have hl := h.clt i hi
      rw [hL.keep i (by omega) hc', hk i hl] at ha
      exact h.heap i hi a ha
  · rcases List.mem_append.mp hi with hi | hi
    · exact hL.heap' i hi a ha
    · exact h.heapS i (by simp [hi]) a (hdM i hi ▸ ha)
  · exact Holds.append.mpr ⟨p, d, rfl, hp, h2.frame hdM⟩

/-- **The return**: the function's stack allocations are dead. `pre'`: the caller's memory with the return place written. -/
theorem Own.exit {c : List Nat} {pre' X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre' X es)
    (hd : ∀ i a, pre'.length ≤ i → X[i]? = some a → a.kind ≠ .Heap → a.live = false) : LeftOwn c pre' X es := by
  obtain ⟨S, h⟩ := h
  refine ⟨S, ⟨h.len, h.keep, fun i a h1 h2 h3 => ?_, h.nodup, h.src, h.holds.lt, h.heap, h.heapS⟩, h.holds⟩
  by_cases hk : a.kind = .Heap
  · exact h.live i a h1 h2 hk h3
  · rcases h2 with h2 | h2
    · exact absurd (h.heap i h2 a h1) hk
    · rw [hd i a h2 h1 hk] at h3; cases h3

/-! ### What the library's calls leave -/

/-- A call that leaves the heap as it was. -/
theorem LeftOwn.dead {X J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : LeftOwn [] X (X ++ J) [] :=
  ⟨[], ⟨by simp, fun i hi _ => List.getElem?_append_left hi, fun i a h1 h2 h3 => by
      rcases h2 with h2 | h2
      · cases h2
      · rw [List.getElem?_append_right h2] at h1
        rw [(hJ a (List.mem_of_getElem? h1)).1] at h3; exact (nomatch h3),
    .nil, by simp, by simp, by simp, by simp⟩, rfl⟩

/-- A call that made the heap allocation `k`, which a value `e` owns. -/
theorem LeftOwn.one {X J : List Allocation} {k : Nat} {e : RepV × Bytes} (hJ : CallJunk X.length [k] J) (hk : X.length ≤ k) (hg : GoodV e.1)
    (h : e.1 (X ++ J) [k] e.2) (hh : ∀ a, (X ++ J)[k]? = some a → a.kind = .Heap) : LeftOwn [] X (X ++ J) [e] :=
  ⟨[k], ⟨by simp, fun i hi _ => List.getElem?_append_left hi, fun i a h1 h2 h3 => by
      rcases h2 with h2 | h2
      · cases h2
      · rw [List.getElem?_append_right h2] at h1
        rcases hJ _ a h1 with h4 | h4
        · rw [h4.1] at h3; cases h3
        · simpa [Nat.add_sub_cancel' h2] using h4.2,
    by simp, by simpa using hk, by simpa using hg.bound _ _ _ h, by simp, by simpa using hh⟩, [k], [], rfl, hg, h, rfl⟩

/-- A call that frees the allocations `c`. -/
theorem LeftOwn.kill {X Y J : List Allocation} {c : List Nat} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) (hl : Y.length = X.length)
    (hk : ∀ i, i ∉ c → Y[i]? = X[i]?) (hd : ∀ i ∈ c, ∀ a, Y[i]? = some a → a.live = false ∧ a.kind = .Heap) (hc : ∀ i ∈ c, i < X.length) :
    LeftOwn c X (Y ++ J) [] :=
  ⟨[], ⟨by simp [hl], fun i hi h => by rw [List.getElem?_append_left (by omega), hk i h], fun i a h1 h2 h3 => by
      by_cases hi : i < Y.length
      · rw [List.getElem?_append_left hi] at h1
        rcases h2 with h2 | h2
        · rw [(hd i h2 a h1).1] at h3; cases h3
        · omega
      · rw [List.getElem?_append_right (by omega)] at h1
        rw [(hJ a (List.mem_of_getElem? h1)).1] at h3; exact (nomatch h3),
    .nil, by simp, by simp, fun i hi a ha => by
      rw [List.getElem?_append_left (by have := hc i hi; omega)] at ha
      exact (hd i hi a ha).2, by simp⟩, rfl⟩

/-! ### The memory after a call, segment by segment -/

/-- The segment `X`, whose first allocation is number `n`, after a call that took `c`. -/
def Remains (c : List Nat) (n : Nat) (X M : List Allocation) : Prop :=
  M.length = X.length ∧ (∀ i, i < X.length → n + i ∉ c → M[i]? = X[i]?) ∧
    ∀ i, n + i ∈ c → (∀ a, X[i]? = some a → a.kind = .Heap) ∧ ∀ a, M[i]? = some a → a.kind = .Heap

/-- No stack allocation is live. -/
def NoStack (J : List Allocation) : Prop := ∀ a ∈ J, a.kind ≠ .Heap → a.live = false

theorem Left.seg {c p : List Nat} {X M : List Allocation} (h : Left c p X M) (hc : ∀ i ∈ c, ∀ a, X[i]? = some a → a.kind = .Heap) (hl : ∀ i ∈ c, i < X.length) :
    ∃ X' J, M = X' ++ J ∧ Remains c 0 X X' ∧ NoStack J := by
  have h0 := h.len
  refine ⟨M.take X.length, M.drop X.length, (List.take_append_drop _ _).symm, ⟨by simp; omega, fun i hi hn => ?_, fun i hi => ?_⟩, fun a ha hk => ?_⟩
  · rw [List.getElem?_take_of_lt hi]; exact h.keep i hi (by simpa using hn)
  · rw [Nat.zero_add] at hi
    refine ⟨hc i hi, fun a ha => ?_⟩
    rw [List.getElem?_take_of_lt (hl i hi)] at ha
    exact h.heap i hi a ha
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_drop] at hi
    by_cases hv : a.live = true
    · exact absurd (h.heap' _ (h.live _ a hi (.inr (by omega)) hv) a hi) hk
    · simpa using hv

theorem Remains.cons {c : List Nat} {n : Nat} {x : Allocation} {X M : List Allocation} (h : Remains c n (x :: X) M) (hx : x.kind = .Stack) :
    ∃ M', M = x :: M' ∧ Remains c (n + 1) X M' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases M with
  | nil => simp at h1
  | cons y M' =>
    have h0 : n + 0 ∉ c := fun hc => by
      have := (h3 0 hc).1 x rfl
      rw [hx] at this; cases this
    have e : y = x := by simpa using h2 0 (by simp) h0
    subst e
    refine ⟨M', rfl, by simpa using h1, fun i hi hn => ?_, fun i hi => ?_⟩
    · have := h2 (i + 1) (by simpa using hi) (by rwa [show n + (i + 1) = n + 1 + i by omega])
      simpa using this
    · have := h3 (i + 1) (by rwa [show n + (i + 1) = n + 1 + i by omega])
      simpa using this

theorem Remains.app {c : List Nat} {n : Nat} {A X M : List Allocation} (h : Remains c n (A ++ X) M) :
    ∃ A' M', M = A' ++ M' ∧ Remains c n A A' ∧ Remains c (n + A.length) X M' := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.length_append] at h1
  refine ⟨M.take A.length, M.drop A.length, (List.take_append_drop _ _).symm, ⟨by simp; omega, fun i hi hn => ?_, fun i hi => ?_⟩, by simp; omega, fun i hi hn => ?_, fun i hi => ?_⟩
  · rw [List.getElem?_take_of_lt hi, h2 i (by simp; omega) hn, List.getElem?_append_left hi]
  · obtain ⟨h4, h5⟩ := h3 i hi
    refine ⟨fun a ha => h4 a ?_, fun a ha => ?_⟩
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha
    · have hl := (List.getElem?_eq_some_iff.mp ha).1
      rw [List.getElem?_take_of_lt (by simp at hl; omega)] at ha
      exact h5 a ha
  · rw [List.getElem?_drop, h2 (A.length + i) (by simp; omega) (by rwa [← Nat.add_assoc]), List.getElem?_append_right (by omega)]
    congr 1; omega
  · obtain ⟨h4, h5⟩ := h3 (A.length + i) (by rwa [← Nat.add_assoc])
    refine ⟨fun a ha => h4 a ?_, fun a ha => h5 a ?_⟩
    · rw [List.getElem?_append_right (by omega), ← ha]; congr 1; omega
    · rwa [List.getElem?_drop] at ha

theorem Remains.nil {c : List Nat} {n : Nat} {M : List Allocation} (h : Remains c n [] M) : M = [] := List.eq_nil_of_length_eq_zero h.1

/-- An earlier call's allocations. -/
theorem Remains.noStack {c : List Nat} {n : Nat} {X M : List Allocation} (h : Remains c n X M) (hX : NoStack X) : NoStack M := by
  intro a ha hk
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  have hl := (List.getElem?_eq_some_iff.mp hi).1
  by_cases hc : n + i ∈ c
  · exact absurd ((h.2.2 i hc).2 a hi) hk
  · rw [h.2.1 i (h.1 ▸ hl) hc] at hi
    exact hX a (List.mem_of_getElem? hi) hk

theorem NoStack.of_dead {J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : NoStack J := fun a ha _ => (hJ a ha).1
theorem NoStack.of_junk {n : Nat} {ids : List Nat} {J : List Allocation} (h : CallJunk n ids J) : NoStack J := fun a ha hk => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  rcases h i a hi with h | h
  · exact h.1
  · exact absurd h.1 hk
theorem NoStack.nil : NoStack [] := by simp [NoStack]
theorem NoStack.cons {x : Allocation} {J : List Allocation} (hx : x.live = false) (h : NoStack J) : NoStack (x :: J) := by
  intro a ha hk
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  · exact h a ha hk
theorem NoStack.app {I J : List Allocation} (hI : NoStack I) (hJ : NoStack J) : NoStack (I ++ J) := fun a ha hk =>
  (List.mem_append.mp ha).elim (fun h => hI a h hk) fun h => hJ a h hk

/-- The return, the caller's part of the memory first. -/
theorem Own.exit' {c : List Nat} {pre' A J : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre' (A ++ J) es) (hl : A.length = pre'.length)
    (hJ : NoStack J) : LeftOwn c pre' (A ++ J) es :=
  h.exit fun i a hi ha hk => by
    rw [List.getElem?_append_right (by omega)] at ha
    exact hJ a (List.mem_of_getElem? ha) hk

/-! ### The exit of a call that takes owned values -/

/-- **The machine after a callee that took the heap allocations `c` of its caller's memory `pre`** and returned `bs`: what is left live of them and
of its own ones belongs to the values `es`, `post bs es`. -/
def CallExitO (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (c : List Nat) (pre : List Allocation) (r : Nat) (raddr : Int)
    (post : Bytes → List (RepV × Bytes) → Prop) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (bs : Bytes) (es : List (RepV × Bytes)) (M : List Allocation) (acc : List Access) (ch : Nat),
    post bs es ∧ LeftOwn c (pre.set r ⟨bs.toArray, raddr, 8, .Stack, true, ()⟩) M es ∧
    m = soloMachine prog gp fp vp M acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout ch

/-- `LeftOwn` of a function that killed `ca`, kept `cb`, and made the allocations `ks`. -/
theorem LeftOwn.of_app {pre J : List Allocation} {r : Nat} {x y : Allocation} {ca cb ks p : List Nat} {es : List (RepV × Bytes)}
    (hr : pre[r]? = some x) (hx : x.kind = .Stack) (hc : (ca ++ cb).Nodup) (hh : ∀ i ∈ ca ++ cb, ∃ a, pre[i]? = some a ∧ a.kind = .Heap)
    (hJ : CallJunk pre.length ks J) (hks : ks.Nodup) (hkl : ∀ k ∈ ks, pre.length ≤ k ∧ k < pre.length + J.length)
    (hkh : ∀ k ∈ ks, ∀ a, J[k - pre.length]? = some a → a.kind = .Heap) (hp : p.Perm (ks ++ cb))
    (hes : Holds ((killAll pre ca).set r y ++ J) es p) : LeftOwn (ca ++ cb) (pre.set r y) ((killAll pre ca).set r y ++ J) es := by
  have hL : ((killAll pre ca).set r y).length = pre.length := by simp
  have hrc : ∀ i ∈ ca ++ cb, r ≠ i := by
    rintro i hi rfl
    obtain ⟨a, h1, h2⟩ := hh r hi
    rw [hr] at h1; cases h1; rw [hx] at h2; cases h2
  have hlt : ∀ i ∈ ca ++ cb, i < pre.length := fun i hi => by
    obtain ⟨a, h1, -⟩ := hh i hi; exact (List.getElem?_eq_some_iff.mp h1).1
  have hK : ∀ i ∈ ca ++ cb, ((killAll pre ca).set r y ++ J)[i]? = (killAll pre ca)[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [hL]; exact hlt i hi), List.getElem?_set_ne (hrc i hi)]
  have hKh : ∀ i ∈ ca ++ cb, ∀ a, (killAll pre ca)[i]? = some a → a.kind = .Heap ∧ (i ∈ ca → a.live = false) := fun i hi a ha => by
    obtain ⟨a', h1, h2⟩ := hh i hi
    rw [killAll_getElem?, h1] at ha
    by_cases hm : i ∈ ca
    · simp only [hm, ite_true, Option.map_some, Option.some.injEq] at ha; subst ha; exact ⟨h2, fun _ => rfl⟩
    · simp only [hm, ite_false, Option.map_some, Option.some.injEq] at ha; subst ha; exact ⟨h2, fun h => absurd h hm⟩
  have hN := List.nodup_append.mp hc
  refine ⟨p, ⟨by simp, fun i hi hn => ?_, fun i a h1 h2 h3 => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi a ha => ?_, fun i hi a ha => ?_⟩, hes⟩
  · rw [List.length_set] at hi
    rw [List.getElem?_append_left (by rw [hL]; exact hi)]
    by_cases h : r = i
    · subst h; rw [List.getElem?_set_self (by simpa using hi), List.getElem?_set_self hi]
    · rw [List.getElem?_set_ne h, List.getElem?_set_ne h, killAll_getElem?_of_not_mem (fun hm => hn (List.mem_append_left _ hm))]
  · refine hp.mem_iff.mpr (List.mem_append.mpr ?_)
    by_cases hi : i ∈ ca ++ cb
    · rw [hK i hi] at h1
      rcases List.mem_append.mp hi with h4 | h4
      · rw [(hKh i hi a h1).2 h4] at h3; cases h3
      · exact .inr h4
    · have h2 : pre.length ≤ i := by simpa using h2.resolve_left hi
      rw [List.getElem?_append_right (by rw [hL]; exact h2), hL] at h1
      rcases hJ _ a h1 with h4 | h4
      · rw [h4.1] at h3; cases h3
      · exact .inl (by simpa [Nat.add_sub_cancel' h2] using h4.2)
  · refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hks, hN.2.1, ?_⟩)
    rintro a ha b hb rfl
    have := (hkl a ha).1; have := hlt a (List.mem_append_right _ hb); omega
  · rcases List.mem_append.mp (hp.mem_iff.mp hi) with h | h
    · exact .inr (by simpa using (hkl i h).1)
    · exact .inl (List.mem_append_right _ h)
  · rcases List.mem_append.mp (hp.mem_iff.mp hi) with h | h
    · rw [List.length_append, hL]; exact (hkl i h).2
    · rw [List.length_append, hL]; have := hlt i (List.mem_append_right _ h); omega
  · rw [hK i hi] at ha; exact (hKh i hi a ha).1
  · rcases List.mem_append.mp (hp.mem_iff.mp hi) with h | h
    · rw [List.getElem?_append_right (by rw [hL]; exact (hkl i h).1), hL] at ha
      exact hkh i h a ha
    · rw [hK i (List.mem_append_right _ h)] at ha; exact (hKh i (List.mem_append_right _ h) a ha).1

/-- After a call that took nothing: the caller's memory as it was, then what the call left. -/
theorem LeftOwn.fresh {X M : List Allocation} {es : List (RepV × Bytes)} (h : LeftOwn [] X M es) :
    ∃ J, M = X ++ J ∧ NoStack J ∧ LeftOwn [] X (X ++ J) es := by
  obtain ⟨p, hL, hp⟩ := h
  obtain ⟨X', J, rfl, h1, h2⟩ := hL.seg (by simp) (by simp)
  obtain rfl : X' = X := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < X.length
    · exact h1.2.1 i hi (by simp)
    · have := h1.1; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact ⟨J, rfl, h2, p, hL, hp⟩

/-- At the return: the caller's place `r` is written. -/
theorem Own.ret {c : List Nat} {pre X Y : List Allocation} {es : List (RepV × Bytes)} {r : Nat} {x y : Allocation} (h : Own c pre X es)
    (hr : pre[r]? = some x) (hc : r ∉ c) (hk : ∀ i, i < pre.length → i ≠ r → Y[i]? = X[i]?) (hY : Y[r]? = some y)
    (hs : SameHeap X Y) : Own c (pre.set r y) Y es := by
  obtain ⟨S, h⟩ := h
  have hrl := (List.getElem?_eq_some_iff.mp hr).1
  have hS : ∀ i ∈ S, Y[i]? = X[i]? := fun i hi => by
    have h1 := List.getElem?_eq_getElem (h.holds.lt i hi)
    rw [h1]; exact (hs.2 i _ (h.heapS i hi _ h1)).mp h1
  have hC : ∀ i ∈ c, Y[i]? = X[i]? := fun i hi => hk i (h.clt i hi) fun e => hc (e ▸ hi)
  refine ⟨S, by rw [List.length_set]; exact Nat.le_trans h.len hs.1, fun i hi => by rw [List.length_set]; exact h.clt i hi, fun i hi hn => ?_,
    fun i a h1 h2 h3 h4 => h.live i a ((hs.2 i a h3).mpr h1) (by rwa [List.length_set] at h2) h3 h4, h.nodup,
    fun i hi => by rw [List.length_set]; exact h.src i hi, fun i hi a ha => h.heap i hi a (hC i hi ▸ ha),
    fun i hi a ha => h.heapS i hi a (hS i hi ▸ ha), h.holds.frame hS⟩
  rw [List.length_set] at hi
  by_cases he : i = r
  · subst he; rw [hY, List.getElem?_set_self hi]
  · rw [hk i hi he, List.getElem?_set_ne (fun e => he e.symm)]; exact h.keep i hi hn

/-- A function that takes nothing owns nothing at its start. -/
theorem Own.nothing (pre : List Allocation) : Own [] pre pre [] := Own.start .nil rfl (by simp)

/-- A call that takes nothing. -/
theorem Own.more {c : List Nat} {pre X Y M : List Allocation} {es gs : List (RepV × Bytes)} (h : Own c pre X es) (hk : ∀ i, i < pre.length → Y[i]? = X[i]?)
    (hs : SameHeap X Y) (hL : LeftOwn [] Y M gs) : Own c pre M (gs ++ es) := by
  obtain ⟨c', h1, -, -, h2⟩ := Own.call (es := []) (fs := es) h
  obtain rfl : c' = [] := h1
  exact h2 Y M gs hk hs hL

theorem getElem?_set_lt {X : List Allocation} {n r : Nat} (h : n ≤ r) (y : Allocation) : ∀ i, i < n → (X.set r y)[i]? = X[i]? := fun i hi => by
  rw [List.getElem?_set_ne (by omega)]

/-- After a call that took nothing and wrote its result to the local `r`. -/
theorem Own.after {c : List Nat} {pre X M : List Allocation} {es gs : List (RepV × Bytes)} {r : Nat} {x y : Allocation} (h : Own c pre X es) (hr : pre.length ≤ r)
    (hx : X[r]? = some x) (hxk : x.kind = .Stack) (hy : y.kind = .Stack) (hL : LeftOwn [] (X.set r y) M gs) : Own c pre M (gs ++ es) :=
  h.more (getElem?_set_lt hr y) (SameHeap.set hx hxk hy) hL

theorem Holds.good {X : List Allocation} {e : RepV × Bytes} {es : List (RepV × Bytes)} {S : List Nat} (h : Holds X (e :: es) S) : GoodV e.1 := by
  obtain ⟨_, _, -, h, -⟩ := h; exact h

/-- **The drop of the value `e`**: its allocations `c'` die, the rest of the memory stays (`Remains`), the other values are owned as before. -/
theorem Own.dropped {c : List Nat} {pre X : List Allocation} {e : RepV × Bytes} {es : List (RepV × Bytes)} (h : Own c pre X (e :: es)) :
    ∃ c', e.1 X c' e.2 ∧ c'.Nodup ∧ (∀ i ∈ c', ∃ a, X[i]? = some a ∧ a.kind = .Heap) ∧ Remains c' 0 X (killAll X c') ∧
      ∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (killAll X c' ++ J) es := by
  obtain ⟨c', ⟨i, _, rfl, -, h1, rfl⟩, h2, h3, h4⟩ := Own.call (es := [e]) (fs := es) h
  rw [List.append_nil] at h2 h3 h4
  have hg : GoodV e.1 := by obtain ⟨S, hS⟩ := h; exact hS.holds.good
  have hlt : ∀ k ∈ i, k < X.length := hg.bound _ _ _ h1
  have hhp : ∀ k ∈ i, ∃ a, X[k]? = some a ∧ a.kind = .Heap := fun k hk =>
    ⟨_, List.getElem?_eq_getElem (hlt k hk), h3 k hk _ (List.getElem?_eq_getElem (hlt k hk))⟩
  have hd : ∀ k ∈ i, ∀ a, (killAll X i)[k]? = some a → a.live = false ∧ a.kind = .Heap := fun k hk a ha => by
    obtain ⟨a', g1, g2⟩ := hhp k hk
    rw [killAll_getElem?, g1] at ha
    simp only [hk, ite_true, Option.map_some, Option.some.injEq] at ha
    subst ha; exact ⟨rfl, g2⟩
  refine ⟨i, h1, h2, hhp, ⟨length_killAll _ _, fun k _ hk => killAll_getElem?_of_not_mem (by simpa using hk), fun k hk => ?_⟩, fun J hJ => ?_⟩
  · rw [Nat.zero_add] at hk
    exact ⟨fun a ha => h3 k hk a ha, fun a ha => (hd k hk a ha).2⟩
  · exact h4 X _ [] (fun _ _ => rfl) (.refl _) (LeftOwn.kill hJ (length_killAll _ _) (fun k hk => killAll_getElem?_of_not_mem hk) hd hlt)

theorem SameHeap.cons_same {x : Allocation} {X Y : List Allocation} (h : SameHeap X Y) : SameHeap (x :: X) (x :: Y) := by
  simpa using SameHeap.app (A := [x]) h
theorem SameHeap.to_app {J Y : List Allocation} (h : SameHeap [] Y) : SameHeap J (J ++ Y) := by
  simpa using SameHeap.app (A := J) h
theorem SameHeap.nil_all {J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : SameHeap [] J := by
  simpa using SameHeap.nil_app hJ (.refl [])
theorem SameHeap.app_left {A B X : List Allocation} (h : SameHeap A B) (hl : A.length = B.length) : SameHeap (A ++ X) (B ++ X) := by
  refine ⟨by simp [hl], fun i a ha => ?_⟩
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)]; exact h.2 i a ha
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
theorem SameHeap.ret {pre A B : List Allocation} {r : Nat} {x y : Allocation} (hR : pre[r]? = some x) (hx : x.kind = .Stack) (hy : y.kind = .Stack)
    (h : SameHeap (pre ++ A) (pre ++ B)) : SameHeap (pre ++ A) (pre.set r y ++ B) :=
  h.trans (SameHeap.app_left (SameHeap.set hR hx hy) (by simp))
theorem NoStack.consH {x : Allocation} {J : List Allocation} (hx : x.kind = .Heap) (h : NoStack J) : NoStack (x :: J) := by
  intro a ha hk
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd hx hk
  · exact h a ha hk

/-- A stack allocation of the caller, after the drop. -/
theorem Remains.slot {c : List Nat} {pre pre' : List Allocation} {r : Nat} {y : Allocation} (h : Remains c 0 pre pre') (hr : pre[r]? = some y) (hy : y.kind = .Stack) :
    pre'[r]? = some y := by
  have hl := (List.getElem?_eq_some_iff.mp hr).1
  by_cases hc : 0 + r ∈ c
  · have := (h.2.2 r hc).1 y hr; rw [hy] at this; cases this
  · rw [h.2.1 r hl hc, hr]

/-- **A call that takes the values `es`** and writes its result to the local `r`: what the callee needs, and the memory after it. -/
theorem Own.owned {c : List Nat} {pre X : List Allocation} {es fs : List (RepV × Bytes)} (h : Own c pre X (es ++ fs)) :
    ∃ c', Holds X es c' ∧ c'.Nodup ∧ (∀ i ∈ c', ∀ a, X[i]? = some a → a.kind = .Heap) ∧
      ∀ {r : Nat} {x y : Allocation} {M : List Allocation} {gs : List (RepV × Bytes)}, pre.length ≤ r → X[r]? = some x → x.kind = .Stack → y.kind = .Stack →
        LeftOwn c' (X.set r y) M gs →
        ∃ X' J, M = X' ++ J ∧ (∃ c'', Remains c'' 0 (X.set r y) X') ∧ NoStack J ∧ Own c pre (X' ++ J) (gs ++ fs) := by
  obtain ⟨c', g1, g2, g3, g4⟩ := h.call
  refine ⟨c', g1, g2, g3, fun {r x y M gs} hr hx hxk hy hL => ?_⟩
  have ho := g4 _ _ _ (getElem?_set_lt hr y) (SameHeap.set hx hxk hy) hL
  obtain ⟨p, hl, -⟩ := hL
  have hne : ∀ i ∈ c', r ≠ i := by
    rintro i hi rfl
    have := g3 r hi _ hx; rw [hxk] at this; cases this
  obtain ⟨X', J, rfl, e1, e2⟩ := hl.seg (fun i hi a ha => g3 i hi a (by rwa [List.getElem?_set_ne (hne i hi)] at ha))
    (fun i hi => by rw [List.length_set]; exact g1.lt i hi)
  exact ⟨X', J, rfl, ⟨c', e1⟩, e2, ho⟩

/-- One of the values. -/
theorem Own.has {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) {e : RepV × Bytes} (he : e ∈ es) : ∃ ids, e.1 X ids e.2 := by
  obtain ⟨S, h⟩ := h
  replace h := h.holds
  induction es generalizing S with
  | nil => simp at he
  | cons f es ih =>
    obtain ⟨i, j, -, -, h1, h2⟩ := h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨i, h1⟩
    · exact ih he j h2

/-- The caller's memory in the function's memory. -/
theorem Own.seg {c : List Nat} {pre A B : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre (A ++ B) es) (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap)
    (hl : A.length = pre.length) : Remains c 0 pre A := by
  obtain ⟨S, h⟩ := h
  refine ⟨hl, fun i hi hc => ?_, fun i hc => ?_⟩
  · rw [Nat.zero_add] at hc
    have := h.keep i hi hc
    rwa [List.getElem?_append_left (by omega)] at this
  · rw [Nat.zero_add] at hc
    refine ⟨hh i hc, fun a ha => h.heap i hc a ?_⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha

/-! ### What the library's calls leave, in general -/

/-- A call that took `c` and left `X` as `M ++ J`: `M` agrees with `X` but on `c`, the allocations `J` are dead or the new ones `ks`. -/
theorem LeftOwn.of_parts {c ks p : List Nat} {X M J : List Allocation} {es : List (RepV × Bytes)} (hl : M.length = X.length)
    (hk : ∀ i, i ∉ c → M[i]? = X[i]?) (hc : ∀ i ∈ c, ∃ a, M[i]? = some a ∧ a.kind = .Heap ∧ (a.live = true → i ∈ p))
    (hJ : CallJunk X.length ks J) (hks : ∀ k ∈ ks, k ∈ p) (hkh : ∀ k ∈ ks, ∀ a, (M ++ J)[k]? = some a → a.kind = .Heap) (hn : p.Nodup)
    (hp : ∀ i ∈ p, i ∈ c ∨ (i ∈ ks ∧ X.length ≤ i)) (hes : Holds (M ++ J) es p) : LeftOwn c X (M ++ J) es := by
  have hlt : ∀ i ∈ c, i < M.length := fun i hi => by obtain ⟨a, h, -⟩ := hc i hi; exact (List.getElem?_eq_some_iff.mp h).1
  have hcc : ∀ i ∈ c, ∀ a, (M ++ J)[i]? = some a → a.kind = .Heap ∧ (a.live = true → i ∈ p) := fun i hi a ha => by
    obtain ⟨a', h1, h2⟩ := hc i hi
    rw [List.getElem?_append_left (hlt i hi), h1] at ha
    cases ha; exact h2
  refine ⟨p, ⟨by simp [hl], fun i hi hn => by rw [List.getElem?_append_left (by omega), hk i hn], fun i a h1 h2 h3 => ?_, hn,
    fun i hi => (hp i hi).imp id (·.2), hes.lt, fun i hi a ha => (hcc i hi a ha).1, fun i hi a ha => ?_⟩, hes⟩
  · by_cases hi : i ∈ c
    · exact (hcc i hi a h1).2 h3
    · have h2 := h2.resolve_left hi
      rw [List.getElem?_append_right (by omega), hl] at h1
      rcases hJ _ a h1 with h4 | h4
      · rw [h4.1] at h3; cases h3
      · exact hks i (by simpa [Nat.add_sub_cancel' h2] using h4.2)
  · rcases hp i hi with h | h
    · exact (hcc i h a ha).1
    · exact hkh i h.1 a ha

/-- A call that wrote one of the heap allocations that it took, `kb`, and left all of them live. -/
theorem LeftOwn.write {c p : List Nat} {X J : List Allocation} {es : List (RepV × Bytes)} {kb : Nat} {K : Allocation} (hK : K.kind = .Heap)
    (hc : ∀ i ∈ c, ∃ a, X[i]? = some a ∧ a.kind = .Heap) (hn : c.Nodup) (hb : kb ∈ c) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack)
    (hp : p.Perm c) (hes : Holds (X.set kb K ++ J) es p) : LeftOwn c X (X.set kb K ++ J) es := by
  refine .of_parts (ks := []) (by simp) (fun i hi => List.getElem?_set_ne (by rintro rfl; exact hi hb)) (fun i hi => ?_) (.of_dead hJ) (by simp) (by simp)
    (hp.nodup_iff.mpr hn) (fun i hi => .inl (hp.mem_iff.mp hi)) hes
  obtain ⟨a, h1, h2⟩ := hc i hi
  by_cases h : kb = i
  · subst h; exact ⟨K, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h1).1, hK, fun _ => hp.mem_iff.mpr hi⟩
  · exact ⟨a, by rw [List.getElem?_set_ne h]; exact h1, h2, fun _ => hp.mem_iff.mpr hi⟩

/-- A call that took nothing and left the new allocations `ks`, those of its result `e`. -/
theorem LeftOwn.new {X J : List Allocation} {ks : List Nat} {e : RepV × Bytes} (hJ : CallJunk X.length ks J) (hk : ∀ k ∈ ks, X.length ≤ k) (hn : ks.Nodup)
    (hg : GoodV e.1) (h : e.1 (X ++ J) ks e.2) (hh : ∀ k ∈ ks, ∀ a, (X ++ J)[k]? = some a → a.kind = .Heap) : LeftOwn [] X (X ++ J) [e] :=
  .of_parts rfl (fun _ _ => rfl) (by simp) hJ (fun _ h => h) hh hn (fun i hi => .inr ⟨hi, hk i hi⟩) ⟨ks, [], by simp, hg, h, rfl⟩

/-- **The machine after a callee that took `c`, as in `CallExitO`, and changed its caller's local `kx`** (24 bytes of a `Vec`, say) through a
reference: `post bs b' es` for the result `bs`, the local's new bytes `b'` and the values left. -/
def CallExitL (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (c : List Nat) (pre : List Allocation) (kx : Nat) (ax : Int) (r : Nat) (raddr : Int) (al : Nat)
    (post : Bytes → Bytes → List (RepV × Bytes) → Prop) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (bs b' : Bytes) (es : List (RepV × Bytes)) (M : List Allocation) (acc : List Access) (ch : Nat),
    post bs b' es ∧ LeftOwn c ((pre.set kx ⟨b'.toArray, ax, 8, .Stack, true, ()⟩).set r ⟨bs.toArray, raddr, al, .Stack, true, ()⟩) M es ∧
    m = soloMachine prog gp fp vp M acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout ch

/-- **A call that takes the values `es`**, writes its result to the local `r` and changes the local `kx` (`CallExitL`). -/
theorem Own.ownedL {c : List Nat} {pre X : List Allocation} {es fs : List (RepV × Bytes)} (h : Own c pre X (es ++ fs)) :
    ∃ c', Holds X es c' ∧ c'.Nodup ∧ (∀ i ∈ c', ∀ a, X[i]? = some a → a.kind = .Heap) ∧
      ∀ {kx r : Nat} {x x' y y' : Allocation} {M : List Allocation} {gs : List (RepV × Bytes)}, pre.length ≤ kx → pre.length ≤ r →
        X[kx]? = some x → x.kind = .Stack → x'.kind = .Stack → X[r]? = some y → y.kind = .Stack → y'.kind = .Stack →
        LeftOwn c' ((X.set kx x').set r y') M gs →
        ∃ X' J, M = X' ++ J ∧ (∃ c'', Remains c'' 0 ((X.set kx x').set r y') X') ∧ NoStack J ∧ Own c pre (X' ++ J) (gs ++ fs) := by
  obtain ⟨c', g1, g2, g3, g4⟩ := h.call
  refine ⟨c', g1, g2, g3, fun {kx r x x' y y' M gs} hkx hr hx hxk hxk' hy hyk hyk' hL => ?_⟩
  obtain ⟨z, hz, hzk⟩ : ∃ z, (X.set kx x')[r]? = some z ∧ z.kind = .Stack := by
    by_cases e : kx = r
    · subst e; exact ⟨x', List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1, hxk'⟩
    · exact ⟨y, by rw [List.getElem?_set_ne e]; exact hy, hyk⟩
  have ho := g4 _ _ _ (fun i hi => by rw [getElem?_set_lt hr _ i hi, getElem?_set_lt hkx _ i hi]) ((SameHeap.set hx hxk hxk').trans (.set hz hzk hyk')) hL
  obtain ⟨p, hl, -⟩ := hL
  have hne : ∀ i ∈ c', kx ≠ i ∧ r ≠ i := fun i hi =>
    ⟨(by rintro rfl; have := g3 _ hi _ hx; rw [hxk] at this; cases this), (by rintro rfl; have := g3 _ hi _ hy; rw [hyk] at this; cases this)⟩
  obtain ⟨X', J, rfl, e1, e2⟩ := hl.seg
    (fun i hi a ha => g3 i hi a (by rwa [List.getElem?_set_ne (hne i hi).2, List.getElem?_set_ne (hne i hi).1] at ha))
    (fun i hi => by rw [List.length_set, List.length_set]; exact g1.lt i hi)
  exact ⟨X', J, rfl, ⟨c', e1⟩, e2, ho⟩

/-! ### A heap allocation as a value of its own -/

/-- The heap allocation `k` at `a` with the bytes `d`, between `Box::new_uninit` and the write of its content, say. The value has no bytes. -/
def HeapCell (k : Nat) (a : Int) (d : Bytes) : RepV := fun A ids _ => ids = [k] ∧ A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩

theorem HeapCell.good (k : Nat) (a : Int) (d : Bytes) : GoodV (HeapCell k a d) :=
  ⟨fun _ _ _ _ hf h => ⟨h.1, by rw [hf k (by simp [h.1])]; exact h.2⟩, fun _ _ _ h i hi => by
    rw [h.1, List.mem_singleton] at hi; subst hi; exact (List.getElem?_eq_some_iff.mp h.2).1⟩

/-- After a call that made the heap allocation `kh`; `k` and `n` are the length of the memory at the call. -/
theorem Own.newCell {c : List Nat} {pre X J : List Allocation} {es : List (RepV × Bytes)} {r kh k n : Nat} {x y : Allocation} {ah : Int} {d : Bytes}
    (h : Own c pre X es) (hr : pre.length ≤ r) (hx : X[r]? = some x) (hxk : x.kind = .Stack) (hy : y.kind = .Stack) (hkX : k = X.length) (hk : k ≤ kh)
    (hnX : n = X.length) (hJ : CallJunk n [kh] J) (hp : (X.set r y ++ J)[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩) :
    Own c pre (X.set r y ++ J) ((HeapCell kh ah d, []) :: es) := by
  subst hkX; subst hnX
  exact h.after (gs := [(HeapCell kh ah d, [])]) hr hx hxk hy
    (LeftOwn.one (by simpa using hJ) (by simpa using hk) (HeapCell.good _ _ _) ⟨rfl, hp⟩ fun a h => by rw [hp] at h; cases h; rfl)

/-- The function writes `d'` to its heap allocation `k`. -/
theorem Own.store {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {k : Nat} {a : Int} {d : Bytes}
    (h : Own c pre X ((HeapCell k a d, []) :: es)) (d' : Bytes) : Own c pre (X.set k ⟨d'.toArray, a, 8, .Heap, true, ()⟩) ((HeapCell k a d', []) :: es) := by
  obtain ⟨c', h1, h2, h3, h4⟩ := Own.call (es := [(HeapCell k a d, [])]) (fs := es) h
  obtain ⟨_, _, rfl, -, ⟨rfl, hk⟩, rfl⟩ := h1
  have hl := (List.getElem?_eq_some_iff.mp hk).1
  have := h4 X _ [(HeapCell k a d', [])] (fun _ _ => rfl) (.refl X) (LeftOwn.write (J := []) (kb := k) (K := ⟨d'.toArray, a, 8, .Heap, true, ()⟩) rfl
    (fun i hi => by simp only [List.append_nil, List.mem_singleton] at hi; subst hi; exact ⟨_, hk, rfl⟩) h2 (by simp) (by simp) (.refl _)
    ⟨[k], [], rfl, HeapCell.good _ _ _, ⟨rfl, by rw [List.append_nil, List.getElem?_set_self hl]⟩, rfl⟩)
  rw [List.append_nil] at this
  exact this

end MiniRust
