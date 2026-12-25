import MiniRustLean.Frontend.Elab
import MiniRustLean.Library.Drop.BoxGlue
import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Library.Drop.Owned
import MiniRustLean.Library.Option.Box
import MiniRustLean.Library.Iter.RangeIntoIter
import MiniRustLean.Library.Iter.RangeNext
import MiniRustLean.Library.Vec.Basic
import MiniRustLean.Library.Vec.Index
import MiniRustLean.Library.Vec.Push
import MiniRustLean.Library.Vec.ToVec
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.DecodeFields
import MiniRustLean.Proof.EntryBox
import MiniRustLean.Proof.EntryLayout
import MiniRustLean.Proof.Recursive
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.TypedAppend
import SB0002.Stage

/-! SB-0002: ropes in memory, and owned heap values between calls (`Own`). -/

section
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
* `Seg c n X M`: what of a memory `X` is still there after a call, segment by segment: the literal stack allocations (`Seg.cons`)
  and the caller's memory and earlier calls' allocations but for `c` (`Seg.app`).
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
def Seg (c : List Nat) (n : Nat) (X M : List Allocation) : Prop :=
  M.length = X.length ∧ (∀ i, i < X.length → n + i ∉ c → M[i]? = X[i]?) ∧
    ∀ i, n + i ∈ c → (∀ a, X[i]? = some a → a.kind = .Heap) ∧ ∀ a, M[i]? = some a → a.kind = .Heap

/-- No stack allocation is live. -/
def NoStack (J : List Allocation) : Prop := ∀ a ∈ J, a.kind ≠ .Heap → a.live = false

theorem Left.seg {c p : List Nat} {X M : List Allocation} (h : Left c p X M) (hc : ∀ i ∈ c, ∀ a, X[i]? = some a → a.kind = .Heap) (hl : ∀ i ∈ c, i < X.length) :
    ∃ X' J, M = X' ++ J ∧ Seg c 0 X X' ∧ NoStack J := by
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

theorem Seg.cons {c : List Nat} {n : Nat} {x : Allocation} {X M : List Allocation} (h : Seg c n (x :: X) M) (hx : x.kind = .Stack) :
    ∃ M', M = x :: M' ∧ Seg c (n + 1) X M' := by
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

theorem Seg.app {c : List Nat} {n : Nat} {A X M : List Allocation} (h : Seg c n (A ++ X) M) :
    ∃ A' M', M = A' ++ M' ∧ Seg c n A A' ∧ Seg c (n + A.length) X M' := by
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

theorem Seg.nil {c : List Nat} {n : Nat} {M : List Allocation} (h : Seg c n [] M) : M = [] := List.eq_nil_of_length_eq_zero h.1

/-- An earlier call's allocations. -/
theorem Seg.noStack {c : List Nat} {n : Nat} {X M : List Allocation} (h : Seg c n X M) (hX : NoStack X) : NoStack M := by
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

end MiniRust
end

section
/-! The algorithm of SB-0002's translation on trees, and what its results represent. -/
namespace MiniRust.VGTest.SB0002

/-- An `Option<Box<Rope>>`; a `Rope` is a `node`. -/
inductive T
  | nil
  | node (l r : T) (v : List Int) (w : Nat)

namespace T

def isNil : T → Bool
  | nil => true
  | _ => false

/-- The string a rope holds, `""` for no rope. -/
def str : T → List Int
  | nil => []
  | node l r v _ => if 0 < v.length then v else l.str ++ r.str

/-- The specification's `well_formed`, of each node. -/
def Wf : T → Prop
  | nil => True
  | node l r v w => (0 < v.length → l = nil ∧ r = nil) ∧ (w = 0 → l = nil) ∧ l.Wf ∧ r.Wf ∧ w = match l with | nil => v.length | l => l.str.length

/-- `Rope::str_len`. -/
def len : T → Nat
  | nil => 0
  | node l r _ w => if l.isNil && r.isNil then w else w + r.len

/-- `Rope::make_leaf`. -/
def leaf (v : List Int) : T := node nil nil v v.length

/-- `Rope::concat`. -/
def cat (a b : T) : T := node (if a.len = 0 then nil else a) b [] a.len

/-- `Rope::split`. -/
def split : T → Nat → T × T
  | nil, _ => (nil, nil)
  | node l r v w, i =>
    if l.isNil && r.isNil then (leaf (v.take i), leaf (v.drop i))
    else if i < w then
      if r.isNil then l.split i else ((l.split i).1, ((l.split i).2).cat r)
    else if w < i then
      if l.isNil then r.split (i - w) else (l.cat (r.split (i - w)).1, (r.split (i - w)).2)
    else if i = 0 then (leaf [], node l r v w)
    else (l, if r.isNil then leaf [] else r)

theorem isNil_iff {t : T} : t.isNil = true ↔ t = nil := by cases t <;> simp [isNil]
theorem isNil_false {t : T} (h : t ≠ nil) : t.isNil = false := by cases t <;> simp_all [isNil]

theorem str_node_nil {v : List Int} {w : Nat} : (node nil nil v w).str = v := by
  cases v <;> simp [str]

/-- The weight of a well-formed node is the length of its left part. -/
theorem Wf.weight {l r : T} {v : List Int} {w : Nat} (h : (node l r v w).Wf) (hn : ¬ (l = nil ∧ r = nil)) :
    v = [] ∧ w = l.str.length ∧ (node l r v w).str = l.str ++ r.str := by
  obtain ⟨h1, -, -, -, h5⟩ := h
  have hv : v = [] := by
    rcases v with _ | ⟨a, v⟩
    · rfl
    · exact absurd (h1 (by simp)) hn
  subst hv
  refine ⟨rfl, ?_, by simp [str]⟩
  cases l <;> simpa [str] using h5

theorem Wf.len {t : T} : t.Wf → t.len = t.str.length := by
  induction t with
  | nil => intro _; rfl
  | node l r v w _ ihr =>
    intro h
    by_cases hn : l = nil ∧ r = nil
    · obtain ⟨rfl, rfl⟩ := hn
      rw [str_node_nil]
      simpa [T.len, isNil, Wf] using h
    · obtain ⟨-, h2, h3⟩ := h.weight hn
      have : (l.isNil && r.isNil) = false := by
        rw [Bool.eq_false_iff]; intro hc; rw [Bool.and_eq_true, isNil_iff, isNil_iff] at hc; exact hn hc
      rw [h3, List.length_append, ← h2, ← ihr h.2.2.2.1]
      simp [T.len, this]

theorem wf_leaf (v : List Int) : (leaf v).Wf := by simp [leaf, Wf]
theorem str_leaf (v : List Int) : (leaf v).str = v := str_node_nil

theorem Wf.cat {a b : T} (ha : a.Wf) (hb : b.Wf) : (a.cat b).Wf ∧ (a.cat b).str = a.str ++ b.str := by
  unfold T.cat
  rw [ha.len]
  by_cases h : a.str.length = 0
  · have : a.str = [] := List.eq_nil_of_length_eq_zero h
    simp [Wf, str, hb, this]
  · rw [ite_eq_right h]
    refine ⟨⟨by simp, fun h' => absurd h' h, ha, hb, ?_⟩, by simp [str]⟩
    cases a with
    | nil => exact absurd rfl h
    | node => rfl

/-- **`split` is right.** -/
theorem Wf.split {t : T} : ∀ {i : Nat}, t.Wf → i ≤ t.str.length →
    (t.split i).1.Wf ∧ (t.split i).2.Wf ∧ (t.split i).1.str = t.str.take i ∧ (t.split i).2.str = t.str.drop i := by
  induction t with
  | nil => intro i _ h; simp [T.split, Wf, str]
  | node l r v w ihl ihr =>
    intro i h hi
    unfold T.split
    by_cases hn : l = nil ∧ r = nil
    · obtain ⟨rfl, rfl⟩ := hn
      rw [str_node_nil]
      simp [isNil, wf_leaf, str_leaf]
    · obtain ⟨-, hw, hs⟩ := h.weight hn
      have hb : (l.isNil && r.isNil) = false := by
        rw [Bool.eq_false_iff]; intro hc; rw [Bool.and_eq_true, isNil_iff, isNil_iff] at hc; exact hn hc
      obtain ⟨-, -, hl, hr, -⟩ := id h
      rw [hs] at hi ⊢
      rw [List.length_append] at hi
      rw [hb, ite_eq_right (by simp)]
      split
      · rename_i hlt
        obtain ⟨a1, a2, a3, a4⟩ := ihl (i := i) hl (by omega)
        by_cases hr0 : r = nil
        · subst hr0
          simp [isNil, a1, a2, a3, a4, str]
        · obtain ⟨c1, c2⟩ := a2.cat hr
          rw [isNil_false hr0, ite_eq_right (by simp)]
          exact ⟨a1, c1, by rw [a3, List.take_append_of_le_length (by omega)], by rw [c2, a4, List.drop_append_of_le_length (by omega)]⟩
      · split
        · rename_i hlt hgt
          obtain ⟨a1, a2, a3, a4⟩ := ihr (i := i - w) hr (by omega)
          have e1 : (l.str ++ r.str).take i = l.str ++ r.str.take (i - w) := by
            rw [List.take_append, List.take_of_length_le (by omega), hw]
          have e2 : (l.str ++ r.str).drop i = r.str.drop (i - w) := by
            rw [List.drop_append, List.drop_of_length_le (by omega), hw, List.nil_append]
          by_cases hl0 : l = nil
          · subst hl0
            rw [e1, e2]
            simp [isNil, a1, a2, a3, a4, str]
          · obtain ⟨c1, c2⟩ := hl.cat a1
            rw [isNil_false hl0, ite_eq_right (by simp), e1, e2]
            exact ⟨c1, a2, by rw [c2, a3], a4⟩
        · rename_i hlt hgt
          split
          · rename_i h0
            subst h0
            exact ⟨wf_leaf _, h, by rw [str_leaf]; simp, by rw [hs]; simp⟩
          · have hiw : i = l.str.length := by omega
            subst hiw
            refine ⟨hl, ?_, by simp, ?_⟩
            · split
              · exact wf_leaf _
              · exact hr
            · by_cases hr0 : r = nil
              · subst hr0; simp [isNil, str_leaf, str]
              · rw [isNil_false hr0]; simp

/-- `Rope::delete`. -/
def del (t : T) (i n : Nat) : T := (t.split i).1.cat (((t.split i).2.split n).2)

theorem Wf.del {t : T} {i n : Nat} (h : t.Wf) (hi : i + n ≤ t.str.length) :
    (t.del i n).Wf ∧ (t.del i n).str = t.str.take i ++ t.str.drop (i + n) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.split (i := i) (by omega)
  obtain ⟨-, b2, -, b4⟩ := a2.split (i := n) (by rw [a4, List.length_drop]; omega)
  obtain ⟨c1, c2⟩ := a1.cat b2
  exact ⟨c1, by rw [T.del, c2, a3, b4, a4, List.drop_drop]⟩

end T
end MiniRust.VGTest.SB0002
end

section
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## A rope in memory -/

abbrev byteR : Rep Int := Rep.int ⟨.Unsigned, 1⟩
abbrev kidTy : Ty := .Ptr (boxPtrTy 48 8)
abbrev vecTy : Ty := .Tuple [] ⟨24, 8, .none⟩ .none
abbrev u64Ty : Ty := .Int ⟨.Unsigned, 8⟩

/-- An `Option<Box<Rope>>` that holds the rope `t`, or none. -/
def optR : T → RepV
  | .nil => fun _ ids bs => ids = [] ∧ bs = optPtrBytes .none
  | .node l r v w => fun A => Rep.box 48 8 evalR A
      (StructV 48 [⟨24, kidTy, optR l⟩, ⟨32, kidTy, optR r⟩, ⟨0, vecTy, fun A => Rep.vec 1 1 byteR A v⟩, ⟨40, u64Ty, fun _ ids bs => ids = [] ∧ bs = (u64Bytes w).toList⟩])

/-- A `Rope`. -/
def ropeR : T → RepV
  | .nil => fun _ _ _ => False
  | .node l r v w => StructV 48 [⟨24, kidTy, optR l⟩, ⟨32, kidTy, optR r⟩, ⟨0, vecTy, fun A => Rep.vec 1 1 byteR A v⟩, ⟨40, u64Ty, fun _ ids bs => ids = [] ∧ bs = (u64Bytes w).toList⟩]

/-- The `Vec<u8>` of a rope. -/
abbrev vecR (v : List Int) : RepV := fun A => Rep.vec 1 1 byteR A v

/-- A box: the heap allocation `k` holds `b`. -/
def cellR (k : Nat) (a : Int) (b : Bytes) : RepV := fun A ids _ => ids = [k] ∧ A[k]? = some ⟨b.toArray, a, 8, .Heap, true, ()⟩

theorem vecR_good (v : List Int) : GoodV (vecR v) := .of_good (Rep.vec_good (Rep.pure_good _)) v

theorem weight_good (w : Nat) : GoodV (fun _ ids bs => ids = [] ∧ bs = (u64Bytes w).toList) :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ h k hk => by simp [h.1] at hk⟩

theorem ropeS_good {l r : T} {v : List Int} {w : Nat} (hl : GoodV (optR l)) (hr : GoodV (optR r)) : GoodV (ropeR (.node l r v w)) := by
  unfold ropeR
  refine .struct ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hl, hr, vecR_good v, weight_good w⟩

theorem optR_good : ∀ t, GoodV (optR t)
  | .nil => goodV_none
  | .node l r v w => by
    have := ropeS_good (v := v) (w := w) (optR_good l) (optR_good r)
    rw [optR]
    exact .box this

theorem ropeR_good : ∀ t, GoodV (ropeR t)
  | .nil => ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  | .node l r _ _ => ropeS_good (optR_good l) (optR_good r)

theorem cellR_good (k : Nat) (a : Int) (b : Bytes) : GoodV (cellR k a b) :=
  ⟨fun _ _ _ _ hf h => ⟨h.1, by rw [hf k (by simp [h.1])]; exact h.2⟩, fun _ _ _ h i hi => by
    rw [h.1, List.mem_singleton] at hi; subst hi; exact (List.getElem?_eq_some_iff.mp h.2).1⟩

theorem optR_node {l r : T} {v : List Int} {w : Nat} {A : List Allocation} {ids : List Nat} {bs : Bytes} :
    optR (.node l r v w) A ids bs ↔ ∃ (k : Nat) (a : Int) (b : Bytes) (ids' : List Nat), ids = k :: ids' ∧ bs = ptrBytes k a ∧
      A[k]? = some ⟨b.toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a 48 ∧ b.length = 48 ∧ ropeR (.node l r v w) A ids' b := by
  rw [optR]
  constructor
  · rintro ⟨k, a, d, ids', h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨k, a, d, ids', h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8⟩
  · rintro ⟨k, a, d, ids', h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8⟩
    exact ⟨k, a, d, ids', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- An `Option<Box<Rope>>` is a null pointer or points to a live allocation of 48 bytes. -/
theorem optR_ptr {t : T} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : optR t A ids bs) :
    ∃ p, bs = optPtrBytes p ∧ BoxTarget 48 A p ∧ p.isNone = t.isNil := by
  cases t with
  | nil => exact ⟨none, h.2, trivial, rfl⟩
  | node l r v w =>
    obtain ⟨k, a, b, ids', -, h2, h3, h4, h5, -⟩ := optR_node.mp h
    exact ⟨some (k, a), h2, ⟨h4, b, .Heap, h5, h3⟩, rfl⟩

theorem vecR_length {v : List Int} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : vecR v A ids bs) : bs.length = 24 := by
  rcases h with ⟨-, -, rfl⟩ | ⟨cap, kb, ab, d, ids', -, -, -, -, rfl, -⟩ <;> rfl

/-- The bytes of a rope, field by field. -/
theorem ropeR_node {l r : T} {v : List Int} {w : Nat} {A : List Allocation} {ids : List Nat} {bs : Bytes} :
    ropeR (.node l r v w) A ids bs ↔ ∃ (vb lb rb : Bytes) (il ir iv : List Nat), bs = vb ++ (lb ++ (rb ++ (u64Bytes w).toList)) ∧ ids = il ++ (ir ++ iv) ∧
      optR l A il lb ∧ optR r A ir rb ∧ vecR v A iv vb := by
  rw [ropeR]
  have s1 : kidTy.sizeN = 8 := rfl
  have s2 : vecTy.sizeN = 24 := rfl
  have s3 : u64Ty.sizeN = 8 := rfl
  constructor
  · rintro ⟨hl, il, _, rfl, h1, ir, _, rfl, h2, iv, _, rfl, h3, iw, _, rfl, ⟨rfl, h4⟩, rfl⟩
    simp only [s1, s2, s3, List.drop_zero] at h1 h2 h3 h4
    refine ⟨_, _, _, il, ir, iv, ?_, by simp, h1, h2, h3⟩
    rw [← h4]
    have e1 : bs = bs.take 24 ++ bs.drop 24 := (List.take_append_drop _ _).symm
    have e2 : bs.drop 24 = (bs.drop 24).take 8 ++ bs.drop 32 := by
      conv_lhs => rw [← List.take_append_drop 8 (bs.drop 24), List.drop_drop]
    have e3 : bs.drop 32 = (bs.drop 32).take 8 ++ bs.drop 40 := by
      conv_lhs => rw [← List.take_append_drop 8 (bs.drop 32), List.drop_drop]
    have e4 : (bs.drop 40).take 8 = bs.drop 40 := List.take_of_length_le (by simp [hl])
    rw [e4, ← e3, ← e2, ← e1]
  · rintro ⟨vb, lb, rb, il, ir, iv, rfl, rfl, h1, h2, h3⟩
    have g1 := vecR_length h3
    have g2 : lb.length = 8 := by obtain ⟨p, rfl, -⟩ := optR_ptr h1; exact optPtrBytes_length p
    have g3 : rb.length = 8 := by obtain ⟨p, rfl, -⟩ := optR_ptr h2; exact optPtrBytes_length p
    have g4 : (u64Bytes w).toList.length = 8 := by simp [u64Bytes_size]
    refine ⟨by simp [g1, g2, g3, u64Bytes_size], il, _, rfl, ?_, ir, iv, rfl, ?_, iv, [], by simp, ?_, [], [], rfl, ⟨rfl, ?_⟩, rfl⟩
    · simp only [s1]
      rw [show 24 = vb.length from g1.symm, List.drop_left, show 8 = lb.length from g2.symm, List.take_left]; exact h1
    · simp only [s1]
      rw [show 32 = vb.length + 8 by omega, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, show vb.length + 8 - vb.length = lb.length by omega,
        List.drop_left, show 8 = rb.length from g3.symm, List.take_left]; exact h2
    · simp only [s2, List.drop_zero]
      rw [show 24 = vb.length from g1.symm, List.take_left]; exact h3
    · simp only [s3]
      rw [show 40 = vb.length + 16 by omega, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, show vb.length + 16 - vb.length = lb.length + 8 by omega,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, show lb.length + 8 - lb.length = rb.length by omega, List.drop_left]
      exact List.take_of_length_le (by omega)

theorem ropeR_length {t : T} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : ropeR t A ids bs) : bs.length = 48 := by
  cases t with
  | nil => exact h.elim
  | node l r v w => rw [ropeR] at h; exact h.1

/-! ## The same, as owned values -/

variable {A : List Allocation} {es : List (RepV × Bytes)} {S : List Nat}

/-- A rope is its two children and its `Vec`. -/
theorem holds_rope {l r : T} {v : List Int} {w : Nat} {b : Bytes} (h : Holds A ((ropeR (.node l r v w), b) :: es) S) :
    ∃ vb lb rb, b = vb ++ (lb ++ (rb ++ (u64Bytes w).toList)) ∧ Holds A ((optR l, lb) :: (optR r, rb) :: (vecR v, vb) :: es) S := by
  obtain ⟨i, j, rfl, -, h1, h2⟩ := h
  obtain ⟨vb, lb, rb, il, ir, iv, h3, rfl, h4, h5, h6⟩ := ropeR_node.mp h1
  exact ⟨vb, lb, rb, h3, il, _, by simp, optR_good l, h4, ir, _, rfl, optR_good r, h5, iv, j, rfl, vecR_good v, h6, h2⟩

theorem holds_rope' {l r : T} {v : List Int} {w : Nat} {vb lb rb : Bytes} (h : Holds A ((optR l, lb) :: (optR r, rb) :: (vecR v, vb) :: es) S) :
    Holds A ((ropeR (.node l r v w), vb ++ (lb ++ (rb ++ (u64Bytes w).toList))) :: es) S := by
  obtain ⟨il, _, rfl, -, h4, ir, _, rfl, -, h5, iv, j, rfl, -, h6, h2⟩ := h
  exact ⟨il ++ (ir ++ iv), j, by simp, ropeR_good (.node l r v w), ropeR_node.mpr ⟨vb, lb, rb, il, ir, iv, rfl, rfl, h4, h5, h6⟩, h2⟩

/-- A box is its allocation and the rope in it. -/
theorem holds_box {l r : T} {v : List Int} {w : Nat} {b : Bytes} (h : Holds A ((optR (.node l r v w), b) :: es) S) :
    ∃ k a d, b = ptrBytes k a ∧ BoxAddr a 48 ∧ d.length = 48 ∧ Holds A ((cellR k a d, []) :: (ropeR (.node l r v w), d) :: es) S := by
  obtain ⟨i, j, rfl, -, h1, h2⟩ := h
  obtain ⟨k, a, d, ids', rfl, h3, h4, h5, h6, h7⟩ := optR_node.mp h1
  exact ⟨k, a, d, h3, h5, h6, [k], ids' ++ j, rfl, cellR_good _ _ _, ⟨rfl, h4⟩, ids', j, rfl, ropeR_good (.node l r v w), h7, h2⟩

theorem holds_box' {t : T} (ht : t.isNil = false) {k : Nat} {a : Int} {d : Bytes} (ha : BoxAddr a 48) (h : Holds A ((cellR k a d, ([] : Bytes)) :: (ropeR t, d) :: es) S) :
    Holds A ((optR t, ptrBytes k a) :: es) S := by
  obtain ⟨_, _, rfl, -, ⟨rfl, h4⟩, ids', j, rfl, -, h7, h2⟩ := h
  cases t with
  | nil => cases ht
  | node l r v w =>
    have h7' : ropeR (.node l r v w) A ids' d := h7
    exact ⟨k :: ids', j, by simp, optR_good (.node l r v w), optR_node.mpr ⟨k, a, d, ids', rfl, rfl, h4, ha, ropeR_length h7', h7'⟩, h2⟩

/-- No child. -/
theorem holds_nil {b : Bytes} (h : Holds A ((optR .nil, b) :: es) S) : b = optPtrBytes none ∧ Holds A es S := by
  obtain ⟨i, j, rfl, -, ⟨rfl, h1⟩, h2⟩ := h
  exact ⟨h1, h2⟩
theorem holds_nil' (h : Holds A es S) : Holds A ((optR .nil, optPtrBytes none) :: es) S :=
  ⟨[], S, rfl, optR_good .nil, ⟨rfl, rfl⟩, h⟩

/-- The empty `Vec`. -/
theorem holds_vecNew (h : Holds A es S) : Holds A ((vecR [], vecHdr 0 (vecPtr 1 none) 0) :: es) S :=
  ⟨[], S, rfl, vecR_good [], .inl ⟨rfl, rfl, rfl⟩, h⟩

/-! ## The drops -/

minirust_generic_library Del from "program.json" fn 3 leaving 4, 5, 6, 7
minirust_generic_library Clo from "program.json" fn 5 leaving 8, 10, 11
minirust_generic_library Spl from "program.json" fn 6 leaving 4, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19
minirust_generic_library Cat from "program.json" fn 7 leaving 4, 8, 10, 18, 20
minirust_generic_library Sub from "program.json" fn 13 leaving 9, 18, 29, 30, 31, 32
minirust_generic_library Leaf from "program.json" fn 15 leaving 9, 14
minirust_generic_library Len from "program.json" fn 20 leaving 12

end MiniRust.VGTest.SB0002
end

section
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The bytes of a `Rope` whose fields are given: the `Vec`'s capacity, buffer and length, the children's pointers, the weight. -/
def nodeB (cap : Int) (pv : Option (Nat × Int)) (n : Int) (pl pr : Option (Nat × Int)) (w : Int) : Bytes :=
  vecHdr cap (vecPtr 1 pv) n ++ (optPtrBytes pl ++ (optPtrBytes pr ++ (u64Bytes w).toList))

theorem nodeB_length (cap : Int) (pv : Option (Nat × Int)) (n : Int) (pl pr : Option (Nat × Int)) (w : Int) : (nodeB cap pv n pl pr w).length = 48 := by
  rcases pv with _ | ⟨_, _⟩ <;> simp [nodeB, vecHdr, vecPtr, ptrBytes, optPtrBytes_length, u64Bytes_size]

/-- What the header of a `Vec<u8>` says. -/
structure VecOk (cap : Int) (pv : Option (Nat × Int)) (n : Int) : Prop where
  c0 : 0 ≤ cap
  c1 : cap ≤ I64_MAX
  a0 : 0 < vecAddr 1 pv
  a1 : vecAddr 1 pv < U64_MOD
  n0 : 0 ≤ n
  n1 : n ≤ cap

theorem vecR_hdr {v : List Int} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : vecR v A ids bs) :
    ∃ (cap : Nat) (pv : Option (Nat × Int)), bs = vecHdr cap (vecPtr 1 pv) v.length ∧ VecOk cap pv v.length := by
  obtain ⟨cap, p, d, ids', h1, h2, h3, -, -⟩ := Rep.vec_iff.mp h
  refine ⟨cap, p, h3, ?_⟩
  rcases p with _ | ⟨k, a⟩
  · obtain ⟨rfl, -⟩ := h2
    exact ⟨by omega, by omega, by simp [vecAddr], by simp [vecAddr], by omega, by omega⟩
  · obtain ⟨h4, h5, -, ⟨-, h6, h7⟩, h8⟩ := h2
    exact ⟨by omega, by omega, h6, by simp only [vecAddr]; omega, by omega, by omega⟩

theorem vecPtr_eight (p : Option (Nat × Int)) : ∃ p0 p1 p2 p3 p4 p5 p6 p7, vecPtr 1 p = [p0, p1, p2, p3, p4, p5, p6, p7] := by
  rcases p with _ | ⟨kb, ab⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- The bytes of a rope: its fields. -/
theorem rope_bytes {l r : T} {v : List Int} {w : Nat} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : ropeR (.node l r v w) A ids bs) :
    ∃ (cap : Nat) (pv pl pr : Option (Nat × Int)) (il ir iv : List Nat), bs = nodeB cap pv v.length pl pr w ∧ VecOk cap pv v.length ∧
      BoxTarget 48 A pl ∧ BoxTarget 48 A pr ∧ pl.isNone = l.isNil ∧ pr.isNone = r.isNil ∧ ids = il ++ (ir ++ iv) ∧
      optR l A il (optPtrBytes pl) ∧ optR r A ir (optPtrBytes pr) ∧ vecR v A iv (vecHdr cap (vecPtr 1 pv) v.length) := by
  obtain ⟨vb, lb, rb, il, ir, iv, rfl, h1, h2, h3, h4⟩ := ropeR_node.mp h
  obtain ⟨pl, rfl, h5, h6⟩ := optR_ptr h2
  obtain ⟨pr, rfl, h7, h8⟩ := optR_ptr h3
  obtain ⟨cap, pv, rfl, h9⟩ := vecR_hdr h4
  exact ⟨cap, pv, pl, pr, il, ir, iv, rfl, h9, h5, h7, h6, h8, h1, h2, h3, h4⟩

theorem T.isNil_false_ne {t : T} (h : t.isNil = false) : t ≠ .nil := by rintro rfl; cases h

/-- What the arithmetic on a rope needs. -/
def Ok (t : T) : Prop := t.Wf ∧ t.str.length < OBJECT_BYTES_SUP

theorem Ok.weight {l r : T} {v : List Int} {w : Nat} (h : Ok (.node l r v w)) : w ≤ (T.node l r v w).str.length := by
  by_cases hn : l = .nil ∧ r = .nil
  · obtain ⟨rfl, rfl⟩ := hn
    rw [T.str_node_nil]
    have := h.1.2.2.2.2
    simp only at this; omega
  · obtain ⟨-, h2, h3⟩ := h.1.weight hn
    rw [h3, List.length_append]; omega

theorem Ok.left {l r : T} {v : List Int} {w : Nat} (h : Ok (.node l r v w)) : Ok l := by
  refine ⟨h.1.2.2.1, ?_⟩
  by_cases hn : l = .nil ∧ r = .nil
  · rw [hn.1]; simp [T.str]
  · have := h.2; rw [(h.1.weight hn).2.2, List.length_append] at this; omega

theorem Ok.right {l r : T} {v : List Int} {w : Nat} (h : Ok (.node l r v w)) : Ok r := by
  refine ⟨h.1.2.2.2.1, ?_⟩
  by_cases hn : l = .nil ∧ r = .nil
  · rw [hn.2]; simp [T.str]
  · have := h.2; rw [(h.1.weight hn).2.2, List.length_append] at this; omega

/-- The rope of a child's pointer. -/
theorem optR_some {t : T} {A : List Allocation} {ids : List Nat} {k : Nat} {a : Int} (h : optR t A ids (optPtrBytes (some (k, a)))) (h0 : BoxAddr a 48) :
    ∃ (b : Bytes) (ids' : List Nat), A[k]? = some ⟨b.toArray, a, 8, .Heap, true, ()⟩ ∧ ids = k :: ids' ∧ ropeR t A ids' b := by
  have hc : ∀ {k : Nat} {a : Int}, BoxAddr a 48 → Entry.CRange (some (k, a)) := fun ⟨_, h1, h2⟩ => ⟨by omega, by omega⟩
  cases t with
  | nil =>
    have := Entry.optPtrBytes_inj h.2 (hc h0) trivial
    cases this
  | node l r v w =>
    obtain ⟨k', a', b, ids', h1, h2, h3, h4, -, h5⟩ := optR_node.mp h
    have := Entry.optPtrBytes_inj (c' := some (k', a')) h2 (hc h0) (hc h4)
    cases this
    exact ⟨b, ids', h3, h1, h5⟩

theorem ropeR_append {t : T} {A : List Allocation} {ids : List Nat} {b : Bytes} (h : ropeR t A ids b) (L : List Allocation) : ropeR t (A ++ L) ids b :=
  (ropeR_good t).local_ _ _ _ _ (fun k hk => List.getElem?_append_left ((ropeR_good t).bound _ _ _ h k hk)) h

end MiniRust.VGTest.SB0002
end

section
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- A return slot of 48 bytes. -/
theorem slot48 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat} (h : RetSlot pre r addr 48 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47, r < pre.length ∧ pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: b40 :: b41 :: b42 :: b43 :: b44 :: b45 :: b46 :: b47 :: [], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, hr, h1, h2⟩

/-- **`Rope::make_leaf`**. -/
theorem leaf_summary (ns : Leaf.Names) (nN : VecLen.Names) (hb : Leaf.Body prog ns) (hp : Leaf.Ptrs fp ns)
    (bN : VecLen.Body prog nN I64_MAX) (pN : VecLen.Ptrs fp nN) (eN : nN.Vec_len = ns.Vec_len) {cap n : Int} {pv : Option (Nat × Int)} (hv : VecOk cap pv n) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 48 8 → LocalAddr raddr 8 48 → LocalAddr x0 8 48 → LocalAddr x1 8 24 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (nodeB cap pv n none none n).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecHdr cap (vecPtr 1 pv) n).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Leaf.Rope_make_leaf ns) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨c0, c1, a0, a1, n0, n1⟩ := hv
  have fN := bN.Vec_len; have qN := pN.Vec_len; rw [eN] at fN qN
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, hrl, hR, hR'⟩ := slot48 hslot
  have sN := fun pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' =>
    vecLen_summary o prog gp fp vp nN _ bN pN 1 pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' .Stack [] [] pv cap n
  rcases pv with _ | ⟨kb, ab⟩ <;> (
    simp only [vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.toList_toArray, List.length_nil, List.length_cons, Nat.reduceAdd, Nat.cast_zero, Nat.cast_ofNat, Int.add_zero, List.append_nil, List.nil_append, List.cons_append] at a0 a1 sN
    minirust_facts
    simp only [callFrame1, soloMachine, nodeB, optPtrBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_call_at [VecLen.Vec_len] sN entering 2
    minirust_run 60
    minirust_return_any)

end MiniRust.VGTest.SB0002
end

section
namespace MiniRust
open MiniRust.Entry (RepV GoodV)

/-- Every heap allocation of `X` is in `Z` as it was; `Z` may have others, and other stack allocations. -/
def HeapIn (X Z : List Allocation) : Prop := ∀ (i : Nat) (a : Allocation), a.kind = .Heap → X[i]? = some a → Z[i]? = some a

theorem HeapIn.of_same {X Z : List Allocation} (h : SameHeap X Z) : HeapIn X Z := fun i a ha => (h.2 i a ha).mp
theorem HeapIn.append (X L : List Allocation) : HeapIn X (X ++ L) := fun _ _ _ h => by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
theorem HeapIn.trans {X Y Z : List Allocation} (h : HeapIn X Y) (h' : HeapIn Y Z) : HeapIn X Z := fun i a ha hi => h' i a ha (h i a ha hi)
theorem HeapIn.refl (X : List Allocation) : HeapIn X X := fun _ _ _ h => h

/-- `bs` represents the value `v` of type `ty` wherever the heap allocations of `X` are: `TypedAt` for a value that owns heap allocations,
kept while the function changes its own stack allocations. -/
structure TypedH (X : List Allocation) (ty : Ty) (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) : Prop where
  decode : Ty.decode ty bs = .ok (some v)
  encode : Ty.encode ty v = .ok bs
  check : ∀ (Z : List Allocation), HeapIn X Z → ∀ prog acc ipc ths a sy lk gp fp vp so se c,
    ({ prog, mem := { memory := { allocations := AllocList.ofArray (List.toArray Z) }, accesses := acc },
       intptrcast := ipc, threads := ths, active_thread := a, synchronized_threads := sy, locks := lk,
       global_ptrs := gp, fn_ptrs := fp, vtable_ptrs := vp, stdout := so, stderr := se, choices := c } :
      Machine BasicMemory).check_value v ty = .ok ()
  abi : check_abi_compatibility ty ty = true
  retag : ∀ (o : Oracle) (b : Bool) prog mem ipc (f : StackFrame BasicMemory) fs st up ts sy lk gp fp vp so se c,
    (Machine.retag_val v ty b).run' o
        (⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩ : Machine BasicMemory) =
      (.ok v, ⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩)

theorem TypedH.of_at {X : List Allocation} {ty : Ty} {bs : List (AbstractByte BasicProvenance)} (h : ∀ Z, HeapIn X Z → ∃ v, TypedAt Z ty v bs) :
    ∃ v, TypedH X ty v bs := by
  obtain ⟨v, hv⟩ := h X (.refl X)
  refine ⟨v, hv.decode, hv.encode, fun Z hZ => ?_, hv.abi, hv.retag⟩
  obtain ⟨v', hv'⟩ := h Z hZ
  obtain rfl : v' = v := by have := hv'.decode; rw [hv.decode] at this; injection this with this; injection this with this; exact this.symm
  simpa only [List.append_nil] using hv'.check []

theorem TypedH.at {X Z : List Allocation} {ty : Ty} {v : Val BasicMemory} {bs : List (AbstractByte BasicProvenance)} (h : TypedH X ty v bs)
    (hZ : HeapIn X Z) : TypedAt Z ty v bs :=
  ⟨h.decode, h.encode, fun L => h.check _ (hZ.trans (.append Z L)), h.abi, h.retag⟩

end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy childPtr encodeInt_u64)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev zstTy : Ty := .Tuple [] ⟨0, 1, none⟩ none
abbrev rawTy : Ty := .Ptr (.Raw .None)
abbrev ptrTy : Ty := .Tuple [(0, .Tuple [(0, rawTy)] ⟨8, 8, none⟩ none), (8, zstTy)] ⟨8, 8, none⟩ none
abbrev capTy : Ty := .Tuple [(0, .Int ⟨.Unsigned, 8⟩)] ⟨8, 8, none⟩ none
/-- `Vec<u8>` and `Rope` as the translation's types. -/
abbrev vecT : Ty := .Tuple [(0, .Tuple [(0, .Tuple [(8, ptrTy), (0, capTy), (16, zstTy)] ⟨16, 8, none⟩ none), (16, zstTy)] ⟨16, 8, none⟩ none), (16, .Int ⟨.Unsigned, 8⟩)] ⟨24, 8, none⟩ none
abbrev ropeTy : Ty := .Tuple [(24, optBoxTy 48 8), (32, optBoxTy 48 8), (0, vecT), (40, .Int ⟨.Unsigned, 8⟩)] ⟨48, 8, none⟩ none

def rawVal : Option (Nat × Int) → Val BasicMemory
  | none => .Ptr ⟨⟨1, none⟩, none⟩
  | some (k, a) => .Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩
def vecVal (cap : Int) (pv : Option (Nat × Int)) (n : Int) : Val BasicMemory :=
  .Tuple [.Tuple [.Tuple [.Tuple [.Tuple [rawVal pv], .Tuple []], .Tuple [.Int cap], .Tuple []], .Tuple []], .Int n]
def ropeVal (cap : Int) (pv : Option (Nat × Int)) (n : Int) (pl pr : Option (Nat × Int)) (w : Int) : Val BasicMemory :=
  .Tuple [Entry.optBoxVal (childPtr pl), Entry.optBoxVal (childPtr pr), vecVal cap pv n, .Int w]

/-- A `Vec<u8>` is valid in every memory: its pointer is raw. -/
theorem vec_typed {cap n : Int} {pv : Option (Nat × Int)} (h : VecOk cap pv n) : TypedBytes vecT (vecVal cap pv n) (vecHdr cap (vecPtr 1 pv) n) := by
  obtain ⟨c0, c1, a0, a1, n0, n1⟩ := h
  have h1 : cap < U64_MOD := by omega
  have h2 : n < U64_MOD := by omega
  unfold vecVal vecHdr
  rcases pv with _ | ⟨k, a⟩
  all_goals simp only [vecAddr] at a0 a1
  all_goals simp only [rawVal, vecPtr]
  all_goals minirust_typed_bytes

theorem rope_typed {cap n : Int} {pv pl pr : Option (Nat × Int)} {w : Nat} {A : List Allocation} (h : VecOk cap pv n) (hl : BoxTarget 48 A pl) (hr : BoxTarget 48 A pr)
    (hw : (w : Int) < U64_MOD) : TypedAt A ropeTy (ropeVal cap pv n pl pr w) (nodeB cap pv n pl pr w) := by
  have tl := TypedAt.optBox (by decide) hl
  have tr := TypedAt.optBox (by decide) hr
  have tv := (vec_typed h).at A
  have tw := TypedAt.int A (it := ⟨.Unsigned, 8⟩) (encodeInt_u64 (x := w) (by omega) hw) (by decide)
  have e : (vecHdr cap (vecPtr 1 pv) n).length = 24 := by rw [vecHdr_length, vecPtr_length]
  have e1 : ∀ m, (vecHdr cap (vecPtr 1 pv) n).drop (m + 24) = [] := fun m => List.drop_eq_nil_of_le (by omega)
  have e2 : ∀ x : Int, (u64Bytes x).toList.length = 8 := fun x => by simp [u64Bytes_size]
  refine TypedAt.tuple (by rw [nodeB_length]; rfl) ?_ ?_
  · unfold nodeB
    refine FieldsAt.cons tl rfl ?_ ?_ (FieldsAt.cons tr rfl ?_ ?_ (FieldsAt.cons tv rfl ?_ ?_ (FieldsAt.cons tw rfl ?_ ?_ trivial)))
    all_goals simp [e, e1, e2, optPtrBytes_length, List.drop_append, List.take_append, drop_optPtrBytes]
    all_goals rw [show Size.alignTo 24 8 = 24 from by decide]
    all_goals simp [List.take_of_length_le (Nat.le_of_eq e)]
  · intro i hi hf
    rw [nodeB_length] at hi
    exfalso
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false,
      show (optBoxTy 48 8).sizeN = 8 from rfl, show vecT.sizeN = 24 from rfl, show (Ty.Int ⟨.Unsigned, 8⟩).sizeN = 8 from rfl] at hf
    omega

theorem seq_byte_ids {A : List Allocation} : ∀ {v : List Int} {ids : List Nat} {b : Bytes}, Rep.seq 1 byteR A v ids b → ids = []
  | [], _, _, h => h.1
  | _ :: _, _, _, ⟨_, i, j, e, h1, h2⟩ => by rw [e, seq_byte_ids h2, show i = [] from h1.1]; rfl

/-- Every allocation of a rope is on the heap. -/
theorem vecR_heap {v : List Int} {A : List Allocation} {ids : List Nat} {b : Bytes} (h : vecR v A ids b) : ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap := by
  rcases h with ⟨-, rfl, -⟩ | ⟨cap, kb, ab, d, ids', -, -, -, rfl, -, h1, -, -, -, -, h2⟩
  · simp
  · rw [seq_byte_ids h2]
    intro i hi
    rw [List.mem_singleton] at hi; subst hi
    exact ⟨_, h1, rfl⟩

theorem optR_heap {A : List Allocation} : ∀ {t : T} {ids : List Nat} {b : Bytes}, optR t A ids b → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap
  | .nil, ids, _, h => by rw [h.1]; simp
  | .node l r v w, ids, b, h => by
    obtain ⟨k, a, d, ids', rfl, -, h3, -, -, h4⟩ := optR_node.mp h
    obtain ⟨_, _, _, il, ir, iv, -, rfl, h5, h6, h7⟩ := ropeR_node.mp h4
    intro i hi
    simp only [List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi | hi
    · exact ⟨_, h3, rfl⟩
    · exact optR_heap h5 i hi
    · exact optR_heap h6 i hi
    · exact vecR_heap h7 i hi

theorem ropeR_heap {A : List Allocation} {t : T} {ids : List Nat} {b : Bytes} (h : ropeR t A ids b) : ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap := by
  cases t with
  | nil => exact h.elim
  | node l r v w =>
    obtain ⟨_, _, _, il, ir, iv, -, rfl, h5, h6, h7⟩ := ropeR_node.mp h
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with hi | hi | hi
    · exact optR_heap h5 i hi
    · exact optR_heap h6 i hi
    · exact vecR_heap h7 i hi

/-- **The bytes of a rope are a valid `Rope`** as long as the heap is the same. -/
theorem ropeR_typed {X : List Allocation} {t : T} {ids : List Nat} {b : Bytes} (h : ropeR t X ids b) (hO : Ok t) : ∃ v, TypedH X ropeTy v b := by
  refine TypedH.of_at fun Z hZ => ?_
  have h' : ropeR t Z ids b := (ropeR_good t).local_ _ _ _ _ (fun i hi => by
    obtain ⟨a, h1, h2⟩ := ropeR_heap h i hi
    rw [h1]; exact hZ i a h2 h1) h
  cases t with
  | nil => exact h.elim
  | node l r v w =>
    obtain ⟨cap, pv, pl, pr, -, -, -, rfl, h1, h2, h3, -⟩ := rope_bytes h'
    have := hO.weight; have := hO.2
    exact ⟨_, rope_typed h1 h2 h3 (by omega)⟩

end MiniRust.VGTest.SB0002
end

section
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV GoodV)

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
    · simp only [hm, if_true, Option.map_some, Option.some.injEq] at ha; subst ha; exact ⟨h2, fun _ => rfl⟩
    · simp only [hm, if_false, Option.map_some, Option.some.injEq] at ha; subst ha; exact ⟨h2, fun h => absurd h hm⟩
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

end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- A fact about the numbers of a layout. -/
local macro "num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

/-- The drop glue of the program for ropes: `nD` for a `Rope`, `nO` for an `Option<Box<Rope>>`, `nB` for a `Box<Rope>`, `nV` for a `Vec<u8>`. -/
structure RopeGlue (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (nD nO nB nV : FnName) : Prop where
  vec : ∀ v : List Int, DropsV o prog gp fp vp nV 24 (vecR v)
  opt : ∀ t : T, DropsV o prog gp fp vp nO 8 (optR t)
  rope : ∀ t : T, DropsV o prog gp fp vp nD 48 (ropeR t)
  box : ∀ t : T, t.isNil = false → DropsV o prog gp fp vp nB 8 (optR t)

end MiniRust.VGTest.SB0002
end

section
namespace MiniRust
open MiniRust.Entry (RepV LocalV GoodV)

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

/-- `SameHeap` of two memories of known shape: the same segments, stack allocations changed or added. -/
macro "same_heap" : tactic => `(tactic| (
  repeat first
    | exact SameHeap.refl _
    | (apply SameHeap.app)
    | (refine SameHeap.cons rfl rfl ?_)
    | (refine SameHeap.nil_cons rfl ?_)
    | (refine SameHeap.nil_app (by assumption) ?_)))

end MiniRust
end

namespace MiniRust.VGTest.SB0002
open MiniRust
set_option maxRecDepth 100000

/-- The 48 bytes of a rope, one by one. -/
theorem bytes48 {b : Bytes} (h : b.length = 48) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47, b = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: b40 :: b41 :: b42 :: b43 :: b44 :: b45 :: b46 :: b47 :: [] := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: b40 :: b41 :: b42 :: b43 :: b44 :: b45 :: b46 :: b47 :: [], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, rfl⟩



/-! ## Bytes -/

/-- The byte of a `u8`. -/
abbrev u8B (x : Int) : Bytes := [.Init (UInt8.ofNat x.toNat) none]

theorem encodeInt_u8 {x : Int} (h0 : 0 ≤ x) (h1 : x < 256) : encodeInt (P := BasicProvenance) ⟨.Unsigned, 1⟩ x = .ok (u8B x) := by
  have hb : Int.inBounds x Signedness.Unsigned 1 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have hm' : (x % 256).toNat = x.toNat := by rw [Int.emod_eq_of_lt h0 (by omega)]
  simp [encodeInt, Endianness.encode, T, x86_64, hb, unwrapOr, Size.bits, List.range_succ]
  rw [hm', UInt8.ofNat_mod256]
  rfl

theorem encodeInt_u8_inv {x : Int} {bs : Bytes} (h : encodeInt (P := BasicProvenance) ⟨.Unsigned, 1⟩ x = .ok bs) : 0 ≤ x ∧ x < 256 := by
  have key : Int.inBounds x Signedness.Unsigned 1 = true → 0 ≤ x ∧ x < 256 := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]
    simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    have := of_decide_eq_true h1; have := of_decide_eq_true h2
    omega
  cases hb : Int.inBounds x Signedness.Unsigned 1
  · simp [encodeInt, Endianness.encode, hb, unwrapOr, specPanic] at h
  · exact key hb

/-- The bytes of a `Vec<u8>`'s elements: one byte each. -/
theorem seq_byte {A : List Allocation} : ∀ {v : List Int} {ids : List Nat} {b : Bytes},
    Rep.seq 1 byteR A v ids b ↔ ids = [] ∧ b = v.flatMap u8B ∧ ∀ x ∈ v, 0 ≤ x ∧ x < 256
  | [], ids, b => by simp [Rep.seq]
  | x :: v, ids, b => by
    simp only [Rep.seq, seq_byte (v := v)]
    constructor
    · rintro ⟨hl, i, j, rfl, ⟨rfl, h1⟩, rfl, h2, h3⟩
      have h4 := encodeInt_u8_inv h1
      rw [encodeInt_u8 h4.1 h4.2] at h1
      injection h1 with h1
      refine ⟨rfl, ?_, by simpa using ⟨h4, h3⟩⟩
      rw [List.flatMap_cons, h1, ← h2, List.take_append_drop]
    · rintro ⟨rfl, rfl, h⟩
      have h4 := h x (by simp)
      refine ⟨by simp, [], [], rfl, ⟨rfl, ?_⟩, rfl, ?_, fun y hy => h y (by simp [hy])⟩
      · show encodeInt (P := BasicProvenance) ⟨.Unsigned, 1⟩ x = .ok _
        rw [encodeInt_u8 h4.1 h4.2]; simp
      · simp

theorem bytes_length (v : List Int) : (v.flatMap u8B).length = v.length := by
  induction v with
  | nil => rfl
  | cons x v ih => simp

theorem bytes_drop (v : List Int) (k : Nat) : (v.flatMap u8B).drop k = (v.drop k).flatMap u8B := by
  induction v generalizing k with
  | nil => simp
  | cons x v ih => cases k with
    | zero => rfl
    | succ k => simpa using ih k

theorem bytes_take (v : List Int) (k : Nat) : (v.flatMap u8B).take k = (v.take k).flatMap u8B := by
  induction v generalizing k with
  | nil => simp
  | cons x v ih => cases k with
    | zero => rfl
    | succ k => simpa using ih k

end MiniRust.VGTest.SB0002
