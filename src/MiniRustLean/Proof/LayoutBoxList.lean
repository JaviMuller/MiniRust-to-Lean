import MiniRustLean.Proof.EntryOwned

/-!
# Lists of boxes

`Rep.boxList`: an `Option<Box<node>>` that holds a list, for a `node` of `sz` bytes with its payload (`vsz` bytes) at `vo` and the next
node (`Option<Box<node>>`) at `no`. `boxList_cons_iff`, its frame (`boxList_good`), and for `struct { i64, next }` the same list as
`ListAt` (`boxList_listAt`).
-/

namespace MiniRust
open MiniRust.Entry

namespace Rep
variable {α : Type}

/-- **The list `xs` in a chain of boxes.** -/
def boxList (sz al vo vsz no : Nat) (r : Rep α) (A : List Allocation) : List α → List Nat → Bytes → Prop
  | [], ids, bs => ids = [] ∧ bs = optPtrBytes none
  | x :: xs, ids, bs => ∃ (k : Nat) (a : Int) (d : Bytes) (i₀ i₁ : List Nat), ids = k :: (i₀ ++ i₁) ∧ bs = ptrBytes k a ∧ A[k]? = some ⟨d.toArray, a, al, .Heap, true, ()⟩ ∧
      a % al = 0 ∧ 0 < a ∧ a + sz < 18446744073709551616 ∧ d.length = sz ∧ r A x i₀ ((d.drop vo).take vsz) ∧
      boxList sz al vo vsz no r A xs i₁ ((d.drop no).take 8)

variable {sz al vo vsz no : Nat} {r : Rep α}

theorem boxList_local (hr : r.Good) {A A' : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes}, (∀ k ∈ ids, A'[k]? = A[k]?) →
    boxList sz al vo vsz no r A xs ids bs → boxList sz al vo vsz no r A' xs ids bs
  | [], _, _, _, h => by simpa only [boxList] using h
  | x :: xs, _, _, hk, ⟨k, a, d, i₀, i₁, hi, h1, h2, h3, h4, h5, h6, h7, h8⟩ => by
    subst hi
    exact ⟨k, a, d, i₀, i₁, rfl, h1, by rw [hk k (by simp)]; exact h2, h3, h4, h5, h6, hr.local_ _ _ _ _ _ (fun j hj => hk j (by simp [hj])) h7,
      boxList_local hr (fun j hj => hk j (by simp [hj])) h8⟩

theorem boxList_bound (hr : r.Good) {A : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes}, boxList sz al vo vsz no r A xs ids bs →
    ∀ k ∈ ids, k < A.length
  | [], _, _, h, k, hk => by rw [(show _ = [] ∧ _ from h).1] at hk; simp at hk
  | x :: xs, _, _, ⟨k, a, d, i₀, i₁, rfl, _, h2, _, _, _, _, h7, h8⟩, j, hj => by
    simp only [List.mem_cons, List.mem_append] at hj
    rcases hj with rfl | hj | hj
    · exact (List.getElem?_eq_some_iff.mp h2).1
    · exact hr.bound _ _ _ _ h7 j hj
    · exact boxList_bound hr h8 j hj

/-- It reads only its footprint. -/
theorem boxList_good (hr : r.Good) : Good (boxList sz al vo vsz no r) := ⟨fun _ _ _ _ _ hk h => boxList_local hr hk h, fun _ _ _ _ h => boxList_bound hr h⟩

/-- **A list of `i64`s in nodes `struct { val, next }`** is `ListAt` from its head. -/
theorem boxList_listAt {A : List Allocation} : ∀ {xs : List Int} {ids : List Nat} {bs : Bytes},
    boxList 16 8 0 8 8 (Rep.int ⟨.Signed, 8⟩) A xs ids bs ↔ ∃ p, bs = optPtrBytes p ∧ ListAt A p xs ids
  | [], ids, bs => by
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨none, rfl, trivial⟩
    · rintro ⟨p, rfl, h⟩
      cases p with
      | none => exact ⟨(ListAt.nil_iff.mp h).2, rfl⟩
      | some p => cases ids <;> exact h.elim
  | x :: xs, ids, bs => by
    constructor
    · rintro ⟨k, a, d, i₀, i₁, rfl, rfl, h2, h3, h4, h5, h6, ⟨rfl, h7⟩, h8⟩
      obtain ⟨p, h9, h10⟩ := boxList_listAt.mp h8
      have hx := encodeInt_i64_inv h7
      have h7 := Except.ok.inj (h7.symm.trans (encodeInt_i64 hx))
      refine ⟨some (k, a), rfl, rfl, p, ?_, ⟨h3, h4, h5⟩, hx, h10⟩
      have e : d = listNode x p := by
        rw [listNode, ← h7, ← h9, List.drop_zero, List.take_of_length_le (l := d.drop 8) (by simp [h6]), List.take_append_drop]
      rw [← e]; exact h2
    · rintro ⟨p, rfl, h⟩
      cases p with
      | none => cases ids <;> exact h.elim
      | some p =>
        obtain ⟨k, a⟩ := p
        cases ids with
        | nil => exact h.elim
        | cons k' ks =>
          obtain ⟨rfl, nx, h2, ⟨h3, h4, h5⟩, hx, h8⟩ := h
          refine ⟨k', a, listNode x nx, [], ks, rfl, rfl, h2, h3, h4, h5, listNode_length x nx, ⟨rfl, ?_⟩, boxList_listAt.mpr ⟨nx, ?_, h8⟩⟩
          · exact encodeInt_i64 hx
          · exact (List.take_of_length_le (by simp [listNode_length])).trans rfl

end Rep

/-- The same list as the entry lemma's predicate for a chain of boxes: a node is its struct's two fields. -/
theorem boxList_evalR {α : Type} {r : Rep α} {sz al vo vsz no : Nat} {A : List Allocation} : ∀ {xs : List α} {ids : List Nat} {bs : Bytes},
    Rep.boxList sz al vo vsz no evalR A (xs.map fun x A => r A x) ids bs ↔ Rep.boxList sz al vo vsz no r A xs ids bs
  | [], _, _ => Iff.rfl
  | x :: xs, _, _ => by simp only [List.map_cons, Rep.boxList, boxList_evalR (xs := xs), evalR]

end MiniRust
