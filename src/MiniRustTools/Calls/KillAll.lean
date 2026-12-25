import MiniRustEntry.Layout.ListTree

/-!
# Allocations that a callee freed

`killAll allocs ids`: `allocs` with the nodes `ids` of a structure dead, read through appended locals.
-/

namespace MiniRust

/-- `allocs` with the allocations `ids` dead, the last one first (the order in which a list's
drop frees its nodes). -/
def killAll (allocs : List Allocation) : List Nat → List Allocation
  | [] => allocs
  | k :: ks => (killAll allocs ks).modify k (fun a => { a with live := false })

@[simp] theorem killAll_nil (allocs : List Allocation) : killAll allocs [] = allocs := rfl

@[simp, minirust_simps, minirust_length] theorem length_killAll (allocs : List Allocation) (ids : List Nat) :
    (killAll allocs ids).length = allocs.length := by
  induction ids with
  | nil => rfl
  | cons k ks ih => simp [killAll, ih]

theorem killAll_getElem?_of_not_mem {allocs : List Allocation} {ids : List Nat} {k : Nat}
    (h : k ∉ ids) : (killAll allocs ids)[k]? = allocs[k]? := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h
    simp [killAll, Ne.symm h.1, ih h.2]

theorem killAll_append {l₁ : List Allocation} (l₂ : List Allocation) {ids : List Nat}
    (h : ∀ k ∈ ids, k < l₁.length) : killAll (l₁ ++ l₂) ids = killAll l₁ ids ++ l₂ := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [killAll, ih h.2]
    apply List.ext_getElem?; intro i
    rw [List.getElem?_modify]
    by_cases hi : j = i
    · subst hi
      rw [List.getElem?_append_left (by simp [h.1]), List.getElem?_append_left (by simp [h.1]),
        List.getElem?_modify]
    · simp only [hi, ite_false]
      by_cases hl : i < (killAll l₁ js).length
      · rw [List.getElem?_append_left hl, List.getElem?_append_left (by simpa using hl),
          List.getElem?_modify]; simp [hi]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp at hl ⊢; omega)]
        simp

theorem List.modify_of_getElem? {α} {l : List α} {k : Nat} {a : α} (f : α → α)
    (h : l[k]? = some a) : l.modify k f = l.set k (f a) := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_modify, List.getElem?_set]
  by_cases hi : k = i
  · subst hi; obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h; simp [hk, hv]
  · simp [hi]

/-- The ids of a list's nodes are allocations. -/
theorem ListAt.lt {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat},
      ListAt allocs p xs ids → ∀ k ∈ ids, k < allocs.length
  | none, [], [], _ => by simp
  | some (k, a), x :: xs, k' :: ks, ⟨hk, nx, hn, _, _, hr⟩ => by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · subst hk; exact (List.getElem?_eq_some_iff.mp hn).1
    · exact ListAt.lt hr j hj
  | none, _ :: _, _, h => h.elim
  | none, [], _ :: _, h => h.elim
  | some _, [], _, h => h.elim
  | some _, _ :: _, [], h => h.elim

theorem killAll_getElem?_some {allocs : List Allocation} {ids : List Nat} {k : Nat}
    {a : Allocation} (hk : k ∉ ids) (h : allocs[k]? = some a) : (killAll allocs ids)[k]? = some a := by
  rw [killAll_getElem?_of_not_mem hk]; exact h

/-- `killAll` pointwise: an allocation in `ids` is dead, the others unchanged. -/
theorem killAll_getElem? (allocs : List Allocation) (ids : List Nat) (i : Nat) :
    (killAll allocs ids)[i]? =
      allocs[i]?.map (fun a => if i ∈ ids then { a with live := false } else a) := by
  induction ids with
  | nil => simp
  | cons j js ih =>
    rw [killAll, List.getElem?_modify, ih]
    cases allocs[i]? with
    | none => rfl
    | some a =>
      by_cases hij : j = i
      · subst hij; by_cases hm : j ∈ js <;> simp [hm]
      · simp [hij, Ne.symm hij]

/-- Killing `l₁ ++ l₂` is killing `l₁`, then `l₂` (marking dead commutes). -/
theorem killAll_append_ids (allocs : List Allocation) (l₁ l₂ : List Nat) :
    killAll allocs (l₁ ++ l₂) = killAll (killAll allocs l₁) l₂ := by
  apply List.ext_getElem?; intro i
  simp only [killAll_getElem?, Option.map_map, List.mem_append]
  cases allocs[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    by_cases h1 : i ∈ l₁ <;> by_cases h2 : i ∈ l₂ <;> simp [h1, h2]

end MiniRust
