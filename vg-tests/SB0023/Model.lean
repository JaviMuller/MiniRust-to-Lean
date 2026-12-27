import SB0023.Tree

/-!
# SB-0023: the functions of the program on trees

`link`, `insTree`, `merge`, `getMinRest`, `itrev` and `delMin` are the Rust functions without memory. Each keeps the number of nodes, which
bounds every length and every capacity of a run. `Rk` (a tree has more nodes than its rank says) is what `link` needs for `rank + 1`.
-/

namespace MiniRust.VGTest.SB0023

def Tr.rank : Tr → Nat | .node r _ _ => r
def Tr.root : Tr → Int | .node _ x _ => x
/-- The children of a tree. -/
def Tr.kids : Tr → List Tr | .node _ _ ts => ts

mutual
/-- The number of nodes of a tree. -/
def Tr.nodes : Tr → Nat
  | .node _ _ ts => Tr.nodesL ts + 1
/-- The number of nodes of a forest. -/
def Tr.nodesL : List Tr → Nat
  | [] => 0
  | t :: ts => t.nodes + Tr.nodesL ts
end

theorem Tr.nodes_pos : ∀ t : Tr, 0 < t.nodes
  | .node _ _ _ => by rw [Tr.nodes]; omega

theorem Tr.nodes_kids : ∀ t : Tr, t.nodes = Tr.nodesL t.kids + 1
  | .node _ _ _ => by rw [Tr.nodes, Tr.kids]

theorem Tr.length_le_nodesL : ∀ ts : List Tr, ts.length ≤ Tr.nodesL ts
  | [] => Nat.zero_le _
  | t :: ts => by
    have := Tr.length_le_nodesL ts
    have := t.nodes_pos
    rw [List.length_cons, Tr.nodesL]
    omega

/-- A tree has more nodes than its rank says. -/
def Rk (t : Tr) : Prop := t.rank < t.nodes

/-- `link`. -/
def link : Tr → Tr → Tr
  | .node r x ts, .node r' x' ts' => if x ≤ x' then .node (r + 1) x (.node r' x' ts' :: ts) else .node (r + 1) x' (.node r x ts :: ts')

theorem link_rank : ∀ t u : Tr, (link t u).rank = t.rank + 1
  | .node _ _ _, .node _ _ _ => by rw [link]; split <;> rfl

theorem link_nodes : ∀ t u : Tr, (link t u).nodes = t.nodes + u.nodes
  | .node _ _ _, .node _ _ _ => by rw [link]; split <;> simp only [Tr.nodes, Tr.nodesL] <;> omega

theorem Rk.link {t u : Tr} (h : Rk t) : Rk (link t u) := by
  have := u.nodes_pos
  unfold Rk at h ⊢
  rw [link_rank, link_nodes]; omega

/-- `ins_tree`. -/
def insTree : Tr → List Tr → List Tr
  | t, [] => [t]
  | t, u :: ts => if t.rank < u.rank then t :: u :: ts else insTree (link t u) ts

theorem insTree_nodes : ∀ (ts : List Tr) (t : Tr), Tr.nodesL (insTree t ts) = t.nodes + Tr.nodesL ts
  | [], t => by simp only [insTree, Tr.nodesL]
  | u :: ts, t => by
    rw [insTree]
    split
    · simp only [Tr.nodesL]
    · rw [insTree_nodes ts, link_nodes, Tr.nodesL]; omega

theorem insTree_rk : ∀ (ts : List Tr) (t : Tr), Rk t → (∀ u ∈ ts, Rk u) → ∀ u ∈ insTree t ts, Rk u
  | [], t, h, _ => by simpa only [insTree, List.mem_singleton, forall_eq] using h
  | u :: ts, t, h, h' => by
    simp only [List.mem_cons, forall_eq_or_imp] at h'
    rw [insTree]
    split
    · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h, h'⟩
    · exact insTree_rk ts _ h.link h'.2

/-- `merge`. -/
def merge : List Tr → List Tr → List Tr
  | ts, [] => ts
  | [], u :: us => u :: us
  | t :: ts, u :: us =>
    if t.rank < u.rank then t :: merge ts (u :: us) else if u.rank < t.rank then u :: merge (t :: ts) us else insTree (link t u) (merge ts us)
termination_by ts us => ts.length + us.length

theorem merge_nil (ts : List Tr) : merge ts [] = ts := by rw [merge]
theorem nil_merge (us : List Tr) : merge [] us = us := by cases us <;> rw [merge]

/-- What holds of `merge` by its three recursive cases. -/
theorem merge_ind {P : List Tr → List Tr → List Tr → Prop} (h1 : ∀ ts, P ts [] ts) (h2 : ∀ us, P [] us us)
    (h3 : ∀ t ts u us m, t.rank < u.rank → P ts (u :: us) m → P (t :: ts) (u :: us) (t :: m))
    (h4 : ∀ t ts u us m, u.rank < t.rank → P (t :: ts) us m → P (t :: ts) (u :: us) (u :: m))
    (h5 : ∀ t ts u us m, t.rank = u.rank → P ts us m → P (t :: ts) (u :: us) (insTree (link t u) m)) : ∀ ts us, P ts us (merge ts us)
  | ts, [] => by rw [merge]; exact h1 ts
  | [], u :: us => by rw [merge]; exact h2 _
  | t :: ts, u :: us => by
    rw [merge]
    split
    · next h => exact h3 _ _ _ _ _ h (merge_ind h1 h2 h3 h4 h5 ts (u :: us))
    · split
      · next h => exact h4 _ _ _ _ _ h (merge_ind h1 h2 h3 h4 h5 (t :: ts) us)
      · next h h' => exact h5 _ _ _ _ _ (by omega) (merge_ind h1 h2 h3 h4 h5 ts us)
termination_by ts us => ts.length + us.length

theorem merge_nodes : ∀ ts us, Tr.nodesL (merge ts us) = Tr.nodesL ts + Tr.nodesL us := by
  refine merge_ind (P := fun ts us m => Tr.nodesL m = Tr.nodesL ts + Tr.nodesL us) ?_ ?_ ?_ ?_ ?_
  · intro ts; simp only [Tr.nodesL]; omega
  · intro us; simp only [Tr.nodesL]; omega
  · intro t ts u us m _ h; simp only [Tr.nodesL] at h ⊢; omega
  · intro t ts u us m _ h; simp only [Tr.nodesL] at h ⊢; omega
  · intro t ts u us m _ h; rw [insTree_nodes, link_nodes, h]; simp only [Tr.nodesL]; omega

theorem merge_rk : ∀ ts us, (∀ t ∈ ts, Rk t) → (∀ t ∈ us, Rk t) → ∀ t ∈ merge ts us, Rk t := by
  refine merge_ind (P := fun ts us m => (∀ t ∈ ts, Rk t) → (∀ t ∈ us, Rk t) → ∀ t ∈ m, Rk t) ?_ ?_ ?_ ?_ ?_
  · exact fun ts h _ => h
  · exact fun us _ h => h
  · intro t ts u us m _ ih h h'
    simp only [List.mem_cons, forall_eq_or_imp] at h h' ih ⊢
    exact ⟨h.1, ih h.2 h'⟩
  · intro t ts u us m _ ih h h'
    simp only [List.mem_cons, forall_eq_or_imp] at h h' ih ⊢
    exact ⟨h'.1, ih h h'.2⟩
  · intro t ts u us m _ ih h h'
    simp only [List.mem_cons, forall_eq_or_imp] at h h'
    exact insTree_rk _ _ h.1.link (ih h.2 h'.2)

/-- `get_min_rest`; on `[]`, where the Rust function panics, any value. -/
def getMinRest : List Tr → Tr × List Tr
  | [] => (.node 0 0 [], [])
  | [t] => (t, [])
  | t :: u :: ts => if t.root ≤ (getMinRest (u :: ts)).1.root then (t, u :: ts) else ((getMinRest (u :: ts)).1, t :: (getMinRest (u :: ts)).2)

theorem getMinRest_nodes : ∀ ts : List Tr, ts ≠ [] → (getMinRest ts).1.nodes + Tr.nodesL (getMinRest ts).2 = Tr.nodesL ts
  | [], h => absurd rfl h
  | [t], _ => rfl
  | t :: u :: ts, _ => by
    have := getMinRest_nodes (u :: ts) (by simp)
    rw [getMinRest]
    split
    · simp only [Tr.nodesL]
    · simp only [Tr.nodesL] at this ⊢; omega

/-- The rest is the forest without one tree. -/
theorem getMinRest_sub : ∀ ts : List Tr, ts ≠ [] → (getMinRest ts).1 ∈ ts ∧ (getMinRest ts).2.Sublist ts
  | [], h => absurd rfl h
  | [t], _ => ⟨by simp [getMinRest], by simp [getMinRest]⟩
  | t :: u :: ts, _ => by
    obtain ⟨h1, h2⟩ := getMinRest_sub (u :: ts) (by simp)
    rw [getMinRest]
    split
    · exact ⟨by simp, List.sublist_cons_self _ _⟩
    · exact ⟨List.mem_cons_of_mem _ h1, h2.cons_cons _⟩

/-- `itrev`. -/
def itrev : List Tr → List Tr → List Tr
  | [], ys => ys
  | x :: xs, ys => itrev xs (x :: ys)

theorem itrev_eq : ∀ xs ys : List Tr, itrev xs ys = xs.reverse ++ ys
  | [], _ => rfl
  | x :: xs, ys => by rw [itrev, itrev_eq xs]; simp

theorem itrev_nodes : ∀ xs ys : List Tr, Tr.nodesL (itrev xs ys) = Tr.nodesL xs + Tr.nodesL ys
  | [], _ => by simp only [itrev, Tr.nodesL]; omega
  | x :: xs, ys => by rw [itrev, itrev_nodes xs]; simp only [Tr.nodesL]; omega

/-- `del_min`. -/
def delMin (ts : List Tr) : List Tr := merge (itrev (getMinRest ts).1.kids []) (getMinRest ts).2

theorem delMin_nodes {ts : List Tr} (h : ts ≠ []) : Tr.nodesL (delMin ts) + 1 = Tr.nodesL ts := by
  have h1 := getMinRest_nodes ts h
  have h2 := (getMinRest ts).1.nodes_kids
  rw [delMin, merge_nodes, itrev_nodes]
  simp only [Tr.nodesL]; omega

end MiniRust.VGTest.SB0023
