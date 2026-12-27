import Problems.SB0023.Spec
import SB0023.Model

/-!
# SB-0023: the functions on trees meet the specification

`un` is a tree as the specification's; the facts about its `btree`, `heap`, `mset_tree` are stated for the proof's trees. `delMin_ok` is the
postcondition of `del_min`.
-/

namespace MiniRust.VGTest.SB0023
open Problems.SB0023 (Tree)

mutual
/-- The specification's tree. -/
def un : Tr → Tree
  | .node r x ts => .Node r x (uns ts)
def uns : List Tr → List Tree
  | [] => []
  | t :: ts => un t :: uns ts
end

mutual
/-- The proof's tree. -/
def ofTree : Tree → Tr
  | .Node r x ts => .node r x (ofTrees ts)
def ofTrees : List Tree → List Tr
  | [] => []
  | t :: ts => ofTree t :: ofTrees ts
end

mutual
theorem un_of : ∀ t : Tree, un (ofTree t) = t
  | .Node r x ts => by rw [ofTree, un, uns_of ts]
theorem uns_of : ∀ ts : List Tree, uns (ofTrees ts) = ts
  | [] => rfl
  | t :: ts => by rw [ofTrees, uns, un_of t, uns_of ts]
end

theorem uns_eq : ∀ ts : List Tr, uns ts = ts.map un
  | [] => rfl
  | t :: ts => by rw [uns, uns_eq ts]; rfl

theorem un_rank : ∀ t : Tr, (un t).rank = t.rank
  | .node _ _ _ => by rw [un]; rfl
theorem un_root : ∀ t : Tr, (un t).root = t.root
  | .node _ _ _ => by rw [un]; rfl
theorem uns_rank (ts : List Tr) : (uns ts).map Tree.rank = ts.map Tr.rank := by
  rw [uns_eq, List.map_map]; exact List.map_congr_left fun t _ => un_rank t

/-- The elements of a tree and of a forest. -/
def ms (t : Tr) : Multiset Int := Problems.SB0023.mset_tree (un t)
def msL (ts : List Tr) : Multiset Int := Problems.SB0023.mset_forest (uns ts)

@[simp] theorem msL_nil : msL [] = 0 := rfl
@[simp] theorem msL_cons (t : Tr) (ts : List Tr) : msL (t :: ts) = ms t + msL ts := by
  simp [msL, ms, uns, Problems.SB0023.mset_forest]
@[simp] theorem ms_node (r : Nat) (x : Int) (ts : List Tr) : ms (.node r x ts) = {x} + msL ts := by
  rw [ms, un, Problems.SB0023.mset_tree, msL, Problems.SB0023.mset_forest]
  congr 2
  exact List.attach_map_val (l := uns ts) (f := Problems.SB0023.mset_tree) ▸ rfl

/-- The specification's `btree` and `heap`. -/
def bt (t : Tr) : Prop := Problems.SB0023.btree (un t)
def hp (t : Tr) : Prop := Problems.SB0023.heap (un t)

theorem bt_node {r : Nat} {x : Int} {ts : List Tr} : bt (.node r x ts) ↔ (∀ t ∈ ts, bt t) ∧ ts.map Tr.rank = (List.range r).reverse := by
  rw [bt, un, Problems.SB0023.btree, uns_rank]
  refine and_congr_left fun _ => ?_
  rw [uns_eq]
  simp [bt]

theorem hp_node {r : Nat} {x : Int} {ts : List Tr} : hp (.node r x ts) ↔ ∀ t ∈ ts, hp t ∧ x ≤ t.root := by
  rw [hp, un, Problems.SB0023.heap, uns_eq]
  simp [hp, un_root]

/-- `bheap` and `invar`. -/
def bh (t : Tr) : Prop := bt t ∧ hp t
def inv (ts : List Tr) : Prop := (∀ t ∈ ts, bh t) ∧ (ts.map Tr.rank).Pairwise (· < ·)

theorem inv_iff (ts : List Tr) : Problems.SB0023.invar (uns ts) ↔ inv ts := by
  rw [Problems.SB0023.invar, inv, uns_rank, uns_eq]
  refine and_congr_left fun _ => ?_
  simp [bh, bt, hp, Problems.SB0023.bheap]

theorem inv_cons {t : Tr} {ts : List Tr} : inv (t :: ts) ↔ bh t ∧ (∀ u ∈ ts, t.rank < u.rank) ∧ inv ts := by
  simp only [inv, List.mem_cons, forall_eq_or_imp, List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  tauto

/-- A binomial tree has more nodes than its rank says: it has `rank` children. -/
theorem bt.rk : ∀ {t : Tr}, bt t → Rk t
  | .node r x ts, h => by
    have h1 := congrArg List.length (bt_node.mp h).2
    have := Tr.length_le_nodesL ts
    simp at h1
    rw [Rk, Tr.rank, Tr.nodes]; omega

theorem ms_link : ∀ t u : Tr, ms (link t u) = ms t + ms u
  | .node r x ts, .node r' x' ts' => by
    rw [link]; split <;> simp only [ms_node, msL_cons] <;> ac_rfl

theorem bh.link : ∀ {t u : Tr}, bh t → bh u → t.rank = u.rank → bh (link t u)
  | .node r x ts, .node r' x' ts', ⟨h1, h2⟩, ⟨h3, h4⟩, h => by
    simp only [Tr.rank] at h
    subst h
    obtain ⟨a1, a2⟩ := bt_node.mp h1
    obtain ⟨b1, b2⟩ := bt_node.mp h3
    have c1 := hp_node.mp h2
    have c2 := hp_node.mp h4
    rw [SB0023.link]
    split
    · refine ⟨bt_node.mpr ⟨?_, ?_⟩, hp_node.mpr ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h3, a1⟩
      · rw [List.map_cons, a2, List.range_succ, List.reverse_append]; rfl
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨h4, by assumption⟩, c1⟩
    · refine ⟨bt_node.mpr ⟨?_, ?_⟩, hp_node.mpr ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h1, b1⟩
      · rw [List.map_cons, b2, List.range_succ, List.reverse_append]; rfl
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨h2, by simp only [Tr.root]; omega⟩, c2⟩

theorem insTree_ok : ∀ (ts : List Tr) (t : Tr), inv ts → bh t → (∀ u ∈ ts, t.rank ≤ u.rank) →
    inv (insTree t ts) ∧ (∀ u ∈ insTree t ts, t.rank ≤ u.rank) ∧ msL (insTree t ts) = ms t + msL ts
  | [], t, _, ht, _ => by
    rw [insTree]
    exact ⟨inv_cons.mpr ⟨ht, by simp, by simp [inv]⟩, by simp, by simp⟩
  | u :: ts, t, h, ht, hr => by
    obtain ⟨h1, h2, h3⟩ := inv_cons.mp h
    simp only [List.mem_cons, forall_eq_or_imp] at hr
    rw [insTree]
    split
    · next hl =>
      refine ⟨inv_cons.mpr ⟨ht, ?_, h⟩, ?_, by simp⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hl, fun v hv => lt_trans hl (h2 v hv)⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨le_refl _, hr⟩
    · next hl =>
      have e : t.rank = u.rank := by omega
      obtain ⟨g1, g2, g3⟩ := insTree_ok ts (link t u) h3 (ht.link h1 e) (fun v hv => by rw [link_rank, e]; exact h2 v hv)
      refine ⟨g1, fun v hv => ?_, ?_⟩
      · have := g2 v hv; rw [link_rank] at this; omega
      · rw [g3, ms_link, msL_cons]; ac_rfl

theorem merge_ok : ∀ ts us : List Tr, inv ts → inv us → inv (merge ts us) ∧
    (∀ k, (∀ t ∈ ts, k ≤ t.rank) → (∀ t ∈ us, k ≤ t.rank) → ∀ t ∈ merge ts us, k ≤ t.rank) ∧ msL (merge ts us) = msL ts + msL us := by
  refine merge_ind (P := fun ts us m => inv ts → inv us → inv m ∧
    (∀ k, (∀ t ∈ ts, k ≤ t.rank) → (∀ t ∈ us, k ≤ t.rank) → ∀ t ∈ m, k ≤ t.rank) ∧ msL m = msL ts + msL us) ?_ ?_ ?_ ?_ ?_
  · exact fun ts h _ => ⟨h, fun k h _ => h, by simp⟩
  · exact fun us _ h => ⟨h, fun k _ h => h, by simp⟩
  · intro t ts u us m hl ih h h'
    obtain ⟨a1, a2, a3⟩ := inv_cons.mp h
    obtain ⟨b1, b2, b3⟩ := inv_cons.mp h'
    obtain ⟨g1, g2, g3⟩ := ih a3 h'
    refine ⟨inv_cons.mpr ⟨a1, g2 (t.rank + 1) a2 ?_, g1⟩, fun k hk hk' => ?_, by simp only [msL_cons, g3]; ac_rfl⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, fun v hv => lt_trans hl (b2 v hv)⟩
    · simp only [List.mem_cons, forall_eq_or_imp] at hk ⊢
      exact ⟨hk.1, g2 k hk.2 hk'⟩
  · intro t ts u us m hl ih h h'
    obtain ⟨a1, a2, a3⟩ := inv_cons.mp h
    obtain ⟨b1, b2, b3⟩ := inv_cons.mp h'
    obtain ⟨g1, g2, g3⟩ := ih h b3
    refine ⟨inv_cons.mpr ⟨b1, g2 (u.rank + 1) ?_ b2, g1⟩, fun k hk hk' => ?_, by simp only [msL_cons, g3]; ac_rfl⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, fun v hv => lt_trans hl (a2 v hv)⟩
    · simp only [List.mem_cons, forall_eq_or_imp] at hk' ⊢
      exact ⟨hk'.1, g2 k hk hk'.2⟩
  · intro t ts u us m hl ih h h'
    obtain ⟨a1, a2, a3⟩ := inv_cons.mp h
    obtain ⟨b1, b2, b3⟩ := inv_cons.mp h'
    obtain ⟨g1, g2, g3⟩ := ih a3 b3
    obtain ⟨c1, c2, c3⟩ := insTree_ok m (link t u) g1 (a1.link b1 hl) (by
      rw [link_rank]; exact g2 _ a2 (by rw [hl]; exact b2))
    refine ⟨c1, fun k hk hk' v hv => ?_, by rw [c3, ms_link, g3]; simp only [msL_cons]; ac_rfl⟩
    have := c2 v hv
    rw [link_rank] at this
    have := hk t List.mem_cons_self
    omega

theorem root_le : ∀ {t : Tr}, hp t → ∀ y ∈ ms t, t.root ≤ y
  | .node r x ts, h, y, hy => by
    rw [ms_node, Multiset.mem_add, Multiset.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact le_refl _
    · exact kids_le ts (hp_node.mp h) y hy
where
  kids_le {x : Int} : ∀ ts : List Tr, (∀ t ∈ ts, hp t ∧ x ≤ t.root) → ∀ y ∈ msL ts, x ≤ y
    | [], _, y, hy => by simp at hy
    | t :: ts, h, y, hy => by
      simp only [List.mem_cons, forall_eq_or_imp] at h
      rw [msL_cons, Multiset.mem_add] at hy
      rcases hy with hy | hy
      · exact le_trans h.1.2 (root_le h.1.1 y hy)
      · exact kids_le ts h.2 y hy

theorem root_mem : ∀ t : Tr, t.root ∈ ms t
  | .node r x ts => by simp [Tr.root]

/-- `getMinRest` takes out a tree with the least root. -/
theorem getMinRest_ok : ∀ ts : List Tr, ts ≠ [] → Problems.SB0023.get_min (uns ts) = (getMinRest ts).1.root ∧ (∀ t ∈ ts, (getMinRest ts).1.root ≤ t.root) ∧
    msL ts = ms (getMinRest ts).1 + msL (getMinRest ts).2
  | [], h => absurd rfl h
  | [t], _ => by simp [getMinRest, uns, Problems.SB0023.get_min, un_root]
  | t :: u :: ts, _ => by
    obtain ⟨h1, h2, h3⟩ := getMinRest_ok (u :: ts) (by simp)
    have e : Problems.SB0023.get_min (uns (t :: u :: ts)) = min t.root (Problems.SB0023.get_min (uns (u :: ts))) := by
      simp only [uns]; rw [Problems.SB0023.get_min, un_root]; simp
    rw [e, h1, getMinRest]
    split
    · next hl =>
      refine ⟨min_eq_left hl, ?_, by rw [msL_cons]⟩
      rw [List.forall_mem_cons]
      exact ⟨le_refl _, fun v hv => le_trans hl (h2 v hv)⟩
    · next hl =>
      refine ⟨min_eq_right (by omega), ?_, by rw [msL_cons, h3]; simp only [msL_cons]; ac_rfl⟩
      rw [List.forall_mem_cons]
      exact ⟨by simp only; omega, h2⟩

theorem inv.sub {ts us : List Tr} (h : inv ts) (hs : us.Sublist ts) : inv us :=
  ⟨fun t ht => h.1 t (hs.subset ht), h.2.sublist (hs.map _)⟩

/-- The children of a binomial heap tree, reversed. -/
theorem inv_kids : ∀ {t : Tr}, bh t → inv (itrev t.kids [])
  | .node r x ts, ⟨h1, h2⟩ => by
    obtain ⟨a1, a2⟩ := bt_node.mp h1
    rw [itrev_eq, List.append_nil, Tr.kids]
    refine ⟨fun t ht => ⟨a1 t (List.mem_reverse.mp ht), (hp_node.mp h2 t (List.mem_reverse.mp ht)).1⟩, ?_⟩
    rw [List.map_reverse, a2, List.reverse_reverse]
    exact List.pairwise_lt_range

theorem msL_reverse (ts : List Tr) : msL ts.reverse = msL ts := by
  simp only [msL, uns_eq, Problems.SB0023.mset_forest, List.map_reverse, List.sum_reverse]

/-- **`del_min` on trees meets the specification.** -/
theorem delMin_ok {ts : List Tr} (h : Problems.SB0023.del_min_precond (uns ts)) : Problems.SB0023.del_min_postcond (uns ts) (uns (delMin ts)) h := by
  obtain ⟨⟨-, h1⟩, h2⟩ := id h
  have hi := (inv_iff ts).mp h1
  have hn : ts ≠ [] := by rintro rfl; exact h2 rfl
  obtain ⟨a1, a2, a3⟩ := getMinRest_ok ts hn
  obtain ⟨b1, b2⟩ := getMinRest_sub ts hn
  have hb := hi.1 _ b1
  obtain ⟨c1, -, c3⟩ := merge_ok _ _ (inv_kids hb) (hi.sub b2)
  have em : msL ts = msL (delMin ts) + {(getMinRest ts).1.root} := by
    rw [delMin, c3, a3, itrev_eq, List.append_nil, msL_reverse]
    rcases (getMinRest ts).1 with ⟨r, x, ks⟩
    simp only [ms_node, Tr.kids, Tr.root]; ac_rfl
  refine ⟨⟨?_, fun y hy => ?_⟩, (inv_iff _).mpr c1, ?_⟩
  · rw [a1]; change _ ∈ msL ts; rw [em]; simp
  · rw [a1]
    change y ∈ msL ts at hy
    have key : ∀ us : List Tr, (∀ t ∈ us, t ∈ ts) → y ∈ msL us → (getMinRest ts).1.root ≤ y := by
      intro us
      induction us with
      | nil => intro _ h; simp at h
      | cons t us ih =>
        intro hs h
        rw [msL_cons, Multiset.mem_add] at h
        rcases h with h | h
        · exact le_trans (a2 t (hs t List.mem_cons_self)) (root_le (hi.1 t (hs t List.mem_cons_self)).2 y h)
        · exact ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) h
    exact key ts (fun _ h => h) hy
  · rw [a1]; exact em

end MiniRust.VGTest.SB0023
