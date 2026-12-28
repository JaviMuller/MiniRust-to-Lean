import Problems.AV0060.Spec

/-! Segment trees as a type of their own (a node has both halves or none), and what `modify` computes on them. -/

namespace MiniRust.VGTest.AV0060
open Problems.AV0060

inductive ST where
  | leaf (v lo hi : Int)
  | node (v lo hi : Int) (l r : ST)

namespace ST

def v : ST → Int | leaf v _ _ => v | node v _ _ _ _ => v
def lo : ST → Int | leaf _ l _ => l | node _ l _ _ _ => l
def hi : ST → Int | leaf _ _ h => h | node _ _ h _ _ => h

def toNode : ST → Node
  | leaf v lo hi => .mk v lo hi none none
  | node v lo hi l r => .mk v lo hi (some l.toNode) (some r.toNode)

@[simp] theorem toNode_val (t : ST) : t.toNode.val = t.v := by cases t <;> rfl
@[simp] theorem toNode_low (t : ST) : t.toNode.low = t.lo := by cases t <;> rfl
@[simp] theorem toNode_high (t : ST) : t.toNode.high = t.hi := by cases t <;> rfl

def Seg : ST → Prop
  | leaf v lo hi => 0 ≤ lo ∧ 0 ≤ v ∧ hi = lo + 1
  | node v lo hi l r => 0 ≤ lo ∧ lo < hi ∧ 0 ≤ v ∧ l.lo = lo ∧ l.hi = (lo + hi) / 2 ∧ r.lo = (lo + hi) / 2 ∧ r.hi = hi ∧
      l.Seg ∧ r.Seg ∧ v = max l.v r.v

theorem Seg.lt : ∀ {t : ST}, t.Seg → 0 ≤ t.lo ∧ t.lo < t.hi ∧ 0 ≤ t.v
  | leaf _ _ _, ⟨h1, h2, h3⟩ => ⟨h1, by simp only [lo, hi]; omega, h2⟩
  | node _ _ _ _ _, ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

theorem seg_toNode : ∀ {t : ST}, t.Seg → is_segment_tree t.toNode
  | leaf v lo hi, ⟨h1, h2, h3⟩ => by
    rw [is_segment_tree]; simp only [toNode, Node.low, Node.high, Node.val, Node.left, Node.right]
    exact ⟨h1, by omega, h2, h3⟩
  | node v lo hi l r, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => by
    rw [is_segment_tree]; simp only [toNode, Node.low, Node.high, Node.val, Node.left, Node.right]
    refine ⟨h1, h2, h3, ?_⟩
    exact ⟨(toNode_low l).trans h4, (toNode_high l).trans h5, (toNode_low r).trans h6, (toNode_high r).trans h7, seg_toNode h8, seg_toNode h9,
      h10.trans (by rw [← toNode_val l, ← toNode_val r]; rfl)⟩

theorem ofNode : ∀ (n : Node), is_segment_tree n → ∃ t : ST, t.toNode = n ∧ t.Seg
  | .mk v lo hi none none, h => by
    rw [is_segment_tree] at h; simp only [Node.low, Node.high, Node.val, Node.left, Node.right] at h
    exact ⟨leaf v lo hi, rfl, h.1, h.2.2.1, h.2.2.2⟩
  | .mk v lo hi (some l) none, h => by
    rw [is_segment_tree] at h; simp only [Node.low, Node.high, Node.val, Node.left, Node.right] at h
    exact h.2.2.2.elim
  | .mk v lo hi none (some r), h => by
    rw [is_segment_tree] at h; simp only [Node.low, Node.high, Node.val, Node.left, Node.right] at h
    exact h.2.2.2.elim
  | .mk v lo hi (some l) (some r), h => by
    rw [is_segment_tree] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    obtain ⟨tl, rfl, hl⟩ := ofNode l h8
    obtain ⟨tr, rfl, hr⟩ := ofNode r h9
    simp only [toNode_low, toNode_high, toNode_val] at h4 h5 h6 h7 h10
    exact ⟨node v lo hi tl tr, rfl, h1, h2, h3, h4, h5, h6, h7, hl, hr, h10⟩
termination_by n => sizeOf n
decreasing_by all_goals (simp_wf; omega)

/-- The value at position `k`. -/
def at_ : ST → Int → Int
  | leaf v _ _, _ => v
  | node _ _ _ l r, k => if k < l.hi then l.at_ k else r.at_ k

theorem view_toNode : ∀ {t : ST}, t.Seg → ∀ k, t.lo ≤ k → k < t.hi → view t.toNode k = some (t.at_ k)
  | leaf v lo hi, _, k, h1, h2 => by
    rw [view, ite_eq_right (by simp only [toNode_low, toNode_high]; omega)]
    rfl
  | node v lo hi l r, ⟨_, _, _, h4, h5, h6, h7, h8, h9, _⟩, k, h1, h2 => by
    rw [view, ite_eq_right (by simp only [toNode_low, toNode_high]; omega)]
    simp only [ST.lo, ST.hi] at h1 h2
    show (if k < l.toNode.high then view l.toNode k else view r.toNode k) = some (if k < l.hi then l.at_ k else r.at_ k)
    rw [toNode_high]
    split
    · exact view_toNode h8 k (by omega) (by omega)
    · exact view_toNode h9 k (by omega) (by omega)

theorem tree_view_toNode {t : ST} (h : t.Seg) (k : Int) (h1 : t.lo ≤ k) (h2 : k < t.hi) : tree_view_at t.toNode k = t.at_ k := by
  rw [tree_view_at, view_toNode h k h1 h2]

/-- What `modify` returns. -/
def mod (i x : Int) : ST → ST
  | leaf _ lo hi => leaf x lo hi
  | node _ lo hi l r =>
    if i < l.hi then node (max (l.mod i x).v r.v) lo hi (l.mod i x) r else node (max l.v (r.mod i x).v) lo hi l (r.mod i x)

theorem mod_lohi (i x : Int) (t : ST) : (t.mod i x).lo = t.lo ∧ (t.mod i x).hi = t.hi := by
  cases t with
  | leaf => exact ⟨rfl, rfl⟩
  | node => rw [mod]; split <;> exact ⟨rfl, rfl⟩

theorem mod_seg {i x : Int} (hx : 0 ≤ x) : ∀ {t : ST}, t.Seg → (t.mod i x).Seg
  | leaf _ _ _, ⟨h1, _, h3⟩ => ⟨h1, hx, h3⟩
  | node v lo hi l r, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => by
    have hl := mod_lohi i x l
    have hr := mod_lohi i x r
    have ql := mod_seg (i := i) hx h8
    have qr := mod_seg (i := i) hx h9
    rw [mod]; split
    · exact ⟨h1, h2, le_trans h9.lt.2.2 (le_max_right _ _), hl.1.trans h4, hl.2.trans h5, h6, h7, ql, h9, rfl⟩
    · exact ⟨h1, h2, le_trans h8.lt.2.2 (le_max_left _ _), h4, h5, hr.1.trans h6, hr.2.trans h7, h8, qr, rfl⟩

theorem mod_at {i x : Int} : ∀ {t : ST}, t.Seg → t.lo ≤ i → i < t.hi → ∀ k, t.lo ≤ k → k < t.hi →
    (t.mod i x).at_ k = if k = i then x else t.at_ k
  | leaf v lo hi, ⟨_, _, h3⟩, h1, h2, k, h4, h5 => by
    simp only [ST.lo, ST.hi] at h1 h2 h4 h5
    rw [ite_eq_left (by omega)]; rfl
  | node v lo hi l r, ⟨_, _, _, h4, h5, h6, h7, h8, h9, _⟩, h1, h2, k, g1, g2 => by
    simp only [ST.lo, ST.hi] at h1 h2 g1 g2
    rw [mod]
    by_cases hi : i < l.hi
    · rw [ite_eq_left hi]; simp only [at_, (mod_lohi i x l).2]
      by_cases hk : k < l.hi
      · rw [ite_eq_left hk, ite_eq_left hk]; exact mod_at h8 (by omega) hi k (by omega) hk
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right (by omega)]
    · rw [ite_eq_right hi]; simp only [at_]
      by_cases hk : k < l.hi
      · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_right (by omega)]
      · rw [ite_eq_right hk, ite_eq_right hk]; exact mod_at h9 (by omega) (by omega) k (by omega) (by omega)

/-- The postcondition. -/
theorem mod_post {i x : Int} {t : ST} (h : modify_precond t.toNode i x) (hs : t.Seg) : modify_postcond t.toNode i x (t.mod i x).toNode h := by
  obtain ⟨hx, -, h1, h2⟩ := h
  simp only [toNode_low, toNode_high] at h1 h2
  have hl := mod_lohi i x t
  refine ⟨seg_toNode (mod_seg hx hs), by simp [hl], by simp [hl], ?_⟩
  simp only [toNode_low, toNode_high]
  rintro k ⟨g1, g2⟩
  rw [tree_view_toNode (mod_seg hx hs) k (by rw [hl.1]; exact g1) (by rw [hl.2]; exact g2), tree_view_toNode hs k g1 g2,
    mod_at hs h1 h2 k g1 g2]
  split <;> simp_all

end ST
end MiniRust.VGTest.AV0060
