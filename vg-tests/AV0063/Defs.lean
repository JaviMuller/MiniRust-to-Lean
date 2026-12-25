import Problems.AV0063.Problem
import Problems.AV0063.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Library.Option.Box
import MiniRustLean.Library.Rc.WeakCounts
import MiniRustLean.Proof.LayoutBoxTree
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.Recursive
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab
import Mathlib.Tactic.Tauto

/-! AV-0063, first part: the algorithm on trees, the specification, trees in memory (`TreeAt`, `Moved`), the tactics for calls that rebuild a
tree (`tree_call`, `tree_go`, `tree_return`), and the statement of `splay`'s summary (`SplayAt`). -/

namespace MiniRust.VGTest.AV0063
open MiniRust MiniRust.Entry MiniRust.Library Problems.AV0063

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library RotR from "program.json" fn 11 uses OptBoxTake, OptBoxUnwrap leaving 16
minirust_generic_library RotL from "program.json" fn 14 uses OptBoxTake, OptBoxUnwrap leaving 16

theorem optPtrBytes_eight (p : Option (Nat × Int)) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, optPtrBytes p = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases p with _ | ⟨k, a⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- A live node in memory. -/
abbrev nodeA (v : Int) (l r : Option (Nat × Int)) (a : Int) : Allocation := ⟨(treeBytes v l r).toArray, a, 8, .Heap, true, ()⟩

/-! ## The algorithm on trees -/

/-- The right rotation at the root: the left child becomes the root (nothing happens without one). -/
def rotR : BinTree → BinTree
  | .node v (.node w a b) r => .node w a (.node v b r)
  | t => t

/-- The left rotation at the root. -/
def rotL : BinTree → BinTree
  | .node v l (.node w a b) => .node w (.node v l a) b
  | t => t

/-- What `splay` computes: `x`, or the last node of its search path, comes to the root. -/
def splay (x : Int) : BinTree → BinTree
  | .empty => .empty
  | .node v l r =>
    if v = x then .node v l r
    else if x < v then
      match l with
      | .empty => .node v .empty r
      | .node w a b =>
        if x < w then rotR (rotR (.node v (.node w (splay x a) b) r))
        else if w < x then rotR (.node v (rotL (.node w a (splay x b))) r)
        else rotR (.node v (.node w a b) r)
    else
      match r with
      | .empty => .node v l .empty
      | .node w a b =>
        if w < x then rotL (rotL (.node v l (.node w a (splay x b))))
        else if x < w then rotL (.node v l (rotR (.node w (splay x a) b)))
        else rotL (.node v l (.node w a b))

/-! ## The specification -/

/-- The specification's tree as the tree in memory, and back. -/
def toBin : SplayTree → BinTree
  | .empty => .empty
  | .node v l r => .node v (toBin l) (toBin r)

def ofBin : BinTree → SplayTree
  | .empty => .empty
  | .node v l r => .node v (ofBin l) (ofBin r)

theorem toBin_ofBin : ∀ b, toBin (ofBin b) = b
  | .empty => rfl
  | .node v l r => by simp only [toBin, ofBin, toBin_ofBin l, toBin_ofBin r]

theorem ofBin_toBin : ∀ t, ofBin (toBin t) = t
  | .empty => rfl
  | .node v l r => by simp only [toBin, ofBin, ofBin_toBin l, ofBin_toBin r]

/-- The values of a tree, and its order, by recursion on the tree in memory. -/
def Mem (y : Int) : BinTree → Prop
  | .empty => False
  | .node v l r => Mem y l ∨ Mem y r ∨ y = v

def Bst : BinTree → Prop
  | .empty => True
  | .node v l r => (∀ y, Mem y l → y < v) ∧ Bst l ∧ (∀ y, Mem y r → v < y) ∧ Bst r

def root : BinTree → Option Int
  | .empty => none
  | .node v _ _ => some v

theorem mem_view : ∀ (t : BinTree) (y : Int), y ∈ SplayTree.view (ofBin t) ↔ Mem y t
  | .empty, y => by simp [ofBin, SplayTree.view, Mem]
  | .node v l r, y => by simp [ofBin, SplayTree.view, Mem, mem_view l, mem_view r]; tauto

theorem bst_iff : ∀ t : BinTree, SplayTree.is_bst (ofBin t) ↔ Bst t
  | .empty => by simp [ofBin, SplayTree.is_bst, Bst]
  | .node v l r => by simp [ofBin, SplayTree.is_bst, Bst, mem_view, bst_iff l, bst_iff r]

theorem val_ofBin (t : BinTree) : SplayTree.val (ofBin t) = root t := by cases t <;> rfl

theorem mem_rotR (y : Int) : ∀ t, Mem y (rotR t) ↔ Mem y t
  | .empty => Iff.rfl
  | .node v .empty r => Iff.rfl
  | .node v (.node w a b) r => by simp only [rotR, Mem]; tauto

theorem mem_rotL (y : Int) : ∀ t, Mem y (rotL t) ↔ Mem y t
  | .empty => Iff.rfl
  | .node v l .empty => Iff.rfl
  | .node v l (.node w a b) => by simp only [rotL, Mem]; tauto

theorem bst_rotR : ∀ t, Bst t → Bst (rotR t)
  | .empty, h => h
  | .node v .empty r, h => h
  | .node v (.node w a b) r, ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ => by
    have hwv := h1 w (by simp [Mem])
    refine ⟨h2, h3, fun y hy => ?_, fun y hy => h1 y (by simp [Mem, hy]), h5, h6, h7⟩
    rcases hy with hy | hy | rfl
    · exact h4 y hy
    · exact lt_trans hwv (h6 y hy)
    · exact hwv

theorem bst_rotL : ∀ t, Bst t → Bst (rotL t)
  | .empty, h => h
  | .node v l .empty, h => h
  | .node v l (.node w a b), ⟨h1, h2, h3, ⟨h4, h5, h6, h7⟩⟩ => by
    have hvw := h3 w (by simp [Mem])
    refine ⟨fun y hy => ?_, ⟨h1, h2, fun y hy => h3 y (by simp [Mem, hy]), h5⟩, h6, h7⟩
    rcases hy with hy | hy | rfl
    · exact lt_trans (h1 y hy) hvw
    · exact h4 y hy
    · exact hvw

/-- `splay` keeps the values and the order, and brings `x` to the root when it is there. -/
theorem splay_spec (x : Int) : ∀ t, (∀ y, Mem y (splay x t) ↔ Mem y t) ∧ (Bst t → Bst (splay x t)) ∧
    (Bst t → Mem x t → root (splay x t) = some x) ∧ (splay x t = .empty ↔ t = .empty)
  | .empty => by simp [splay, Mem, root]
  | .node v l r => by
    rw [splay.eq_def]
    by_cases hv : v = x
    · subst hv; simp [root]
    simp only [hv, ite_false]
    by_cases hlt : x < v
    · simp only [hlt, ite_true]
      match l with
      | .empty => 
        refine ⟨fun _ => Iff.rfl, id, fun hb hm => ?_, by simp⟩
        rcases hm with hm | hm | hm
        · exact hm.elim
        · have := hb.2.2.1 x hm; omega
        · omega
      | .node w a b =>
        by_cases h1 : x < w
        · simp only [h1, ite_true]
          obtain ⟨m, o, t, e⟩ := splay_spec x a
          have hB : Bst (.node v (.node w a b) r) → Bst (.node v (.node w (splay x a) b) r) :=
            fun ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7⟩ => ⟨fun y hy => b1 y (by simpa [Mem, m] using hy),
              ⟨fun y hy => b2 y ((m y).mp hy), o b3, b4, b5⟩, b6, b7⟩
          refine ⟨fun y => by rw [mem_rotR, mem_rotR]; simp [Mem, m], fun h => bst_rotR _ (bst_rotR _ (hB h)), fun hb hm => ?_, by
            simp only [rotR]; split <;> simp⟩
          have hxa : Mem x a := by
            obtain ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7⟩ := hb
            rcases hm with (hm | hm | hm) | hm | hm
            · exact hm
            · have := b4 x hm; omega
            · omega
            · have := b6 x hm; omega
            · omega
          have hr := t hb.2.1.2.1 hxa
          cases hs : splay x a with
          | empty => rw [hs] at hr; cases hr
          | node u c d => rw [hs] at hr; simpa [rotR, root] using hr
        · by_cases h2 : w < x
          · simp only [h1, h2, ite_true, ite_false]
            obtain ⟨m, o, t, e⟩ := splay_spec x b
            have hB : Bst (.node v (.node w a b) r) → Bst (.node v (rotL (.node w a (splay x b))) r) :=
              fun ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7⟩ => ⟨fun y hy => b1 y (by rw [mem_rotL] at hy; simpa [Mem, m] using hy),
                bst_rotL _ ⟨b2, b3, fun y hy => b4 y ((m y).mp hy), o b5⟩, b6, b7⟩
            refine ⟨fun y => by rw [mem_rotR]; simp only [Mem, mem_rotL, m], fun h => bst_rotR _ (hB h), fun hb hm => ?_, by
              cases splay x b <;> simp [rotR, rotL]⟩
            have hxa : Mem x b := by
              obtain ⟨b1, ⟨b2, b3, b4, b5⟩, b6, b7⟩ := hb
              rcases hm with (hm | hm | hm) | hm | hm
              · have := b2 x hm; omega
              · exact hm
              · omega
              · have := b6 x hm; omega
              · omega
            have hr := t hb.2.1.2.2.2 hxa
            cases hs : splay x b with
            | empty => rw [hs] at hr; cases hr
            | node u c d => rw [hs] at hr; simpa [rotR, rotL, root] using hr
          · simp only [h1, h2, ite_false]
            exact ⟨fun y => mem_rotR y _, bst_rotR _, fun _ _ => by simp only [rotR, root]; congr 1; omega, by simp [rotR]⟩
    · simp only [hlt, ite_false]
      match r with
      | .empty =>
        refine ⟨fun _ => Iff.rfl, id, fun hb hm => ?_, by simp⟩
        rcases hm with hm | hm | hm
        · have := hb.1 x hm; omega
        · exact hm.elim
        · omega
      | .node w a b =>
        by_cases h1 : w < x
        · simp only [h1, ite_true]
          obtain ⟨m, o, t, e⟩ := splay_spec x b
          have hB : Bst (.node v l (.node w a b)) → Bst (.node v l (.node w a (splay x b))) :=
            fun ⟨b1, b2, b6, ⟨b3, b4, b5, b7⟩⟩ => ⟨b1, b2, fun y hy => b6 y (by simpa [Mem, m] using hy),
              ⟨b3, b4, fun y hy => b5 y ((m y).mp hy), o b7⟩⟩
          refine ⟨fun y => by rw [mem_rotL, mem_rotL]; simp [Mem, m], fun h => bst_rotL _ (bst_rotL _ (hB h)), fun hb hm => ?_, by
            simp only [rotL]; split <;> simp⟩
          have hxa : Mem x b := by
            obtain ⟨b1, b2, b6, ⟨b3, b4, b5, b7⟩⟩ := hb
            rcases hm with hm | (hm | hm | hm) | hm
            · have := b1 x hm; omega
            · have := b3 x hm; omega
            · exact hm
            · omega
            · omega
          have hr := t hb.2.2.2.2.2.2 hxa
          cases hs : splay x b with
          | empty => rw [hs] at hr; cases hr
          | node u c d => rw [hs] at hr; simpa [rotL, root] using hr
        · by_cases h2 : x < w
          · simp only [h1, h2, ite_true, ite_false]
            obtain ⟨m, o, t, e⟩ := splay_spec x a
            have hB : Bst (.node v l (.node w a b)) → Bst (.node v l (rotR (.node w (splay x a) b))) :=
              fun ⟨b1, b2, b6, ⟨b3, b4, b5, b7⟩⟩ => ⟨b1, b2, fun y hy => b6 y (by rw [mem_rotR] at hy; simpa [Mem, m] using hy),
                bst_rotR _ ⟨fun y hy => b3 y ((m y).mp hy), o b4, b5, b7⟩⟩
            refine ⟨fun y => by rw [mem_rotL]; simp only [Mem, mem_rotR, m], fun h => bst_rotL _ (hB h), fun hb hm => ?_, by
              cases splay x a <;> simp [rotR, rotL]⟩
            have hxa : Mem x a := by
              obtain ⟨b1, b2, b6, ⟨b3, b4, b5, b7⟩⟩ := hb
              rcases hm with hm | (hm | hm | hm) | hm
              · have := b1 x hm; omega
              · exact hm
              · have := b5 x hm; omega
              · omega
              · omega
            have hr := t hb.2.2.2.2.1 hxa
            cases hs : splay x a with
            | empty => rw [hs] at hr; cases hr
            | node u c d => rw [hs] at hr; simpa [rotR, rotL, root] using hr
          · simp only [h1, h2, ite_false]
            exact ⟨fun y => mem_rotL y _, bst_rotL _, fun _ _ => by simp only [rotL, root]; congr 1; omega, by simp [rotL]⟩

/-- **The specification half.** -/
theorem spec_ok (t : SplayTree) (x : Int) (h : SplayTree.splay_precond t x) :
    SplayTree.splay_postcond t x (ofBin (splay x (toBin t))) h := by
  obtain ⟨hn, hb⟩ := h
  obtain ⟨m, o, r, e⟩ := splay_spec x (toBin t)
  have hb' : Bst (toBin t) := by rw [← bst_iff, ofBin_toBin]; exact hb
  have hv : ∀ y, Mem y (toBin t) ↔ y ∈ SplayTree.view t := fun y => by rw [← mem_view, ofBin_toBin]
  refine ⟨?_, (bst_iff _).mpr (o hb'), Set.ext fun y => by rw [mem_view, m, hv], fun hx => by rw [val_ofBin]; exact r hb' ((hv x).mpr hx)⟩
  cases t with
  | empty => cases hn
  | node v l r' =>
    cases hs : splay x (toBin (.node v l r')) with
    | empty => exact absurd (e.mp hs) (by simp [toBin])
    | node => rfl

/-! ## Trees in memory -/

/-- A tree depends on its nodes' allocations only. -/
theorem TreeAt.frame {A A' : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
    (∀ i ∈ ids, A'[i]? = A[i]?) → TreeAt A p t ids → TreeAt A' p t ids
  | none, .empty, _, _, h => h
  | some (k, a), .node v l r, _, hf, ⟨pl, pr, il, ir, hids, hn, ha, hv, hl, hr⟩ => by
    subst hids
    exact ⟨pl, pr, il, ir, rfl, by rw [hf k List.mem_cons_self]; exact hn, ha, hv,
      TreeAt.frame (fun i hi => hf i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))) hl,
      TreeAt.frame (fun i hi => hf i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))) hr⟩
  | none, .node _ _ _, _, _, h => h.elim
  | some _, .empty, _, _, h => h.elim

theorem treeAt_empty {A : List Allocation} {p : Option (Nat × Int)} {ids : List Nat} (h : TreeAt A p .empty ids) : p = none ∧ ids = [] := by
  rcases p with _ | _
  · exact ⟨rfl, h⟩
  · exact h.elim

theorem treeAt_node {A : List Allocation} {p : Option (Nat × Int)} {v : Int} {l r : BinTree} {ids : List Nat} (h : TreeAt A p (.node v l r) ids) :
    ∃ k a pl pr il ir, p = some (k, a) ∧ ids = k :: (il ++ ir) ∧ A[k]? = some (nodeA v pl pr a) ∧ BoxAddr a 24 ∧ MiniRust.I64 v ∧
      TreeAt A pl l il ∧ TreeAt A pr r ir := by
  rcases p with _ | ⟨k, a⟩
  · exact h.elim
  · obtain ⟨pl, pr, il, ir, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨k, a, pl, pr, il, ir, rfl, h1, h2, h3, h4, h5, h6⟩

/-- A tree's pointer is null or points to a node. -/
theorem boxTarget_of_treeAt {A : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
    TreeAt A p t ids → BoxTarget 24 A p
  | none, _, _, _ => trivial
  | some (k, a), .node v l r, _, ⟨pl, pr, _, _, _, hn, ha, _, _, _⟩ => ⟨ha, _, _, treeBytes_length v pl pr, hn⟩
  | some _, .empty, _, h => h.elim

theorem root_mem {A : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
    TreeAt A p t ids → ∀ q, p = some q → q.1 ∈ ids
  | some (k, a), .node v l r, _, ⟨_, _, _, _, h, _⟩, _, rfl => by subst h; exact List.mem_cons_self
  | some _, .empty, _, h, _, _ => h.elim

/-- The nodes of a tree are on the heap. -/
theorem treeAt_heap {A : List Allocation} : ∀ {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat},
    TreeAt A p t ids → ∀ k ∈ ids, ∃ al, A[k]? = some al ∧ al.kind = .Heap
  | none, .empty, _, h, k, hk => by subst h; cases hk
  | some (j, a), .node v l r, _, ⟨_, _, il, ir, h, hn, _, _, hl, hr⟩, k, hk => by
    subst h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, hn, rfl⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact treeAt_heap hl k hk
      · exact treeAt_heap hr k hk
  | none, .node _ _ _, _, h, _, _ => h.elim
  | some _, .empty, _, h, _, _ => h.elim

/-- **What a call that rebuilds the tree `ids` leaves**: the allocations `A` are those of `pre` but for the tree's nodes,
which now hold the tree `t` at `p`. -/
def Moved (pre : List Allocation) (ids : List Nat) (t : BinTree) (A : List Allocation) (p : Option (Nat × Int)) : Prop :=
  A.length = pre.length ∧ (∀ i, i ∉ ids → A[i]? = pre[i]?) ∧ ∃ ids', TreeAt A p t ids' ∧ ids'.Perm ids

theorem Moved.refl {pre : List Allocation} {ids : List Nat} {t : BinTree} {p : Option (Nat × Int)} (h : TreeAt pre p t ids) :
    Moved pre ids t pre p := ⟨rfl, fun _ _ => rfl, ids, h, List.Perm.refl _⟩

theorem Moved.trans {pre A B : List Allocation} {ids js : List Nat} {t u : BinTree} {p q : Option (Nat × Int)}
    (h1 : A.length = pre.length) (h2 : ∀ i, i ∉ ids → A[i]? = pre[i]?) (hj : js.Perm ids) (h : Moved A js u B q) : Moved pre ids u B q := by
  obtain ⟨g1, g2, js', gT, gp⟩ := h
  exact ⟨g1.trans h1, fun i hi => (g2 i (fun h => hi (hj.subset h))).trans (h2 i hi), js', gT, gp.trans hj⟩

/-- The caller's own locals `L` lie after the tree and are untouched. -/
theorem Moved.split {Q L A : List Allocation} {ids : List Nat} {t : BinTree} {p : Option (Nat × Int)} (h : Moved (Q ++ L) ids t A p)
    (hids : ∀ i ∈ ids, i < Q.length) : ∃ P, A = P ++ L ∧ Moved Q ids t P p := by
  obtain ⟨h1, h2, ids', h3, h4⟩ := h
  have hle : Q.length ≤ A.length := by rw [h1, List.length_append]; omega
  have hd : A.drop Q.length = L := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, h2 _ (fun h => absurd (hids _ h) (by omega)), List.getElem?_append_right (by omega)]
    congr 1; omega
  have hA : A = A.take Q.length ++ L := by rw [← hd, List.take_append_drop]
  have hl : (A.take Q.length).length = Q.length := by rw [List.length_take]; omega
  refine ⟨A.take Q.length, hA, hl, fun i hi => ?_, ids', TreeAt.frame (fun i hi => ?_) h3, h4⟩
  · by_cases hlt : i < Q.length
    · rw [List.getElem?_take_of_lt hlt, h2 i hi, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_take_of_lt (hids i (h4.subset hi))]

/-- A tree with its left child's tree replaced: the node's link is rewritten, the rest of the memory changed on the old left tree only. -/
theorem treeAt_relink {A : List Allocation} {k : Nat} {a : Int} {v : Int} {pl pr : Option (Nat × Int)} {l r : BinTree} {il ir : List Nat}
    (hk : k < A.length) (ha : BoxAddr a 24) (hv : MiniRust.I64 v) (hl : TreeAt A pl l il) (hr : TreeAt A pr r ir) (h1 : k ∉ il) (h2 : k ∉ ir) :
    TreeAt (A.set k (nodeA v pl pr a)) (some (k, a)) (.node v l r) (k :: (il ++ ir)) :=
  ⟨pl, pr, il, ir, rfl, List.getElem?_set_self hk, ha, hv,
    TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact h1 hi)) hl,
    TreeAt.frame (fun i hi => List.getElem?_set_ne (by rintro rfl; exact h2 hi)) hr⟩

/-! ## Changing a part of a tree -/

theorem Moved.root {pre A : List Allocation} {ids : List Nat} {v : Int} {l r : BinTree} {p : Option (Nat × Int)} (h : Moved pre ids (.node v l r) A p) :
    ∃ k a pl pr il ir, p = some (k, a) ∧ k ∈ ids ∧ A[k]? = some (nodeA v pl pr a) ∧ BoxAddr a 24 ∧ MiniRust.I64 v ∧
      TreeAt A pl l il ∧ TreeAt A pr r ir ∧ (k :: (il ++ ir)).Perm ids := by
  obtain ⟨_, _, ids', hT, hp⟩ := h
  obtain ⟨k, a, pl, pr, il, ir, rfl, rfl, h1, h2, h3, h4, h5⟩ := treeAt_node hT
  exact ⟨k, a, pl, pr, il, ir, rfl, hp.subset List.mem_cons_self, h1, h2, h3, h4, h5, hp⟩

theorem Moved.target {pre A : List Allocation} {ids : List Nat} {t : BinTree} {p : Option (Nat × Int)} (h : Moved pre ids t A p) : BoxTarget 24 A p :=
  let ⟨_, _, _, hT, _⟩ := h; boxTarget_of_treeAt hT

theorem Moved.ne {pre A : List Allocation} {ids : List Nat} {t : BinTree} {q : Nat × Int} (h : Moved pre ids t A (some q)) {k : Nat} (hk : k ∉ ids) : k ≠ q.1 := by
  obtain ⟨_, _, _, hT, hp⟩ := h
  rintro rfl
  exact hk (hp.subset (root_mem hT q rfl))

theorem perm_left {k : Nat} {il ir jl : List Nat} (h : jl.Perm il) : (k :: (jl ++ ir)).Perm (k :: (il ++ ir)) := (h.append_right ir).cons k
theorem perm_right {k : Nat} {il ir jr : List Nat} (h : jr.Perm ir) : (k :: (il ++ jr)).Perm (k :: (il ++ ir)) := (h.append_left il).cons k

section
variable {pre P : List Allocation} {k : Nat} {a v : Int} {pl pr q : Option (Nat × Int)} {l r t : BinTree} {il ir : List Nat} {X : Allocation}

/-- The left subtree was taken, moved and put back: the link is rewritten. -/
theorem relink_l (hk : pre[k]? = some (nodeA v pl pr a)) (ha : BoxAddr a 24) (hv : MiniRust.I64 v) (hr : TreeAt pre pr r ir)
    (hN : (k :: (il ++ ir)).Nodup) (hM : Moved (pre.set k X) il t P q) :
    Moved pre (k :: (il ++ ir)) (.node v t r) (P.set k (nodeA v q pr a)) (some (k, a)) := by
  obtain ⟨h1, h2, jl, h3, h4⟩ := hM
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rw [List.length_set] at h1
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hN
  obtain ⟨⟨n1, n2⟩, -, -, n3⟩ := hN
  refine ⟨by rw [List.length_set, h1], fun i hi => ?_, k :: (jl ++ ir), ?_, perm_left h4⟩
  · simp only [List.mem_cons, List.mem_append, not_or] at hi
    rw [List.getElem?_set_ne (Ne.symm hi.1), h2 i hi.2.1, List.getElem?_set_ne (Ne.symm hi.1)]
  · refine treeAt_relink (by omega) ha hv h3 (TreeAt.frame (fun i hi => ?_) hr) (fun h => n1 (h4.subset h)) n2
    rw [h2 i (fun h => n3 _ h _ hi rfl), List.getElem?_set_ne (by rintro rfl; exact n2 hi)]

/-- The right subtree was taken, moved and put back. -/
theorem relink_r (hk : pre[k]? = some (nodeA v pl pr a)) (ha : BoxAddr a 24) (hv : MiniRust.I64 v) (hl : TreeAt pre pl l il)
    (hN : (k :: (il ++ ir)).Nodup) (hM : Moved (pre.set k X) ir t P q) :
    Moved pre (k :: (il ++ ir)) (.node v l t) (P.set k (nodeA v pl q a)) (some (k, a)) := by
  obtain ⟨h1, h2, jr, h3, h4⟩ := hM
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rw [List.length_set] at h1
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hN
  obtain ⟨⟨n1, n2⟩, -, -, n3⟩ := hN
  refine ⟨by rw [List.length_set, h1], fun i hi => ?_, k :: (il ++ jr), ?_, perm_right h4⟩
  · simp only [List.mem_cons, List.mem_append, not_or] at hi
    rw [List.getElem?_set_ne (Ne.symm hi.1), h2 i hi.2.2, List.getElem?_set_ne (Ne.symm hi.1)]
  · refine treeAt_relink (by omega) ha hv (TreeAt.frame (fun i hi => ?_) hl) h3 n1 (fun h => n2 (h4.subset h))
    rw [h2 i (fun h => n3 _ hi _ h rfl), List.getElem?_set_ne (by rintro rfl; exact n1 hi)]

/-- The left subtree changed below its root: the node itself is as it was. -/
theorem lift_l (hk : pre[k]? = some (nodeA v pl pr a)) (ha : BoxAddr a 24) (hv : MiniRust.I64 v) (hr : TreeAt pre pr r ir)
    (hN : (k :: (il ++ ir)).Nodup) (hM : Moved pre il t P pl) : Moved pre (k :: (il ++ ir)) (.node v t r) P (some (k, a)) := by
  obtain ⟨h1, h2, jl, h3, h4⟩ := hM
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hN
  obtain ⟨⟨n1, n2⟩, -, -, n3⟩ := hN
  refine ⟨h1, fun i hi => ?_, k :: (jl ++ ir), ?_, perm_left h4⟩
  · simp only [List.mem_cons, List.mem_append, not_or] at hi
    exact h2 i hi.2.1
  · exact ⟨pl, pr, jl, ir, rfl, by rw [h2 k n1]; exact hk, ha, hv, h3, TreeAt.frame (fun i hi => h2 i (fun h => n3 _ h _ hi rfl)) hr⟩

theorem lift_r (hk : pre[k]? = some (nodeA v pl pr a)) (ha : BoxAddr a 24) (hv : MiniRust.I64 v) (hl : TreeAt pre pl l il)
    (hN : (k :: (il ++ ir)).Nodup) (hM : Moved pre ir t P pr) : Moved pre (k :: (il ++ ir)) (.node v l t) P (some (k, a)) := by
  obtain ⟨h1, h2, jr, h3, h4⟩ := hM
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hN
  obtain ⟨⟨n1, n2⟩, -, -, n3⟩ := hN
  refine ⟨h1, fun i hi => ?_, k :: (il ++ jr), ?_, perm_right h4⟩
  · simp only [List.mem_cons, List.mem_append, not_or] at hi
    exact h2 i hi.2.2
  · exact ⟨pl, pr, il, jr, rfl, by rw [h2 k n2]; exact hk, ha, hv, TreeAt.frame (fun i hi => h2 i (fun h => n3 _ hi _ h rfl)) hl, h3⟩
end

/-- A second move of the same subtree, after the allocation `k` outside it was written. -/
theorem Moved.trans_set {pre A P : List Allocation} {il jl : List Nat} {t u : BinTree} {p q : Option (Nat × Int)} {k : Nat} {X : Allocation}
    (h1 : Moved pre il t A p) (hj : jl.Perm il) (h2 : Moved (A.set k X) jl u P q) : Moved (pre.set k X) il u P q := by
  obtain ⟨g1, g2, js, g3, g4⟩ := h2
  rw [List.length_set] at g1
  refine ⟨by rw [g1, h1.1, List.length_set], fun i hi => ?_, js, g3, g4.trans hj⟩
  rw [g2 i (fun h => hi (hj.subset h))]
  by_cases hik : k = i
  · subst hik
    by_cases hl : k < A.length
    · rw [List.getElem?_set_self hl, List.getElem?_set_self (by rw [← h1.1]; exact hl)]
    · rw [List.getElem?_eq_none (by rw [List.length_set]; omega), List.getElem?_eq_none (by rw [List.length_set, ← h1.1]; omega)]
  · rw [List.getElem?_set_ne hik, List.getElem?_set_ne hik, h1.2.1 i hi]

/-- Two moves of the same tree. -/
theorem Moved.trans' {pre A P : List Allocation} {il jl : List Nat} {t u : BinTree} {p q : Option (Nat × Int)}
    (h1 : Moved pre il t A p) (hj : jl.Perm il) (h2 : Moved A jl u P q) : Moved pre il u P q :=
  Moved.trans (t := t) (p := p) h1.1 h1.2.1 hj h2

/-! ## `splay` -/

minirust_generic_library Splay from "program.json" fn 3
  uses OptBoxTake, OptBoxUnwrap, OptBoxIsNone, OptBoxIsSome, OptBoxAsRef, OptBoxAsMut, OptRefUnwrap, OptRefMutUnwrap, RotR, RotL
  leaving 16

/-- A summary whose exit is a tree moved by the callee: after the call the caller's allocations below its own locals are the
new memory `P`, with the tree at `q`. `h` is the summary with its tree, and `hids` says that the tree lies in the caller's `pre`. -/
macro "tree_call " h:term ", " hids:term " entering " n:num " as " P:ident ppSpace q:rcasesPat ppSpace hM:ident : tactic => `(tactic| (
  minirust_split_allocs $n
  apply Reaches.call
  case hd => minirust_depth_le
  case summary => apply $h <;> minirust_call_side
  intro _ hexit
  obtain ⟨_, $q, hM0, junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  obtain ⟨$P, hA, $hM⟩ := Moved.split hM0 $hids
  subst hA
  clear hM0
  minirust_tidy))

/-- The machine after `tree_call`, once the root `q` is known, in the form that the executor reads. -/
macro "tree_go" : tactic => `(tactic| (
  try simp only [soloMachine, optPtrBytes_some, optPtrBytes_none, ptrBytes] at ⊢
  minirust_alloc_facts
  minirust_tidy))

/-- The bytes of nodes and links as literals (`es`: the equations for the links that are not taken apart). -/
macro "bytes_at " "[" es:term,* "]" " at " hs:(ppSpace colGt Lean.Parser.Tactic.locationHyp) : tactic => `(tactic|
  simp only [nodeA, treeBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, $[$es:term],*, optPtrBytes_some, optPtrBytes_none, ptrBytes,
    Option.map_some, Option.isSome_some, Option.isSome_none, ite_true, ite_false, Bool.false_eq_true,
    List.replicate_succ, List.replicate_zero, List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.cast_ofNat] at $hs)

theorem Moved.ids {pre A : List Allocation} {ids ids' : List Nat} {t : BinTree} {p : Option (Nat × Int)} (h : Moved pre ids t A p) (e : ids = ids') :
    Moved pre ids' t A p := e ▸ h

/-- The return with the tree `hM : Moved …` in memory. -/
macro "tree_return " hM:term : tactic => `(tactic| (
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  try minirust_exec
  first | refine ⟨_, _, $hM, ?_⟩ | refine ⟨_, _, Moved.ids $hM (by simp only [List.append_nil, List.cons_append, List.append_assoc]), ?_⟩
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  first | minirust_junk_parts | minirust_junk_dead))

theorem Moved.of_set {pre A : List Allocation} {ids : List Nat} {t : BinTree} {p : Option (Nat × Int)} {k : Nat} {X : Allocation}
    (hk : k ∈ ids) (h : Moved (pre.set k X) ids t A p) : Moved pre ids t A p :=
  ⟨by rw [h.1, List.length_set], fun i hi => by rw [h.2.1 i hi, List.getElem?_set_ne (by rintro rfl; exact hi hk)], h.2.2⟩

/-- `splay` never empties a node. -/
theorem splay_node (x v : Int) (l r : BinTree) : ∃ u c d, splay x (.node v l r) = .node u c d := by
  have h := (splay_spec x (.node v l r)).2.2.2
  cases hs : splay x (.node v l r) with
  | empty => exact absurd (h.mp hs) (by simp)
  | node u c d => exact ⟨_, _, _, rfl⟩

def nodes : BinTree → Nat
  | .empty => 0
  | .node _ l r => nodes l + nodes r + 1

/-- **The summary of `splay(t, x)`** for one tree `t`: its nodes hold `splay x t` afterwards, and the root is returned. -/
def SplayAt (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Splay.Names) (x : Int) (t : BinTree) : Prop :=
  ∀ (pt : Option (Nat × Int)) (ids : List Nat) (pre : List Allocation)
    (_ : TreeAt pre pt t ids) (_ : ids.Nodup) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → RetSlot pre r raddr 8 8 →
    LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
    Reaches o (fun m => ∃ A q, Moved pre ids (splay x t) A q ∧
        CallExit prog gp fp vp A r raddr 8 (optPtrBytes q).toArray cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(optPtrBytes pt).toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(i64Bytes x).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Splay.translation_splay ns) 97 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- The return place, a stack allocation, is not a node of the tree. -/
theorem tree_slot {A : List Allocation} {p : Option (Nat × Int)} {t : BinTree} {ids : List Nat} (h : TreeAt A p t ids) {r : Nat} {d : Array (AbstractByte BasicProvenance)}
    {a : Int} (hR : A[r]? = some ⟨d, a, 8, .Stack, true, ()⟩) : r ∉ ids := fun hi => by
  obtain ⟨al, h2, h3⟩ := treeAt_heap h r hi
  rw [hR] at h2; cases h2; cases h3

end MiniRust.VGTest.AV0063
