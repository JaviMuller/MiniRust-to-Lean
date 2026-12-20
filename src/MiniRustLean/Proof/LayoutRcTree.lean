import MiniRustLean.Proof.LayoutRc

/-!
# Layouts over trees of shared nodes (plan C5, C6)

The trees whose nodes are `Rc<RefCell<n>>`, `struct n { fields…, kids: Option<Rc<RefCell<n>>>…,
parent: Option<Rc<…>> or Option<Weak<…>> }`: a node is reached by its parent's link, or at the root
by whatever holds the tree, and links back to its parent. Like the chains of `Proof/LayoutRc.lean`,
a tree is described with its nodes explicit, so that a proof can name a node and follow it while the
program moves it:

* `KTree`: a finite tree with nullable children; `KTree α` is the abstract value, `KTree (TNode α)`
  the same tree with every node's allocation, address and header (`RcInner`'s counts, the `RefCell`'s flag);
* `RcLinked`: one node: its header, its payload, and its pointer fields, any number of them;
* `RcTree`, `RcForest`: a tree hanging from the parent `p`, and the children of one node, by recursion,
  whatever the headers are; `RcTree.node_iff` takes a node off, `RcForest.append` splits the children
  at any one, `RcForest.get` gives the child at a position;
* `KTree.Counted`: the headers are the counts Rust keeps: one handle from the parent (or the holder
  of the root), one from each child if the parent links are strong, and the handles `ext` held
  elsewhere; `RcTreeAt`: both. Counts are said node by node, so that an induction on the tree has
  the counts of every subtree (`RcTreeAt.node_iff`);
* `Rep.rcTree`: an `Option<Rc<…>>` (or an `Rc`) to the root of a tree that nothing else holds.

A tree without handles elsewhere is what its drop starts from: by `RcTreeAt.node_iff`, the root has
the strong count `1` (`Weak` parent links), or `1` more than its children, and every child is again
an `RcTreeAt`.
-/

namespace MiniRust

/-- A finite tree whose nodes hold an `α` and a list of nullable children. -/
inductive KTree (α : Type) where
  | null
  | node (x : α) (ks : List (KTree α))

namespace KTree
variable {α β γ : Type}

mutual
/-- The tree with `f` applied to every node. -/
def map (f : α → β) : KTree α → KTree β
  | null => null
  | node x ks => node (f x) (mapL f ks)
def mapL (f : α → β) : List (KTree α) → List (KTree β)
  | [] => []
  | t :: ts => map f t :: mapL f ts
end

theorem mapL_eq (f : α → β) : ∀ ks : List (KTree α), mapL f ks = ks.map (map f)
  | [] => rfl
  | t :: ts => by rw [mapL, mapL_eq f ts]; rfl

@[simp] theorem map_null (f : α → β) : (null : KTree α).map f = null := rfl
@[simp] theorem map_node (f : α → β) (x : α) (ks : List (KTree α)) : (node x ks).map f = node (f x) (ks.map (map f)) := by
  rw [map, mapL_eq]

mutual
theorem map_map (g : β → γ) (f : α → β) : ∀ t : KTree α, (t.map f).map g = t.map (g ∘ f)
  | null => rfl
  | node x ks => by simp only [map, mapL_mapL g f ks]; rfl
theorem mapL_mapL (g : β → γ) (f : α → β) : ∀ ts : List (KTree α), mapL g (mapL f ts) = mapL (g ∘ f) ts
  | [] => rfl
  | t :: ts => by simp only [mapL, map_map g f t, mapL_mapL g f ts]
end

mutual
/-- What the nodes hold, a node before its children. -/
def labels : KTree α → List α
  | null => []
  | node x ks => x :: labelsL ks
def labelsL : List (KTree α) → List α
  | [] => []
  | t :: ts => labels t ++ labelsL ts
end

mutual
/-- `P` holds at every node, of what it holds and its children. -/
def All (P : α → List (KTree α) → Prop) : KTree α → Prop
  | null => True
  | node x ks => P x ks ∧ AllL P ks
def AllL (P : α → List (KTree α) → Prop) : List (KTree α) → Prop
  | [] => True
  | t :: ts => All P t ∧ AllL P ts
end

mutual
theorem All.mono {P Q : α → List (KTree α) → Prop} (h : ∀ x ks, P x ks → Q x ks) : ∀ {t : KTree α}, t.All P → t.All Q
  | .null, _ => trivial
  | .node _ _, ⟨h1, h2⟩ => ⟨h _ _ h1, AllL.mono h h2⟩
theorem AllL.mono {P Q : α → List (KTree α) → Prop} (h : ∀ x ks, P x ks → Q x ks) : ∀ {ts : List (KTree α)}, AllL P ts → AllL Q ts
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨All.mono h h1, AllL.mono h h2⟩
end

theorem allL_iff {P : α → List (KTree α) → Prop} : ∀ {ts : List (KTree α)}, AllL P ts ↔ ∀ t ∈ ts, t.All P
  | [] => by simp [AllL]
  | t :: ts => by simp [AllL, allL_iff (ts := ts)]

theorem all_node {P : α → List (KTree α) → Prop} {x : α} {ks : List (KTree α)} : (node x ks).All P ↔ P x ks ∧ ∀ t ∈ ks, t.All P :=
  and_congr_right fun _ => allL_iff

mutual
/-- Induction over a tree: at a node, for every child. -/
theorem ind {motive : KTree α → Prop} (h0 : motive null) (h : ∀ x ks, (∀ t ∈ ks, motive t) → motive (node x ks)) : ∀ t, motive t
  | null => h0
  | node x ks => h x ks (indL h0 h ks)
theorem indL {motive : KTree α → Prop} (h0 : motive null) (h : ∀ x ks, (∀ t ∈ ks, motive t) → motive (node x ks)) : ∀ ts : List (KTree α), ∀ t ∈ ts, motive t
  | [], _, ht => absurd ht List.not_mem_nil
  | t :: ts, u, hu => (List.mem_cons.mp hu).elim (fun e => e ▸ ind h0 h t) (indL h0 h ts u)
end

/-- Whether there is a tree (a child that is not null). -/
def isNode : KTree α → Bool
  | null => false
  | node _ _ => true

@[simp] theorem isNode_map (f : α → β) : ∀ t : KTree α, (t.map f).isNode = t.isNode
  | null => rfl
  | node _ _ => rfl

end KTree

/-- **An explicit node**: its allocation, its address, its header, and what it holds. -/
structure TNode (α : Type) where
  id : Nat
  addr : Int
  st : RcState
  val : α

/-- The pointer to the root, if there is a tree. -/
def KTree.root {α : Type} : KTree (TNode α) → Option (Nat × Int)
  | .null => none
  | .node n _ => some (n.id, n.addr)

theorem KTree.isSome_root {α : Type} : ∀ t : KTree (TNode α), t.root.isSome = t.isNode
  | .null => rfl
  | .node _ _ => rfl

/-- **A node type of trees**, `Rc<RefCell<n>>`, by rustc's offsets inside the `RcInner` allocation (strong
count at 0, weak at 8, borrow flag at 16, the node struct from 24 on): its size, the children's offsets, the
parent link's offset, and whether parent links are `Weak`. -/
structure RcTreeCfg where
  size : Nat
  kidOffs : List Nat
  parentOff : Nat
  weak : Bool

/-- **One shared node**, whatever pointers it has: a live heap allocation of `size` bytes aligned to 8, whose header is
the node's, whose struct (the bytes from 24 on) has a payload that represents the node's value (footprint `ids`), and
whose fields at the offsets `links` are the given pointers. -/
def RcLinked {α : Type} (size : Nat) (r : Rep α) (allocs : List Allocation) (n : TNode α) (links : List (Nat × Option (Nat × Int)))
    (ids : List Nat) : Prop :=
  ∃ d : Bytes, allocs[n.id]? = some ⟨d.toArray, n.addr, 8, .Heap, true, ()⟩ ∧ BoxAddr n.addr size ∧ d.length = size ∧
    at8 d 0 = (u64Bytes n.st.strong).toList ∧ at8 d 8 = (u64Bytes n.st.weak).toList ∧ at8 d 16 = i64Bytes n.st.flag ∧
    r allocs n.val ids (d.drop 24) ∧ ∀ l ∈ links, at8 d l.1 = optPtrBytes l.2

/-- The pointer fields of a tree's node with the children `ks` and the parent `p`. -/
def RcTreeCfg.links {α : Type} (c : RcTreeCfg) (p : Option (Nat × Int)) (ks : List (KTree (TNode α))) : List (Nat × Option (Nat × Int)) :=
  (c.parentOff, p) :: c.kidOffs.zip (ks.map KTree.root)

mutual
/-- **A tree of shared nodes** whose root's parent is `p`: every node links to its children and back to its parent. The
footprint lists each node, its payload's footprint, then its children's. -/
def RcTree {α : Type} (c : RcTreeCfg) (r : Rep α) (allocs : List Allocation) (p : Option (Nat × Int)) : KTree (TNode α) → List Nat → Prop
  | .null, ids => ids = []
  | .node n ks, ids => ∃ i₀ i₁, ids = n.id :: (i₀ ++ i₁) ∧ ks.length = c.kidOffs.length ∧ RcLinked c.size r allocs n (c.links p ks) i₀ ∧
      RcForest c r allocs (some (n.id, n.addr)) ks i₁
/-- The children of one node `p`. -/
def RcForest {α : Type} (c : RcTreeCfg) (r : Rep α) (allocs : List Allocation) (p : Option (Nat × Int)) : List (KTree (TNode α)) → List Nat → Prop
  | [], ids => ids = []
  | t :: ts, ids => ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ RcTree c r allocs p t i₁ ∧ RcForest c r allocs p ts i₂
end

/-- How many children there are. -/
def kidCount {α : Type} (ks : List (KTree α)) : Nat := ks.countP KTree.isNode

/-- The header Rust keeps of a node with the children `ks`, not borrowed, that `out` strong handles hold besides its parent
(or the root's holder): strong parent links count, `Weak` ones count as weak handles. -/
def RcTreeCfg.header {α : Type} (c : RcTreeCfg) (ks : List (KTree α)) (out : Nat) : RcState :=
  ⟨1 + out + (if c.weak then 0 else kidCount ks), 1 + (if c.weak then kidCount ks else 0), 0⟩

mutual
/-- **The headers as Rust keeps them**, `ext` being the strong handles held neither by the nodes nor by the root's holder. -/
def KTree.Counted {α : Type} (c : RcTreeCfg) (ext : List Nat) : KTree (TNode α) → Prop
  | .null => True
  | .node n ks => n.st = c.header ks (ext.count n.id) ∧ KTree.CountedL c ext ks
def KTree.CountedL {α : Type} (c : RcTreeCfg) (ext : List Nat) : List (KTree (TNode α)) → Prop
  | [] => True
  | t :: ts => t.Counted c ext ∧ KTree.CountedL c ext ts
end

theorem KTree.countedL_iff {α : Type} {c : RcTreeCfg} {ext : List Nat} : ∀ {ts : List (KTree (TNode α))},
    KTree.CountedL c ext ts ↔ ∀ t ∈ ts, t.Counted c ext
  | [] => by simp [CountedL]
  | t :: ts => by simp [CountedL, KTree.countedL_iff (ts := ts)]

/-- **A tree of shared nodes as Rust keeps it**, hanging from `p` (`none`: the root of a whole tree). -/
def RcTreeAt {α : Type} (c : RcTreeCfg) (r : Rep α) (allocs : List Allocation) (p : Option (Nat × Int)) (t : KTree (TNode α))
    (ext ids : List Nat) : Prop := RcTree c r allocs p t ids ∧ t.Counted c ext

/-! ## Reading, changing, splitting -/

section
variable {α β : Type} {c : RcTreeCfg} {r : Rep α}

/-- `RcLinked` reads only the node and its payload's footprint. -/
theorem RcLinked.local_ {size : Nat} (hr : r.Good) {allocs allocs' : List Allocation} {n : TNode α} {links : List (Nat × Option (Nat × Int))}
    {ids : List Nat} (hk : allocs'[n.id]? = allocs[n.id]?) (hf : ∀ j ∈ ids, allocs'[j]? = allocs[j]?)
    (h : RcLinked size r allocs n links ids) : RcLinked size r allocs' n links ids := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨d, by rw [hk]; exact h0, h1, h2, h3, h4, h5, hr.local_ _ _ _ _ _ hf h6, h7⟩

mutual
/-- **Frame**: `RcTree` reads only its footprint. -/
theorem RcTree.local_ (hr : r.Good) {allocs allocs' : List Allocation} : ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat},
    (∀ k ∈ ids, allocs'[k]? = allocs[k]?) → RcTree c r allocs p t ids → RcTree c r allocs' p t ids
  | .null, _, _, _, h => h
  | .node n ks, _, _, hf, ⟨i₀, i₁, hids, hl, hn, hs⟩ => by
    subst hids
    exact ⟨i₀, i₁, rfl, hl, hn.local_ hr (hf _ List.mem_cons_self) (fun j hj => hf j (by simp [hj])),
      RcForest.local_ hr (fun j hj => hf j (by simp [hj])) hs⟩
theorem RcForest.local_ (hr : r.Good) {allocs allocs' : List Allocation} : ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat},
    (∀ k ∈ ids, allocs'[k]? = allocs[k]?) → RcForest c r allocs p ts ids → RcForest c r allocs' p ts ids
  | [], _, _, _, h => h
  | t :: ts, _, _, hf, ⟨i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    exact ⟨i₁, i₂, rfl, RcTree.local_ hr (fun j hj => hf j (by simp [hj])) h1, RcForest.local_ hr (fun j hj => hf j (by simp [hj])) h2⟩
end

mutual
/-- `RcTree`'s footprint is allocated. -/
theorem RcTree.bound (hr : r.Good) {allocs : List Allocation} : ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat},
    RcTree c r allocs p t ids → ∀ k ∈ ids, k < allocs.length
  | .null, _, _, h, k, hk => by rw [show _ = [] from h] at hk; simp at hk
  | .node n ks, _, _, ⟨i₀, i₁, hids, _, ⟨d, h0, hn⟩, hs⟩, k, hk => by
    subst hids
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (List.getElem?_eq_some_iff.mp h0).1
    rcases List.mem_append.mp hk with hk | hk
    · exact hr.bound _ _ _ _ hn.2.2.2.2.2.1 k hk
    · exact RcForest.bound hr hs k hk
theorem RcForest.bound (hr : r.Good) {allocs : List Allocation} : ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat},
    RcForest c r allocs p ts ids → ∀ k ∈ ids, k < allocs.length
  | [], _, _, h, k, hk => by rw [show _ = [] from h] at hk; simp at hk
  | t :: ts, _, _, ⟨i₁, i₂, hids, h1, h2⟩, k, hk => by
    subst hids
    rcases List.mem_append.mp hk with hk | hk
    · exact RcTree.bound hr h1 k hk
    · exact RcForest.bound hr h2 k hk
end

mutual
/-- **The payloads represented another way.** -/
theorem RcTree.map {r' : Rep β} {f : α → β} {allocs : List Allocation} (hf : ∀ x ids bs, r allocs x ids bs → r' allocs (f x) ids bs) :
    ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat}, RcTree c r allocs p t ids →
      RcTree c r' allocs p (t.map fun n => ⟨n.id, n.addr, n.st, f n.val⟩) ids
  | .null, _, _, h => h
  | .node n ks, p, _, ⟨i₀, i₁, hids, hl, ⟨d, h0, h1, h2, h3, h4, h5, h6, h7⟩, hs⟩ => by
    have hs := RcForest.map hf hs
    have hk : (KTree.mapL (fun n => (⟨n.id, n.addr, n.st, f n.val⟩ : TNode β)) ks).map KTree.root = ks.map KTree.root := by
      rw [KTree.mapL_eq, List.map_map]
      exact List.map_congr_left fun t _ => by cases t <;> rfl
    exact ⟨i₀, i₁, hids, by rw [KTree.mapL_eq, List.length_map]; exact hl, ⟨d, h0, h1, h2, h3, h4, h5, hf _ _ _ h6, by
      rw [RcTreeCfg.links, hk]; exact h7⟩, hs⟩
theorem RcForest.map {r' : Rep β} {f : α → β} {allocs : List Allocation} (hf : ∀ x ids bs, r allocs x ids bs → r' allocs (f x) ids bs) :
    ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat}, RcForest c r allocs p ts ids →
      RcForest c r' allocs p (KTree.mapL (fun n => ⟨n.id, n.addr, n.st, f n.val⟩) ts) ids
  | [], _, _, h => h
  | t :: ts, _, _, ⟨i₁, i₂, hids, h1, h2⟩ => ⟨i₁, i₂, hids, RcTree.map hf h1, RcForest.map hf h2⟩
end

mutual
/-- **The nodes are in the footprint**, each as often as in the tree: distinct footprint, distinct nodes. -/
theorem RcTree.nodes_sublist {allocs : List Allocation} : ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat},
    RcTree c r allocs p t ids → (t.labels.map (·.id)).Sublist ids
  | .null, _, _, _ => List.nil_sublist _
  | .node n ks, _, _, ⟨i₀, i₁, hids, _, _, hs⟩ => by
    subst hids
    exact ((RcForest.nodes_sublist hs).trans (List.sublist_append_right _ _)).cons_cons _
theorem RcForest.nodes_sublist {allocs : List Allocation} : ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat},
    RcForest c r allocs p ts ids → ((KTree.labelsL ts).map (·.id)).Sublist ids
  | [], _, _, _ => List.nil_sublist _
  | t :: ts, _, _, ⟨i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    rw [KTree.labelsL, List.map_append]
    exact (RcTree.nodes_sublist h1).append (RcForest.nodes_sublist h2)
end

/-- **The root taken off**: the node, and its children hanging from it. -/
theorem RcTree.node_iff {allocs : List Allocation} {p : Option (Nat × Int)} {n : TNode α} {ks : List (KTree (TNode α))} {ids : List Nat} :
    RcTree c r allocs p (.node n ks) ids ↔ ∃ i₀ i₁, ids = n.id :: (i₀ ++ i₁) ∧ ks.length = c.kidOffs.length ∧
      RcLinked c.size r allocs n (c.links p ks) i₀ ∧ RcForest c r allocs (some (n.id, n.addr)) ks i₁ := Iff.rfl

/-- **Split** the children of a node at any of them. -/
theorem RcForest.append {allocs : List Allocation} {p : Option (Nat × Int)} : ∀ {ts₁ ts₂ : List (KTree (TNode α))} {ids : List Nat},
    RcForest c r allocs p (ts₁ ++ ts₂) ids ↔ ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ RcForest c r allocs p ts₁ i₁ ∧ RcForest c r allocs p ts₂ i₂
  | [], ts₂, ids => ⟨fun h => ⟨[], ids, rfl, rfl, h⟩, fun ⟨_, _, h, h1, h2⟩ => by rw [h, show _ = [] from h1]; exact h2⟩
  | t :: ts₁, ts₂, ids => by
    constructor
    · rintro ⟨i₁, i₂, rfl, h1, h2⟩
      obtain ⟨j₁, j₂, rfl, h3, h4⟩ := RcForest.append.mp h2
      exact ⟨i₁ ++ j₁, j₂, by simp, ⟨i₁, j₁, rfl, h1, h3⟩, h4⟩
    · rintro ⟨_, j₂, rfl, ⟨i₁, j₁, rfl, h1, h3⟩, h4⟩
      exact ⟨i₁, j₁ ++ j₂, by simp, h1, RcForest.append.mpr ⟨j₁, j₂, rfl, h3, h4⟩⟩

/-- **The child at position `i`**, and the children around it. -/
theorem RcForest.get {allocs : List Allocation} {p : Option (Nat × Int)} {ts : List (KTree (TNode α))} {t : KTree (TNode α)} {i : Nat} {ids : List Nat}
    (h : RcForest c r allocs p ts ids) (hi : ts[i]? = some t) : ∃ i₁ i₀ i₂, ids = i₁ ++ i₀ ++ i₂ ∧ RcForest c r allocs p (ts.take i) i₁ ∧
      RcTree c r allocs p t i₀ ∧ RcForest c r allocs p (ts.drop (i + 1)) i₂ := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hi
  have hts : ts = ts.take i ++ t :: ts.drop (i + 1) := by
    rw [← he, List.getElem_cons_drop, List.take_append_drop]
  rw [hts] at h
  obtain ⟨i₁, _, rfl, h1, i₀, i₂, rfl, h2, h3⟩ := RcForest.append.mp h
  exact ⟨i₁, i₀, i₂, by simp, h1, h2, h3⟩

/-- **One child replaced** by another tree hanging from the same node (`.null`: the child taken out). -/
theorem RcForest.set {allocs : List Allocation} {p : Option (Nat × Int)} {ts : List (KTree (TNode α))} {t : KTree (TNode α)} {i : Nat} {i₁ i₀ i₂ : List Nat}
    (hi : i < ts.length) (h1 : RcForest c r allocs p (ts.take i) i₁) (h : RcTree c r allocs p t i₀) (h2 : RcForest c r allocs p (ts.drop (i + 1)) i₂) :
    RcForest c r allocs p (ts.set i t) (i₁ ++ i₀ ++ i₂) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
  exact RcForest.append.mpr ⟨i₁, i₀ ++ i₂, by simp, h1, i₀, i₂, rfl, h, h2⟩

/-! ## Counts -/

mutual
/-- Only how often the tree's own nodes are in `ext` matters. -/
theorem KTree.Counted.congr {ext ext' : List Nat} : ∀ {t : KTree (TNode α)}, (∀ n ∈ t.labels, ext.count n.id = ext'.count n.id) →
    t.Counted c ext → t.Counted c ext'
  | .null, _, _ => trivial
  | .node n ks, h, ⟨h1, h2⟩ => ⟨by rw [← h n (by simp [KTree.labels])]; exact h1, KTree.CountedL.congr (fun m hm => h m (by simp [KTree.labels, hm])) h2⟩
theorem KTree.CountedL.congr {ext ext' : List Nat} : ∀ {ts : List (KTree (TNode α))}, (∀ n ∈ KTree.labelsL ts, ext.count n.id = ext'.count n.id) →
    KTree.CountedL c ext ts → KTree.CountedL c ext' ts
  | [], _, _ => trivial
  | t :: ts, h, ⟨h1, h2⟩ => ⟨KTree.Counted.congr (fun m hm => h m (by simp [KTree.labelsL, hm])) h1, KTree.CountedL.congr (fun m hm => h m (by simp [KTree.labelsL, hm])) h2⟩
end

mutual
/-- The counts do not depend on what the nodes hold. -/
theorem KTree.Counted.map {f : α → β} {ext : List Nat} : ∀ {t : KTree (TNode α)}, t.Counted c ext →
    (t.map fun n => (⟨n.id, n.addr, n.st, f n.val⟩ : TNode β)).Counted c ext
  | .null, _ => trivial
  | .node n ks, ⟨h1, h2⟩ => by
    have hk : kidCount (KTree.mapL (fun n => (⟨n.id, n.addr, n.st, f n.val⟩ : TNode β)) ks) = kidCount ks := by
      rw [KTree.mapL_eq, kidCount, kidCount, List.countP_map]
      exact List.countP_congr fun t _ => by cases t <;> rfl
    exact ⟨by simp only [h1, RcTreeCfg.header, hk], KTree.CountedL.map h2⟩
theorem KTree.CountedL.map {f : α → β} {ext : List Nat} : ∀ {ts : List (KTree (TNode α))}, KTree.CountedL c ext ts →
    KTree.CountedL c ext (KTree.mapL (fun n => (⟨n.id, n.addr, n.st, f n.val⟩ : TNode β)) ts)
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨KTree.Counted.map h1, KTree.CountedL.map h2⟩
end

/-- The handles outside count, not their order. -/
theorem RcTreeAt.ext_perm {allocs : List Allocation} {p : Option (Nat × Int)} {t : KTree (TNode α)} {ext ext' ids : List Nat} (hp : ext.Perm ext')
    (h : RcTreeAt c r allocs p t ext ids) : RcTreeAt c r allocs p t ext' ids := ⟨h.1, h.2.congr fun _ _ => hp.count_eq _⟩

/-- **A handle to another node than the tree's** does not count. -/
theorem RcTreeAt.ext_cons {allocs : List Allocation} {p : Option (Nat × Int)} {t : KTree (TNode α)} {ext ids : List Nat} {k : Nat} (hk : k ∉ ids) :
    RcTreeAt c r allocs p t (k :: ext) ids ↔ RcTreeAt c r allocs p t ext ids := by
  refine and_congr_right fun h => ?_
  have hc : ∀ n ∈ t.labels, (k :: ext).count n.id = ext.count n.id := fun n hn => by
    have hne : k ≠ n.id := fun e => hk (e ▸ h.nodes_sublist.subset (List.mem_map_of_mem hn))
    simp [List.count_cons, hne]
  exact ⟨fun h => h.congr hc, fun h => h.congr fun n hn => (hc n hn).symm⟩

/-- **The root of a tree as Rust keeps it, taken off**: the node with its header, and its children, each again such a tree
(with the induction hypothesis of a proof over the tree). -/
theorem RcTreeAt.node_iff {allocs : List Allocation} {p : Option (Nat × Int)} {n : TNode α} {ks : List (KTree (TNode α))} {ext ids : List Nat} :
    RcTreeAt c r allocs p (.node n ks) ext ids ↔ ∃ i₀ i₁, ids = n.id :: (i₀ ++ i₁) ∧ ks.length = c.kidOffs.length ∧
      n.st = c.header ks (ext.count n.id) ∧ RcLinked c.size r allocs n (c.links p ks) i₀ ∧
      RcForest c r allocs (some (n.id, n.addr)) ks i₁ ∧ ∀ t ∈ ks, t.Counted c ext := by
  constructor
  · rintro ⟨⟨i₀, i₁, h1, h2, h3, h4⟩, h5, h6⟩
    exact ⟨i₀, i₁, h1, h2, h5, h3, h4, KTree.countedL_iff.mp h6⟩
  · rintro ⟨i₀, i₁, h1, h2, h5, h3, h4, h6⟩
    exact ⟨⟨i₀, i₁, h1, h2, h3, h4⟩, h5, KTree.countedL_iff.mpr h6⟩

theorem RcTreeAt.null_iff {allocs : List Allocation} {p : Option (Nat × Int)} {ext ids : List Nat} :
    RcTreeAt c r allocs p (.null : KTree (TNode α)) ext ids ↔ ids = [] := ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- **Frame** for `RcTreeAt`. -/
theorem RcTreeAt.local_ (hr : r.Good) {allocs allocs' : List Allocation} {p : Option (Nat × Int)} {t : KTree (TNode α)} {ext ids : List Nat}
    (hf : ∀ k ∈ ids, allocs'[k]? = allocs[k]?) (h : RcTreeAt c r allocs p t ext ids) : RcTreeAt c r allocs' p t ext ids := ⟨h.1.local_ hr hf, h.2⟩

/-- A node's bytes: the counts, the flag, then the node struct's. -/
theorem RcLinked.bytes {size : Nat} {allocs : List Allocation} {n : TNode α} {links : List (Nat × Option (Nat × Int))} {ids : List Nat}
    (h : RcLinked size r allocs n links ids) : ∃ dn : Bytes, dn.length = size - 24 ∧ BoxAddr n.addr size ∧ r allocs n.val ids dn ∧
      (∀ l ∈ links, 24 ≤ l.1 → at8 dn (l.1 - 24) = optPtrBytes l.2) ∧
      allocs[n.id]? = some ⟨((u64Bytes n.st.strong).toList ++ (u64Bytes n.st.weak).toList ++ i64Bytes n.st.flag ++ dn).toArray, n.addr, 8, .Heap, true, ()⟩ := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨d.drop 24, by simp [h2], h1, h6, fun l hl hle => ?_, ?_⟩
  · rw [← h7 l hl, at8, at8, List.drop_drop, Nat.add_sub_cancel' hle]
  have e : d = d.take 8 ++ ((d.drop 8).take 8 ++ ((d.drop 16).take 8 ++ d.drop 24)) := by
    have e3 : (d.drop 16).take 8 ++ d.drop 24 = d.drop 16 := by rw [show 24 = 16 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
    have e2 : (d.drop 8).take 8 ++ d.drop 16 = d.drop 8 := by rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
    rw [e3, e2, List.take_append_drop]
  rw [h0, ← h3, ← h4, ← h5]
  simp only [at8, List.drop_zero, List.append_assoc]
  rw [← e]

end

/-! ## The layouts -/

/-- A tree of the values `t` hanging from `p` by the pointer `bs` (null if there is none), held by nothing but that pointer. -/
def Rep.rcSubtree {α : Type} (c : RcTreeCfg) (r : Rep α) (p : Option (Nat × Int)) : Rep (KTree α) := fun a t ids bs =>
  ∃ t' : KTree (TNode α), t'.map (·.val) = t ∧ bs = optPtrBytes t'.root ∧ RcTreeAt c r a p t' [] ids

/-- **A tree** (`tree`), or an optional one: an `Option<Rc<RefCell<n>>>` to the root of a tree of the values `t`, held by nothing
else (an `Rc` has the bytes of the `Some`; `t` is then a node). -/
def Rep.rcTree {α : Type} (c : RcTreeCfg) (r : Rep α) : Rep (KTree α) := Rep.rcSubtree c r none

/-- The same with any headers: what reading a tree back needs. -/
def Rep.rcTreeQ {α : Type} (c : RcTreeCfg) (r : Rep α) (p : Option (Nat × Int)) : Rep (KTree α) := fun a t ids bs =>
  ∃ t' : KTree (TNode α), t'.map (·.val) = t ∧ bs = optPtrBytes t'.root ∧ RcTree c r a p t' ids

theorem Rep.rcSubtree_good {α : Type} {c : RcTreeCfg} {r : Rep α} (hr : r.Good) (p : Option (Nat × Int)) : (Rep.rcSubtree c r p).Good where
  local_ _ _ _ _ _ hf := fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h2, h3.local_ hr hf⟩
  bound _ _ _ _ := fun ⟨_, _, _, h3⟩ => h3.1.bound hr

theorem Rep.rcTree_good {α : Type} {c : RcTreeCfg} {r : Rep α} (hr : r.Good) : (Rep.rcTree c r).Good := Rep.rcSubtree_good hr none

theorem Rep.rcSubtree.toQ {α : Type} {c : RcTreeCfg} {r : Rep α} {p : Option (Nat × Int)} {a : List Allocation} {t : KTree α} {ids : List Nat} {bs : Bytes}
    (h : Rep.rcSubtree c r p a t ids bs) : Rep.rcTreeQ c r p a t ids bs := let ⟨t, h1, h2, h3⟩ := h; ⟨t, h1, h2, h3.1⟩

end MiniRust
