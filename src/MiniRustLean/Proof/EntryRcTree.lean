import MiniRustLean.Proof.LayoutRcUse
import MiniRustLean.Proof.LayoutRcTree

/-!
# Entry lemmas for trees of shared nodes

The nodes of `Proof/LayoutRcTree.lean` placed and read back:

* `placedAt_tuple_perm`: a struct whose fields are placed in another order than it declares them;
* `rcInner_placed`: a cell with an `RcInner<RefCell<N>>`, filled: its bytes, with the counts of the handles placed;
* `TFv`: a field of a tree's node, a payload or a child, as a field with its layout predicate; `subtree_of_fields`: a node's
  header and fields are a tree hanging from its parent; `fields_of_tree`: the other way round, for the decoder.
-/

namespace MiniRust.Entry

section
variable {ss : List CellSpec} {n : Nat} {addrs : List Int}

/-- A value's predicate, up to the order of its footprint. -/
theorem PlacedAt.congr_perm {τ : Ty} {w : Val BasicMemory} {lo sz : Nat} {r r' : RepV} (h : PlacedAt ss n addrs τ w lo sz r)
    (hr : ∀ A ids bs, r A ids bs → ∃ ids', ids'.Perm ids ∧ r' A ids' bs) : PlacedAt ss n addrs τ w lo sz r' := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := h
  refine ⟨bs, h1, h2, h3, fun A hA => ?_⟩
  obtain ⟨ids, hi, hn⟩ := h4 A hA
  obtain ⟨ids', hp, hr'⟩ := hr _ _ _ hi
  exact ⟨ids', hr', hp.nodup_iff.mpr hn.1, fun k hk => hn.2 k (hp.mem_iff.mp hk)⟩

/-- **A struct whose fields are placed in another order** (`gs`) than it declares them (`fs`). -/
theorem placedAt_tuple_perm {fs gs : List (Nat × PPart)} {lo : Nat} (hp : fs.Perm gs) (h : PlacedL ss n addrs (gs.map (·.2)) lo)
    {head : TupleHeadLayout} (hok : FieldsOk head.head_size_and_align.1 (fs.map fun f => (f.1, f.2.τ))) :
    PlacedAt ss n addrs (.Tuple (fs.map fun f => (f.1, f.2.τ)) head none) (.Tuple (fs.map (·.2.w))) lo
      (PPart.total (gs.map (·.2))) (StructV head.head_size_and_align.1 (gs.map fun f => ⟨f.1, f.2.τ, f.2.r⟩)) := by
  have hen : ∀ f ∈ fs, _ := fun f hf => h.enc f.2 (List.mem_map_of_mem (hp.mem_iff.mp hf))
  have hz := zip_map_map fs (fun f => ((f.1, f.2.τ) : Offset × Ty)) (fun f => f.2.w)
  obtain ⟨bs, he, hbl, hall⟩ := encode_tuple_ok (fs.map fun f => (f.1, f.2.τ)) head (fs.map (·.2.w)) (by simp)
    (by
      rw [hz]; intro p hp
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
      exact ⟨hok.1 _ (List.mem_map_of_mem hf), (hen f hf).1⟩) hok.2
  rw [hz] at hall
  refine ⟨bs, he, by rw [sizeN_tuple]; exact hbl, fun M hM => ?_, fun A hA => ?_⟩
  · refine check_tuple_of M _ _ _ (by simp) ?_
    rw [hz]; intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    exact (hen f hf).2 M hM
  · obtain ⟨ids, hf, hi⟩ := h.fields hA (bs := bs) fun f hf => hall _ (List.mem_map_of_mem (hp.mem_iff.mpr hf))
    exact ⟨ids, ⟨hbl, hf⟩, hi⟩

/-- **A cell with an `RcInner<RefCell<N>>`**, filled with the counts `s` and `w` and the node struct `v`. -/
theorem rcInner_placed {τ : Ty} {m : Nat} (h8 : m % 8 = 0) (hz : Szd τ) (hm : τ.sizeN = m) (ha : AddrsOk ss addrs) {c : Nat}
    {f : List TP → Val BasicMemory} (hc : ss[c]? = some (.any .Heap (rcInnerTy τ m) f)) {s w : Nat} (hs : s < 18446744073709551616)
    (hw : w < 18446744073709551616) {v : Val BasicMemory} {lo sz : Nat} {r : RepV} (hf : f (cellPtrs n addrs) = rcInnerVal s w 0 v)
    (h : PlacedAt ss n addrs τ v lo sz r) {A : List Allocation} (hA : CellsHere ss n addrs A) :
    ∃ (d : Bytes) (ids : List Nat), A[n + c]? = some ⟨d.toArray, addrs.getD c 0, 8, .Heap, true, ()⟩ ∧ BoxAddr (addrs.getD c 0) (24 + m) ∧
      d.length = 24 + m ∧ at8 d 0 = (u64Bytes s).toList ∧ at8 d 8 = (u64Bytes w).toList ∧ at8 d 16 = i64Bytes 0 ∧ r A ids (d.drop 24) ∧
      InR ids (n + lo) sz := by
  obtain ⟨hsa, hsz⟩ := sizeAlign_rcInner h8 (τ := τ) hz hm
  obtain ⟨-, hadr, -⟩ := cell_addr (n := n) ha ⟨f, hc⟩ hsa
  obtain ⟨bs, h1, h2, -, h4⟩ := placedAt_rcInner h8 hm hs hw h
  obtain ⟨ids, ⟨g1, g2, g3, g4, g5⟩, hi⟩ := h4 A hA
  have hlt : c < addrs.length := by rw [ha.1]; exact (List.getElem?_eq_some_iff.mp hc).1
  have hcell := hA c _ _ hc (List.getElem?_eq_getElem hlt)
  simp only [CellSpec.cell, CellSpec.val, encBytes, hf, h1, (cellSize_of hsa).2] at hcell
  have e : addrs.getD c 0 = addrs[c] := by simp [List.getD, List.getElem?_eq_getElem hlt]
  refine ⟨bs, ids, by rw [e]; exact hcell, ?_, g1, g2, g3, g4, ?_, hi⟩
  · rw [← hsz]; exact ⟨hadr.2.1, hadr.1, hadr.2.2⟩
  · rwa [List.take_of_length_le (by simp [g1])] at g5

end

/-! ## Fields of a node: payloads and children -/

/-- **A field of a tree's node** by its offset in the node struct: a payload, or a child (the tree `t` of values, of type `τ`). -/
inductive TFv (α : Type) where
  | pay (f : FV)
  | kid (off : Nat) (τ : Ty) (t : KTree α)

namespace TFv
variable {α : Type}

/-- The field with its layout predicate, a child being the tree `R t`. -/
def fv (R : KTree α → RepV) : TFv α → FV
  | pay f => f
  | kid off τ t => ⟨off, τ, R t⟩

/-- The payloads. -/
def pays : List (TFv α) → List FV
  | [] => []
  | pay f :: fs => f :: pays fs
  | kid _ _ _ :: fs => pays fs

/-- The children, by offset. -/
def kids : List (TFv α) → List (Nat × KTree α)
  | [] => []
  | pay _ :: fs => kids fs
  | kid off _ t :: fs => (off, t) :: kids fs

/-- Children are pointers. -/
def Ptrs (fs : List (TFv α)) : Prop := ∀ off τ t, kid off τ t ∈ fs → τ.sizeN = 8

theorem Ptrs.tail {f : TFv α} {fs : List (TFv α)} (h : Ptrs (f :: fs)) : Ptrs fs := fun off τ t ht => h off τ t (List.mem_cons_of_mem _ ht)

end TFv

theorem perm_swap3 {α : Type} (a b c : List α) : (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right c

section
variable {α : Type} {c : RcTreeCfg} {rep : Rep α} {A : List Allocation} {p : Option (Nat × Int)}

/-- The fields sorted: payloads, then children. -/
theorem forest_of_fields {bs : Bytes} : ∀ {fs : List (TFv α)} {ids : List Nat}, TFv.Ptrs fs →
    FieldsV A (fs.map (TFv.fv fun t A => Rep.rcSubtree c rep p A t)) ids bs →
    ∃ (i₀ i₁ : List Nat) (ts : List (KTree (TNode α))), ids.Perm (i₀ ++ i₁) ∧ FieldsV A (TFv.pays fs) i₀ bs ∧
      ts.map (KTree.map (·.val)) = (TFv.kids fs).map (·.2) ∧ RcForest c rep A p ts i₁ ∧ KTree.CountedL c [] ts ∧
      ∀ l ∈ ((TFv.kids fs).map (·.1)).zip (ts.map KTree.root), at8 bs l.1 = optPtrBytes l.2
  | [], _, _, h => ⟨[], [], [], by rw [show _ = [] from h]; exact .refl _, rfl, rfl, rfl, trivial, by simp [TFv.kids]⟩
  | .pay f :: fs, _, hp, ⟨j₁, j₂, hids, h1, h2⟩ => by
    obtain ⟨i₀, i₁, ts, g1, g2, g3⟩ := forest_of_fields hp.tail h2
    exact ⟨j₁ ++ i₀, i₁, ts, by rw [hids, List.append_assoc]; exact g1.append_left _, ⟨j₁, i₀, rfl, h1, g2⟩, g3⟩
  | .kid off τ t :: fs, _, hp, ⟨j₁, j₂, hids, ⟨t', e1, e2, h1⟩, h2⟩ => by
    obtain ⟨i₀, i₁, ts, g1, g2, g3, g4, g5, g6⟩ := forest_of_fields hp.tail h2
    refine ⟨i₀, j₁ ++ i₁, t' :: ts, ?_, g2, by simp [TFv.kids, e1, g3], ⟨j₁, i₁, rfl, h1.1, g4⟩, ⟨h1.2, g5⟩, ?_⟩
    · rw [hids]; exact (g1.append_left _).trans (perm_swap3 _ _ _)
    · simp only [TFv.fv, hp off τ t (by simp)] at e2
      simp only [TFv.kids, List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨e2, g6⟩

/-- **A node's header and fields are a tree** hanging from its parent `p`, the children hanging from the node. -/
theorem subtree_of_fields {fs : List (TFv α)} {x : α} {k : Nat} {a : Int} {d : Bytes} {ids : List Nat} {st : RcState} (hp : TFv.Ptrs fs)
    (hk : c.kidOffs = (TFv.kids fs).map (24 + ·.1)) (hpo : 24 ≤ c.parentOff) (h0 : A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩) (h1 : BoxAddr a c.size)
    (h2 : d.length = c.size) (h3 : at8 d 0 = (u64Bytes st.strong).toList) (h4 : at8 d 8 = (u64Bytes st.weak).toList) (h5 : at8 d 16 = i64Bytes st.flag)
    (hst : st = c.header ((TFv.kids fs).map (·.2)) 0) (hf : FieldsV A (fs.map (TFv.fv fun t A => Rep.rcSubtree c rep (some (k, a)) A t)) ids (d.drop 24))
    (hpl : at8 (d.drop 24) (c.parentOff - 24) = optPtrBytes p) (hx : ∀ ids, FieldsV A (TFv.pays fs) ids (d.drop 24) → rep A x ids (d.drop 24)) :
    ∃ ids', ids'.Perm (k :: ids) ∧ Rep.rcSubtree c rep p A (.node x ((TFv.kids fs).map (·.2))) ids' (optPtrBytes (some (k, a))) := by
  obtain ⟨i₀, i₁, ts, g1, g2, g3, g4, g5, g6⟩ := forest_of_fields hp hf
  have e : ∀ o, at8 (d.drop 24) o = at8 d (24 + o) := fun o => by simp only [at8, List.drop_drop]
  have hl : ts.length = (TFv.kids fs).length := by simpa using congrArg List.length g3
  refine ⟨k :: (i₀ ++ i₁), (g1.symm.cons _), .node ⟨k, a, st, x⟩ ts, by rw [KTree.map_node, g3], rfl, ⟨i₀, i₁, rfl, by simp [hk, hl],
    ⟨d, h0, h1, h2, h3, h4, h5, hx _ g2, ?_⟩, g4⟩, ?_, g5⟩
  · intro l hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · rw [e, Nat.add_sub_cancel' hpo] at hpl; exact hpl
    · rw [hk, show (TFv.kids fs).map (24 + ·.1) = ((TFv.kids fs).map (·.1)).map (24 + ·) by rw [List.map_map]; rfl, List.zip_map_left] at hl'
      obtain ⟨l', h', rfl⟩ := List.mem_map.mp hl'
      have := g6 l' h'
      rwa [e] at this
  · have hkc : kidCount ((TFv.kids fs).map (·.2)) = kidCount ts := by
      rw [← g3, kidCount, List.countP_map]; exact List.countP_congr fun t _ => by simp
    rw [hst, RcTreeCfg.header, RcTreeCfg.header, hkc]
    simp

/-- The fields of a node from its children. -/
theorem fields_of_forest {bs : Bytes} {i₀ : List Nat} : ∀ {fs : List (TFv α)} {ts : List (KTree (TNode α))} {i₀ i₁ : List Nat}, TFv.Ptrs fs →
    ts.map (KTree.map (·.val)) = (TFv.kids fs).map (·.2) → FieldsV A (TFv.pays fs) i₀ bs → RcForest c rep A p ts i₁ →
    (∀ l ∈ ((TFv.kids fs).map (·.1)).zip (ts.map KTree.root), at8 bs l.1 = optPtrBytes l.2) →
    ∃ ids, ids.Perm (i₀ ++ i₁) ∧ FieldsV A (fs.map (TFv.fv fun t A => Rep.rcTreeQ c rep p A t)) ids bs
  | [], [], _, _, _, _, h1, h2, _ => ⟨[], by rw [show _ = [] from h1, show _ = [] from h2]; exact .refl _, rfl⟩
  | [], _ :: _, _, _, _, h, _, _, _ => by simp [TFv.kids] at h
  | .pay f :: fs, ts, _, i₁, hp, h, ⟨j₁, j₂, e, h1, h1'⟩, h2, h3 => by
    obtain ⟨ids, g1, g2⟩ := fields_of_forest (i₀ := i₀) hp.tail h h1' h2 h3
    exact ⟨j₁ ++ ids, by rw [e, List.append_assoc]; exact g1.append_left _, j₁, ids, rfl, h1, g2⟩
  | .kid off τ t :: fs, [], _, _, _, h, _, _, _ => by simp [TFv.kids] at h
  | .kid off τ t :: fs, t' :: ts, i₀, _, hp, h, h1, ⟨j₁, j₂, e, h2, h2'⟩, h3 => by
    simp only [TFv.kids, List.map_cons, List.cons.injEq] at h
    simp only [TFv.kids, List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h3
    obtain ⟨ids, g1, g2⟩ := fields_of_forest (i₀ := i₀) hp.tail h.2 h1 h2' h3.2
    refine ⟨j₁ ++ ids, by rw [e]; exact (g1.append_left _).trans (perm_swap3 _ _ _), j₁, ids, rfl, ⟨t', h.1, ?_, h2⟩, g2⟩
    simp only [TFv.fv, hp off τ t (by simp)]
    exact h3.1

/-- **A node of a tree as its fields** (whatever its header is), for the decoder. -/
theorem fields_of_tree {fs : List (TFv α)} {x : α} {ids : List Nat} {bs : Bytes} (hp : TFv.Ptrs fs)
    (hk : c.kidOffs = (TFv.kids fs).map (24 + ·.1)) (hpo : 24 ≤ c.parentOff)
    (hx : ∀ A ids bs, rep A x ids bs → FieldsV A (TFv.pays fs) ids bs) (h : Rep.rcTreeQ c rep p A (.node x ((TFv.kids fs).map (·.2))) ids bs) :
    ∃ (k : Nat) (a : Int) (d : Bytes) (st : RcState) (i : List Nat), ids.Perm (k :: i) ∧ bs = optPtrBytes (some (k, a)) ∧
      A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ BoxAddr a c.size ∧ d.length = c.size ∧ at8 d 0 = (u64Bytes st.strong).toList ∧
      at8 d 8 = (u64Bytes st.weak).toList ∧ at8 d 16 = i64Bytes st.flag ∧
      FieldsV A (fs.map (TFv.fv fun t A => Rep.rcTreeQ c rep (some (k, a)) A t)) i (d.drop 24) ∧
      at8 (d.drop 24) (c.parentOff - 24) = optPtrBytes p := by
  obtain ⟨t', h1, h2, h3⟩ := h
  cases t' with
  | null => simp at h1
  | node n ts =>
    rw [KTree.map_node] at h1
    injection h1 with h1 h1'
    obtain ⟨i₀, i₁, rfl, hl, ⟨d, g0, g1, g2, g3, g4, g5, g6, g7⟩, hs⟩ := h3
    have e : ∀ o, at8 (d.drop 24) o = at8 d (24 + o) := fun o => by simp only [at8, List.drop_drop]
    obtain ⟨i, p1, p2⟩ := fields_of_forest (i₀ := i₀) hp h1' (hx _ _ _ (h1 ▸ g6)) hs (bs := d.drop 24) (fun l hl' => by
      rw [e]
      refine g7 (24 + l.1, l.2) (List.mem_cons_of_mem _ ?_)
      rw [hk, show (TFv.kids fs).map (24 + ·.1) = ((TFv.kids fs).map (·.1)).map (24 + ·) by rw [List.map_map]; rfl, List.zip_map_left]
      exact List.mem_map.mpr ⟨l, hl', rfl⟩)
    refine ⟨n.id, n.addr, d, n.st, i, p1.symm.cons _, h2, g0, g1, g2, g3, g4, g5, p2, ?_⟩
    rw [e, Nat.add_sub_cancel' hpo]
    exact g7 _ List.mem_cons_self

end

end MiniRust.Entry
