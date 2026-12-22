import MiniRustLean.Library.RcDrop

/-!
# The drop of shared chains and trees, from their layouts

`Library/RcDrop.lean`'s theorem, on memories that the layout predicates describe (`Proof/LayoutRc.lean`,
`Proof/LayoutRcTree.lean`):

* `HasCounts`: a memory with the counts `st` is `recount K st` of itself (`RcGlue.drop`, `RcGlue.dropRc`);
* `isNode_of_rcNode`, `isNode_of_rcLinked`: the links of one node that dies, as a caller's own proof knows them;
* `RcChainAt.drop_shared`, `RcTreeAt.drop_shared`: a handle outside a chain or a tree dropped while others keep its node:
  the same chain or tree, without that handle;
* `RcChainAt.drop_prefix`: the last handle of a chain's first node dropped: the nodes up to one that another handle
  keeps are deallocated (all of them if there is none), with or without back links.
-/

namespace MiniRust.Library
open MiniRust

theorem recount_append {K : List Nat} (st : Nat → Nat × Nat) {A : List Allocation} (L : List Allocation) (h : ∀ k ∈ K, k < A.length) :
    recount K st (A ++ L) = recount K st A ++ L := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < A.length
  · rw [getElem?_recount, List.getElem?_append_left hi, List.getElem?_append_left (by simpa using hi), getElem?_recount]
  · rw [getElem?_recount_of_not_mem _ _ (fun hk => hi (h i hk)), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by simp; omega), length_recount]

/-- The counts of a header. -/
def _root_.MiniRust.RcState.counts (s : RcState) : Nat × Nat := (s.strong, s.weak)

/-- The header with other counts. -/
def _root_.MiniRust.RcState.recount (s : RcState) (c : Nat × Nat) : RcState := ⟨c.1, c.2, s.flag⟩

theorem HasCounts.mono {st : Nat → Nat × Nat} {A : List Allocation} {K K' : List Nat} (h : HasCounts st A K) (hs : ∀ k ∈ K', k ∈ K) :
    HasCounts st A K' := fun k hk => h k (hs k hk)

theorem HasCounts.append {st : Nat → Nat × Nat} {A : List Allocation} {K : List Nat} (h : HasCounts st A K) (L : List Allocation) :
    HasCounts st (A ++ L) K := fun k hk => by
  obtain ⟨d, a, h0, h1⟩ := h k hk
  exact ⟨d, a, getElem?_append_of_some h0, h1⟩

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {fo : List (Nat × Bool)} {sI : Nat} {nR nO nW : FnName}

/-- **The drop of a link** (an `Option<Rc<_>>`, an `Option<Weak<_>>`) from a memory `A` with the counts `st`. -/
theorem RcGlue.drop (G : RcGlue o prog gp fp vp fo sI nR nO nW) (t : RcDrop) {K : List Nat} {st : Nat → Nat × Nat} {A : List Allocation}
    (hC : HasCounts st A K) (hA : t.At fo sI A) (hok : t.Ok st) (hK : ∀ k, k ∈ t.strong ∨ k ∈ t.weaks → k ∈ K)
    {kx : Nat} {ax : Int} {kd : AllocationKind} {dl dr : Bytes}
    (hX : A[kx]? = some ⟨(dl ++ optPtrBytes t.ptr ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hkx : kx ∉ t.owns) (hx : kx ∈ K → 16 ≤ dl.length)
    (hw : t.isWeak = true → true ∈ fo.map (·.2) ∧ ∀ q ∈ t.ptr, q.1 ≠ kx) :
    DropsTo o prog gp fp vp (if t.isWeak then nW else nO) kx (ax + dl.length) A
      (recount K (RcDrop.after st t.strong t.weaks) A) := by
  have hl : ∀ k ∈ K, (st k).2 ≠ 0 := fun k hk => by obtain ⟨_, _, _, h, _⟩ := hC k hk; exact h
  have := drop_handle G t K st A kx ax kd dl dr hw hA hok hK (fun k hk => hl k (hK k (.inl hk))) (by rw [hC.recount_self]; exact hX) hdl hax hkx
    fun h => ⟨hx h, hl kx h⟩
  rwa [hC.recount_self] at this

/-- The same for an `Rc<_>` that is not an option (an argument, a local), `t` a `held` or an `own`. -/
theorem RcGlue.dropRc (G : RcGlue o prog gp fp vp fo sI nR nO nW) (t : RcDrop) {k : Nat} {a : Int} (hp : t.ptr = some (k, a)) (hw : t.isWeak = false)
    {K : List Nat} {st : Nat → Nat × Nat} {A : List Allocation}
    (hC : HasCounts st A K) (hA : t.At fo sI A) (hok : t.Ok st) (hK : ∀ k, k ∈ t.strong ∨ k ∈ t.weaks → k ∈ K)
    {kx : Nat} {ax : Int} {kd : AllocationKind} {dl dr : Bytes}
    (hX : A[kx]? = some ⟨(dl ++ ptrBytes k a ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hkx : kx ∉ t.owns) (hx : kx ∈ K → 16 ≤ dl.length) :
    DropsTo o prog gp fp vp nR kx (ax + dl.length) A (recount K (RcDrop.after st t.strong t.weaks) A) := by
  have hl : ∀ k ∈ K, (st k).2 ≠ 0 := fun k hk => by obtain ⟨_, _, _, h, _⟩ := hC k hk; exact h
  cases t with
  | null => simp [RcDrop.ptr] at hp
  | weak p => simp [RcDrop.isWeak] at hw
  | held k' a' =>
    obtain ⟨rfl, rfl⟩ : k' = k ∧ a' = a := by simpa [RcDrop.ptr] using hp
    have hk := hK k' (by simp [RcDrop.strong])
    have hc : RcDrop.Fits 0 1 0 (st k') := by simpa [RcDrop.owns, RcDrop.strong, RcDrop.weaks] using hok k' (by simp [RcDrop.strong])
    have := drop_held G hA hk (hc.2.2.1 rfl (Nat.le_refl 1)) hc.2.2.2.2.2.1 (hl _ hk) (kx := kx) (dl := dl) (dr := dr) (by rw [hC.recount_self]; exact hX) hdl hax
      fun h => ⟨hx h, hl kx h⟩
    rwa [hC.recount_self] at this
  | own k' a' fs =>
    obtain ⟨rfl, rfl⟩ : k' = k ∧ a' = a := by simpa [RcDrop.ptr] using hp
    have := drop_own G k' a' fs K st A kx ax kd dl dr hA hok hK (fun k hk => hl k (hK k (.inl hk))) (by rw [hC.recount_self]; exact hX) hdl hax hkx
    rwa [hC.recount_self] at this
end

/-! ## Nodes -/

section
variable {α : Type} {c : RcCfg} {r : Rep α}

theorem isNode_of_rcNode {A : List Allocation} {k : Nat} {a : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (h : RcNode c r A k a s x nx pv ids) : ∃ d, IsNode c.size A k a d ∧ at8 d c.nextOff = optPtrBytes nx ∧
      ∀ o, c.prevOff = some o → at8 d o = optPtrBytes pv := by
  obtain ⟨d, h0, h1, h2, -, -, -, -, h7, h8⟩ := h
  exact ⟨d, ⟨h0, h2, h1⟩, h7, h8⟩

/-- A node after a change of counts: the same node, its header with them; its payload must not reach a changed node. -/
theorem _root_.MiniRust.RcNode.recount (hr : r.Good) {A : List Allocation} {K : List Nat} {f : Nat → Nat × Nat} {k : Nat} {a : Int} {s : RcState} {x : α}
    {nx pv : Option (Nat × Int)} {ids : List Nat} (h : RcNode c r A k a s x nx pv ids) (hf : k ∈ K → (f k).2 ≠ 0) (hi : ∀ i ∈ ids, i ∉ K)
    (hv : 16 ≤ c.valOff) (hn : 16 ≤ c.nextOff) (hp : ∀ o, c.prevOff = some o → 16 ≤ o) :
    RcNode c r (recount K f A) k a (if k ∈ K then s.recount (f k) else s) x nx pv ids := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h6' := hr.local_ _ _ _ _ _ (fun i hi' => getElem?_recount_of_not_mem f A (hi i hi')) h6
  by_cases hk : k ∈ K
  · by_cases hs : 16 ≤ d.length
    · refine ⟨countBytes (f k) d, ?_, h1, by rw [countBytes_length _ hs, h2], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [getElem?_recount, h0, hk, withCounts, hf hk]
      · simp [hk, at8, countBytes, RcState.recount, List.take_append_of_le_length, u64Bytes_size, List.take_of_length_le]
      · simp only [hk, ite_true, at8, countBytes, RcState.recount]
        rw [List.drop_left' (by simp [u64Bytes_size]), List.take_left' (by simp [u64Bytes_size])]
      · rw [at8_countBytes _ _ (Nat.le_refl 16), h5]; simp [hk, RcState.recount]
      · rw [drop_countBytes _ _ hv]; exact h6'
      · rw [at8_countBytes _ _ hn, h7]
      · exact fun o ho => by rw [at8_countBytes _ _ (hp o ho), h8 o ho]
    · have := congrArg List.length h5
      rw [at8, List.drop_eq_nil_of_le (by omega)] at this
      simp [i64Bytes_length] at this
  · rw [ite_eq_right hk]
    exact ⟨d, by rw [getElem?_recount_of_not_mem _ _ hk]; exact h0, h1, h2, h3, h4, h5, h6', h7, h8⟩

/-- **A chain after a change of counts** of some of its nodes (`K`, none of them in a payload's footprint). -/
theorem _root_.MiniRust.Seg.recount (hr : r.Good) {K : List Nat} {f : Nat → Nat × Nat}
    (hv : 16 ≤ c.valOff) (hn : 16 ≤ c.nextOff) (hp : ∀ o, c.prevOff = some o → 16 ≤ o) {st : Nat → RcState} {A : List Allocation} :
    ∀ {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List α} {q : Option (Nat × Int)} {ids : List Nat},
      Seg c r A st pv ns xs q ids → ids.Nodup → (∀ i ∈ ids, i ∈ K → i ∈ ns.map (·.1) ∧ (f i).2 ≠ 0) →
      Seg c r (recount K f A) (fun k => if k ∈ K then (st k).recount (f k) else st k) pv ns xs q ids
  | _, [], [], _, _, h, _, _ => h
  | _, (k, a) :: ns, x :: xs, q, _, ⟨i₀, i₁, rfl, h1, h2⟩, hnd, hK => by
    simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    obtain ⟨⟨n0, n1⟩, n2, n3, n4⟩ := hnd
    have hsub : ∀ i ∈ ns.map (·.1), i ∈ i₁ := fun i hi => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi; exact h2.nodes_sub n hn
    refine ⟨i₀, i₁, rfl, h1.recount hr (fun hk => (hK k List.mem_cons_self hk).2) (fun i hi hk => ?_) hv hn hp,
      Seg.recount hr hv hn hp h2 n3 fun i hi hk => ?_⟩
    · have := (hK i (by simp [hi]) hk).1
      simp only [List.map_cons, List.mem_cons] at this
      rcases this with rfl | this
      · exact n0 hi
      · exact n4 i hi i (hsub i this) rfl
    · obtain ⟨h3, h4⟩ := hK i (by simp [hi]) hk
      simp only [List.map_cons, List.mem_cons] at h3
      rcases h3 with rfl | h3
      · exact absurd hi n1
      · exact ⟨h3, h4⟩
  | _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _ :: _, [], _, _, h, _, _ => h.elim

/-- The counts of a chain's nodes are in memory. -/
theorem hasCounts_of_rcChain {A : List Allocation} {st : Nat → RcState} {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List α}
    {q : Option (Nat × Int)} {ids : List Nat} (h : Seg c r A st pv ns xs q ids) (hw : ∀ n ∈ ns, (st n.1).weak ≠ 0) :
    HasCounts (fun k => (st k).counts) A (ns.map (·.1)) := by
  intro k hk
  obtain ⟨⟨k, a⟩, hn, rfl⟩ := List.mem_map.mp hk
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hn
  obtain ⟨x, _, _, _, _, _, _, ⟨d, h0, h1, h2, h3, h4, -⟩, _⟩ := Seg.get h hi
  exact ⟨d, a, h0, hw _ hn, h3, h4⟩

/-- Every node of a tree that changes its counts. -/
def recountTree (K : List Nat) (f : Nat → Nat × Nat) (n : TNode α) : TNode α := if n.id ∈ K then { n with st := n.st.recount (f n.id) } else n

theorem recountTree_id (K : List Nat) (f : Nat → Nat × Nat) (n : TNode α) : (recountTree K f n).id = n.id := by
  unfold recountTree; split <;> rfl

theorem recountTree_root (K : List Nat) (f : Nat → Nat × Nat) (t : KTree (TNode α)) : (t.map (recountTree K f)).root = t.root := by
  cases t with
  | null => rfl
  | node n ks => simp only [KTree.map_node, KTree.root, recountTree]; split <;> rfl

theorem isNode_of_rcLinked {size : Nat} {A : List Allocation} {n : TNode α} {links : List (Nat × Option (Nat × Int))} {ids : List Nat}
    (h : RcLinked size r A n links ids) : ∃ d, IsNode size A n.id n.addr d ∧ ∀ l ∈ links, at8 d l.1 = optPtrBytes l.2 := by
  obtain ⟨d, h0, h1, h2, -, -, -, -, h7⟩ := h
  exact ⟨d, ⟨h0, h2, h1⟩, h7⟩

/-- A tree's node after a change of counts. -/
theorem _root_.MiniRust.RcLinked.recount (hr : r.Good) {size : Nat} {A : List Allocation} {K : List Nat} {f : Nat → Nat × Nat} {n : TNode α}
    {links : List (Nat × Option (Nat × Int))} {ids : List Nat} (h : RcLinked size r A n links ids) (hf : n.id ∈ K → (f n.id).2 ≠ 0)
    (hi : ∀ i ∈ ids, i ∉ K) (hl : ∀ l ∈ links, 16 ≤ l.1) : RcLinked size r (recount K f A) (recountTree K f n) links ids := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h6' := hr.local_ _ _ _ _ _ (fun i hi' => getElem?_recount_of_not_mem f A (hi i hi')) h6
  by_cases hk : n.id ∈ K
  · by_cases hs : 16 ≤ d.length
    · simp only [recountTree, hk, ite_true]
      refine ⟨countBytes (f n.id) d, ?_, h1, by rw [countBytes_length _ hs, h2], ?_, ?_, ?_, ?_, ?_⟩
      · simp [getElem?_recount, h0, hk, withCounts, hf hk]
      · simp [at8, countBytes, RcState.recount, List.take_append_of_le_length, u64Bytes_size, List.take_of_length_le]
      · simp only [at8, countBytes, RcState.recount]
        rw [List.drop_left' (by simp [u64Bytes_size]), List.take_left' (by simp [u64Bytes_size])]
      · rw [at8_countBytes _ _ (Nat.le_refl 16), h5]; rfl
      · rw [drop_countBytes _ _ (by omega)]; exact h6'
      · exact fun l hl' => by rw [at8_countBytes _ _ (hl l hl'), h7 l hl']
    · have := congrArg List.length h5
      rw [at8, List.drop_eq_nil_of_le (by omega)] at this
      simp [i64Bytes_length] at this
  · simp only [recountTree, hk, ite_false]
    exact ⟨d, by rw [getElem?_recount_of_not_mem _ _ hk]; exact h0, h1, h2, h3, h4, h5, h6', h7⟩

theorem RcTreeCfg_links_recount {c : RcTreeCfg} (K : List Nat) (f : Nat → Nat × Nat) (p : Option (Nat × Int)) (ks : List (KTree (TNode α))) :
    c.links p (ks.map (KTree.map (recountTree K f))) = c.links p ks := by
  simp only [RcTreeCfg.links, List.map_map]
  congr 2; exact List.map_congr_left fun t _ => recountTree_root K f t

mutual
/-- **A tree after a change of counts** of some of its nodes (`K`, none of them in a payload's footprint). -/
theorem _root_.MiniRust.RcTree.recount (hr : r.Good) {c : RcTreeCfg} (ho : ∀ o ∈ c.parentOff :: c.kidOffs, 16 ≤ o) {K : List Nat} {f : Nat → Nat × Nat}
    {A : List Allocation} : ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat}, RcTree c r A p t ids → ids.Nodup →
      (∀ i ∈ ids, i ∈ K → i ∈ t.labels.map (·.id) ∧ (f i).2 ≠ 0) → RcTree c r (recount K f A) p (t.map (recountTree K f)) ids
  | .null, _, _, h, _, _ => h
  | .node n ks, p, _, ⟨i₀, i₁, rfl, hl, h1, h2⟩, hnd, hK => by
    simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    obtain ⟨⟨n0, n1⟩, n2, n3, n4⟩ := hnd
    have hsub := h2.nodes_sublist.subset
    rw [KTree.map_node]
    refine ⟨i₀, i₁, by rw [recountTree_id], by simpa using hl, ?_, ?_⟩
    · rw [RcTreeCfg_links_recount]
      refine h1.recount hr (fun hk => (hK _ List.mem_cons_self hk).2) (fun i hi hk => ?_) fun l hl => ?_
      · have := (hK i (by simp [hi]) hk).1
        simp only [KTree.labels, List.map_cons, List.mem_cons] at this
        rcases this with rfl | this
        · exact n0 hi
        · exact n4 i hi i (hsub this) rfl
      · simp only [RcTreeCfg.links, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ho _ (by simp)
        · exact ho _ (List.mem_cons_of_mem _ (List.of_mem_zip hl).1)
    · have := RcForest.recount hr ho h2 n3 fun i hi hk => by
        obtain ⟨h3, h4⟩ := hK i (by simp [hi]) hk
        simp only [KTree.labels, List.map_cons, List.mem_cons] at h3
        rcases h3 with rfl | h3
        · exact absurd hi n1
        · exact ⟨h3, h4⟩
      rw [recountTree_id, show (recountTree K f n).addr = n.addr by unfold recountTree; split <;> rfl]
      exact this
/-- The same for the children of a node. -/
theorem _root_.MiniRust.RcForest.recount (hr : r.Good) {c : RcTreeCfg} (ho : ∀ o ∈ c.parentOff :: c.kidOffs, 16 ≤ o) {K : List Nat} {f : Nat → Nat × Nat}
    {A : List Allocation} : ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat}, RcForest c r A p ts ids → ids.Nodup →
      (∀ i ∈ ids, i ∈ K → i ∈ (KTree.labelsL ts).map (·.id) ∧ (f i).2 ≠ 0) → RcForest c r (recount K f A) p (ts.map (KTree.map (recountTree K f))) ids
  | [], _, _, h, _, _ => h
  | t :: ts, p, _, ⟨i₁, i₂, rfl, h1, h2⟩, hnd, hK => by
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
    refine ⟨i₁, i₂, rfl, RcTree.recount hr ho h1 n1 fun i hi hk => ?_, RcForest.recount hr ho h2 n2 fun i hi hk => ?_⟩ <;>
      obtain ⟨h3, h4⟩ := hK i (by simp [hi]) hk <;> refine ⟨?_, h4⟩ <;>
      rw [KTree.labelsL, List.map_append, List.mem_append] at h3 <;> rcases h3 with h3 | h3
    · exact h3
    · exact absurd rfl (n3 i hi i (h2.nodes_sublist.subset h3))
    · exact absurd rfl (n3 i (h1.nodes_sublist.subset h3) i hi)
    · exact h3
end

mutual
theorem counted_recount {c : RcTreeCfg} {K : List Nat} {f : Nat → Nat × Nat} {ext ext' : List Nat} : ∀ {t : KTree (TNode α)}, t.Counted c ext →
    (∀ m ∈ t.labels, (m.id ∈ K → f m.id = ((m.st.strong - ext.count m.id) + ext'.count m.id, m.st.weak)) ∧ (m.id ∉ K → ext'.count m.id = ext.count m.id)) →
    (t.map (recountTree K f)).Counted c ext'
  | .null, _, _ => trivial
  | .node n ks, ⟨h1, h2⟩, h => by
    refine ⟨?_, ?_⟩
    · have hk : kidCount (KTree.mapL (recountTree K f) ks) = kidCount ks := by
        rw [KTree.mapL_eq, kidCount, kidCount, List.countP_map]; exact List.countP_congr fun t _ => by simp
      obtain ⟨h3, h4⟩ := h n (by simp [KTree.labels])
      rw [recountTree_id]
      simp only [RcTreeCfg.header, hk] at h1 ⊢
      by_cases hk : n.id ∈ K
      · simp only [recountTree, hk, ite_true, RcState.recount, h3 hk, h1, RcState.mk.injEq, and_true]; omega
      · simp only [recountTree, hk, ite_false, h1, h4 hk]
    · exact countedL_recount h2 fun m hm => h m (by simp [KTree.labels, hm])
theorem countedL_recount {c : RcTreeCfg} {K : List Nat} {f : Nat → Nat × Nat} {ext ext' : List Nat} : ∀ {ts : List (KTree (TNode α))}, KTree.CountedL c ext ts →
    (∀ m ∈ KTree.labelsL ts, (m.id ∈ K → f m.id = ((m.st.strong - ext.count m.id) + ext'.count m.id, m.st.weak)) ∧ (m.id ∉ K → ext'.count m.id = ext.count m.id)) →
    KTree.CountedL c ext' (KTree.mapL (recountTree K f) ts)
  | [], _, _ => trivial
  | t :: ts, ⟨h1, h2⟩, h => ⟨counted_recount h1 fun m hm => h m (by simp [KTree.labelsL, hm]), countedL_recount h2 fun m hm => h m (by simp [KTree.labelsL, hm])⟩
end

mutual
theorem tree_node_mem {c : RcTreeCfg} {A : List Allocation} {ext : List Nat} : ∀ {t : KTree (TNode α)} {p : Option (Nat × Int)} {ids : List Nat}, RcTree c r A p t ids →
    t.Counted c ext → ∀ m ∈ t.labels, ∃ (ks : List (KTree (TNode α))) (p : Option (Nat × Int)) (i : List Nat), RcLinked c.size r A m (c.links p ks) i ∧ m.st = c.header ks (ext.count m.id) ∧ ks.length = c.kidOffs.length
  | .null, _, _, _, _, _, hm => by simp [KTree.labels] at hm
  | .node n ks, p, _, ⟨i₀, i₁, _, hl, h1, h2⟩, ⟨h3, h4⟩, m, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨ks, p, i₀, h1, h3, hl⟩
    · exact forest_node_mem h2 h4 m hm
theorem forest_node_mem {c : RcTreeCfg} {A : List Allocation} {ext : List Nat} : ∀ {ts : List (KTree (TNode α))} {p : Option (Nat × Int)} {ids : List Nat}, RcForest c r A p ts ids →
    KTree.CountedL c ext ts → ∀ m ∈ KTree.labelsL ts, ∃ (ks : List (KTree (TNode α))) (p : Option (Nat × Int)) (i : List Nat), RcLinked c.size r A m (c.links p ks) i ∧ m.st = c.header ks (ext.count m.id) ∧ ks.length = c.kidOffs.length
  | [], _, _, _, _, _, hm => by simp [KTree.labelsL] at hm
  | t :: ts, p, _, ⟨i₁, i₂, _, h1, h2⟩, ⟨h3, h4⟩, m, hm => by
    rcases List.mem_append.mp hm with hm | hm
    · exact tree_node_mem h1 h3 m hm
    · exact forest_node_mem h2 h4 m hm
end

theorem eq_of_nodup_ids : ∀ {l : List (TNode α)}, (l.map (·.id)).Nodup → ∀ {n m : TNode α}, n ∈ l → m ∈ l → n.id = m.id → n = m
  | [], _, _, _, hn, _, _ => by simp at hn
  | x :: l, h, n, m, hn, hm, e => by
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hn with rfl | hn' <;> rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem (f := (·.id)) hm') h.1
    · exact absurd (e ▸ (List.mem_map_of_mem (f := (·.id)) hn' : n.id ∈ l.map (·.id))) h.1
    · exact eq_of_nodup_ids h.2 hn' hm' e

/-- The counts of a tree's nodes are in memory. -/
theorem hasCounts_of_rcTree {c : RcTreeCfg} {A : List Allocation} {p : Option (Nat × Int)} {t : KTree (TNode α)} {ext ids : List Nat} (h : RcTreeAt c r A p t ext ids)
    {st : Nat → Nat × Nat} (hst : ∀ m ∈ t.labels, st m.id = m.st.counts) : HasCounts st A (t.labels.map (·.id)) := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  obtain ⟨_, _, _, ⟨d, h0, -, -, h3, h4, -⟩, h5, -⟩ := tree_node_mem h.1 h.2 m hm
  exact ⟨d, _, h0, by rw [hst m hm, RcState.counts, h5, RcTreeCfg.header]; simp, by rw [hst m hm]; exact h3, by rw [hst m hm]; exact h4⟩

/-- **A handle of a tree's node `m` outside the tree dropped**: the node stays (its parent's link, or the root's holder, keeps it),
and the tree is the same, without the handle. With `RcGlue.drop` and `RcGlue.dropRc` at `t := .held m.id m.addr` and
`K := [m.id]`. -/
theorem _root_.MiniRust.RcTreeAt.drop_shared {fo : List (Nat × Bool)} (hr : r.Good) {c : RcTreeCfg} (ho : ∀ o ∈ c.parentOff :: c.kidOffs, 16 ≤ o) {A : List Allocation}
    {p : Option (Nat × Int)} {t : KTree (TNode α)} {m : TNode α} {ext ids : List Nat} (hnd : ids.Nodup)
    (h : RcTreeAt c r A p t (m.id :: ext) ids) (hm : m ∈ t.labels) (hb : ext.length + c.kidOffs.length + 2 < 18446744073709551616) :
    HasCounts (fun _ => m.st.counts) A [m.id] ∧ (RcDrop.held m.id m.addr).At fo c.size A ∧ (RcDrop.held m.id m.addr).Ok (fun _ => m.st.counts) ∧
      RcTreeAt c r (recount [m.id] (RcDrop.after (fun _ => m.st.counts) [m.id] []) A) p
        (t.map (recountTree [m.id] (RcDrop.after (fun _ => m.st.counts) [m.id] []))) ext ids := by
  obtain ⟨ks, p', i, hN, hs, hkl⟩ := tree_node_mem h.1 h.2 m hm
  have hnd' : (t.labels.map (·.id)).Nodup := h.1.nodes_sublist.nodup hnd
  have hkc : kidCount ks ≤ c.kidOffs.length := hkl ▸ List.countP_le_length
  have hce := List.count_le_length (a := m.id) (l := ext)
  have hS : m.st.strong = 2 + ext.count m.id + (if c.weak then 0 else kidCount ks) := by rw [hs, RcTreeCfg.header]; simp; omega
  have hW : m.st.weak = 1 + (if c.weak then kidCount ks else 0) := by rw [hs, RcTreeCfg.header]
  have hS' : 1 < m.st.strong ∧ m.st.strong < 18446744073709551616 ∧ 1 ≤ m.st.weak ∧ m.st.weak < 18446744073709551616 := by
    rw [hS, hW]; split <;> omega
  obtain ⟨d, h0, h1, h2, h3, h4, -⟩ := id hN
  refine ⟨?_, ⟨d, h0, h2, h1⟩, ?_, h.1.recount hr ho hnd fun i _ hi => ?_, counted_recount h.2 fun n hn => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · intro k hk
    obtain rfl : k = m.id := by simpa using hk
    exact ⟨d, _, h0, by simp only [RcState.counts]; omega, h3, h4⟩
  · intro j hj
    obtain rfl : j = m.id := by simpa [RcDrop.strong, RcDrop.weaks] using hj
    simp [RcDrop.owns, RcDrop.strong, RcDrop.weaks, RcDrop.Fits, RcState.counts, hS'.1, hS'.2.1, hS'.2.2.2]
  · obtain rfl : i = m.id := by simpa using hi
    exact ⟨List.mem_map_of_mem (f := (·.id)) hm, by simp only [RcDrop.after, RcState.counts, List.count_nil]; omega⟩
  · have hk : n.id = m.id := by simpa using hk
    obtain rfl : n = m := eq_of_nodup_ids hnd' hn hm hk
    simp only [RcDrop.after, RcState.counts, List.count_cons_self, List.count_nil, Prod.mk.injEq]; omega
  · rw [List.count_cons_of_ne]; simpa [eq_comm] using hk

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {fo : List (Nat × Bool)} {nR nO nW : FnName}

/-- **A handle of a chain that others keep alive**: what the drop needs, and the same chain without the handle. With
`RcGlue.drop` and `RcGlue.dropRc` at `t := .held k a` and `K := [k]`. -/
theorem _root_.MiniRust.RcChainAt.drop_shared (hr : r.Good) (hv : 16 ≤ c.valOff) (hn : 16 ≤ c.nextOff) (hp : ∀ o, c.prevOff = some o → 16 ≤ o)
    {A : List Allocation} {circ : Bool} {ns : List (Nat × Int)} {xs : List α} {ext ids : List Nat} {k : Nat} {a : Int} (hnd : ids.Nodup)
    (h : RcChainAt c r A circ ns xs (k :: ext) ids) (hk : (k, a) ∈ ns) (hs : k ∈ ext ∨ k ∈ linkTargets ns (if circ then ns.head? else none))
    (hb : (linkTargets ns (if circ then ns.head? else none) ++ k :: ext).length < 18446744073709551616) (hbn : ns.length + 1 < 18446744073709551616) :
    ∃ st : Nat → Nat × Nat, HasCounts st A [k] ∧ (RcDrop.held k a).At fo c.size A ∧ (RcDrop.held k a).Ok st ∧
      RcChainAt c r (recount [k] (RcDrop.after st [k] []) A) circ ns xs ext ids := by
  obtain ⟨st, h1, h2, h3⟩ := h
  have hst := h3 _ hk
  simp only at hst
  have hC := hasCounts_of_rcChain h2 fun n hn => by rw [h3 n hn]; simp
  have hc1 : 1 < (st k).strong := by
    rw [hst]; simp only [List.count_append, List.count_cons_self]
    rcases hs with hs | hs <;> have := List.count_pos_iff.mpr hs <;> omega
  have hc2 : (st k).strong < 18446744073709551616 := by
    rw [hst]; exact Nat.lt_of_le_of_lt List.count_le_length hb
  have hc3 : (st k).weak < 18446744073709551616 := by
    rw [hst]
    have h0 : (prevTargets c ns (if circ then ns.getLast? else none)).length ≤ ns.length := by
      simp only [prevTargets]
      split
      · cases circ
        · simp
        · cases ns with
          | nil => simp
          | cons n ns => simp [List.getLast?_eq_some_getLast]
      · simp
    have := List.count_le_length (a := k) (l := prevTargets c ns (if circ then ns.getLast? else none))
    simp only; omega
  refine ⟨fun k => (st k).counts, hC.mono (by simpa using ⟨a, hk⟩), ?_, ?_,
    fun j => if j ∈ [k] then (st j).recount (RcDrop.after (fun k => (st k).counts) [k] [] j) else st j, h1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    obtain ⟨_, _, _, _, _, _, _, hN, _⟩ := Seg.get h2 hi
    obtain ⟨d, hd, -⟩ := isNode_of_rcNode hN
    exact ⟨d, hd⟩
  · intro j hj
    obtain rfl : j = k := by simpa [RcDrop.strong, RcDrop.weaks] using hj
    simp [RcDrop.owns, RcDrop.strong, RcDrop.weaks, RcDrop.Fits, RcState.counts, hc1, hc2, hc3]
  · exact h2.recount hr hv hn hp hnd fun i _ hi => by
      obtain rfl : i = k := by simpa using hi
      exact ⟨List.mem_map_of_mem (f := (·.1)) hk, by simp [RcDrop.after, RcState.counts, hst]⟩
  · intro n hn'
    have h4 := h3 n hn'
    by_cases hnk : n.1 = k
    · simp only [hnk, List.mem_singleton, ite_true, RcState.recount, RcDrop.after, RcState.counts, List.count_cons_self, List.count_nil,
        hst, List.count_append]
      simp only [RcState.mk.injEq, and_true]; omega
    · simp only [List.mem_singleton, hnk, ite_false, h4, List.count_append, List.count_cons, Ne.symm hnk, beq_iff_eq, Nat.add_zero]

/-! ## The last handle of a chain -/

/-- The fields of a chain's node that need a drop: `next`, and the back link if there is one, in the order of the struct
(`pf`: the back link first). -/
def _root_.MiniRust.RcCfg.links (c : RcCfg) (pf : Bool) : List (Nat × Bool) :=
  match c.prevOff with
  | none => [(c.nextOff - 24, false)]
  | some p => if pf then [(p - 24, true), (c.nextOff - 24, false)] else [(c.nextOff - 24, false), (p - 24, true)]

/-- The handle to the first node of `ns`, all of whose nodes die, up to the handle `e`. -/
def chainDrop (c : RcCfg) (pf : Bool) (e : RcDrop) : Option (Nat × Int) → List (Nat × Int) → RcDrop
  | _, [] => e
  | pv, n :: ns => .own n.1 n.2 (match c.prevOff with
    | none => [chainDrop c pf e (some n) ns]
    | some _ => if pf then [.weak pv, chainDrop c pf e (some n) ns] else [chainDrop c pf e (some n) ns, .weak pv])

theorem chainDrop_ptr {pf : Bool} {e : RcDrop} : ∀ {ns : List (Nat × Int)} {pv : Option (Nat × Int)}, (chainDrop c pf e pv ns).ptr = headOr ns e.ptr
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem chainDrop_isWeak {pf : Bool} {e : RcDrop} (he : e.isWeak = false) : ∀ {ns : List (Nat × Int)} {pv : Option (Nat × Int)},
    (chainDrop c pf e pv ns).isWeak = false
  | [], _ => he
  | _ :: _, _ => rfl

theorem chainDrop_owns {pf : Bool} {e : RcDrop} (k : Nat) : ∀ {ns : List (Nat × Int)} {pv : Option (Nat × Int)},
    (chainDrop c pf e pv ns).owns.count k = (ns.map (·.1)).count k + e.owns.count k
  | [], _ => by simp [chainDrop]
  | n :: ns, pv => by
    have := chainDrop_owns k (ns := ns) (pv := some n) (e := e) (pf := pf)
    cases hc : c.prevOff <;> cases pf <;>
      simp [chainDrop, hc, RcDrop.owns, RcDrop.ownsL, List.count_cons, this] <;> omega

theorem chainDrop_strong {pf : Bool} {e : RcDrop} (k : Nat) : ∀ {ns : List (Nat × Int)} {pv : Option (Nat × Int)},
    (chainDrop c pf e pv ns).strong.count k = (ns.map (·.1)).count k + e.strong.count k
  | [], _ => by simp [chainDrop]
  | n :: ns, pv => by
    have := chainDrop_strong k (ns := ns) (pv := some n) (e := e) (pf := pf)
    cases hc : c.prevOff <;> cases pf <;>
      simp [chainDrop, hc, RcDrop.strong, RcDrop.strongL, List.count_cons, this] <;> omega

theorem chainDrop_weaks {pf : Bool} {e : RcDrop} (k : Nat) : ∀ {ns : List (Nat × Int)} {n : Nat × Int} {pv : Option (Nat × Int)},
    (chainDrop c pf e pv (n :: ns)).weaks.count k = ((n :: ns).map (·.1)).count k + (prevTargets c (n :: ns) pv).count k + e.weaks.count k
  | [], n, pv => by
    cases hc : c.prevOff <;> cases pf <;>
      simp [chainDrop, hc, RcDrop.weaks, RcDrop.weaksL, prevTargets, List.count_cons] <;> omega
  | m :: ns, n, pv => by
    have := chainDrop_weaks k (ns := ns) (n := m) (pv := some n) (e := e) (pf := pf)
    cases hc : c.prevOff <;> cases pf <;> rw [chainDrop] <;>
      simp only [hc, RcDrop.weaks, RcDrop.weaksL, prevTargets, List.count_cons, List.count_append, this, List.map_cons, List.count_nil,
        Option.isSome_none, Option.isSome_some, ite_true, Bool.false_eq_true, ite_false, List.dropLast_cons_cons, Option.toList_some, List.map_nil,
        List.append_nil] <;> omega

/-- **The links of a chain, as a drop follows them.** -/
theorem chainDrop_at {pf : Bool} {e : RcDrop} {A : List Allocation} {st : Nat → RcState} (hn : 24 ≤ c.nextOff) (hp : ∀ o, c.prevOff = some o → 24 ≤ o)
    (he : e.isWeak = false) (heA : e.At (c.links pf) c.size A) :
    ∀ {ns : List (Nat × Int)} {pv : Option (Nat × Int)} {xs : List α} {ids : List Nat}, Seg c r A st pv ns xs e.ptr ids → (ns.map (·.1)).Nodup →
      (∀ q ∈ pv, (∃ d, IsNode c.size A q.1 q.2 d) ∧ q.1 ∉ ns.map (·.1)) → (chainDrop c pf e pv ns).At (c.links pf) c.size A
  | [], _, _, _, _, _, _ => heA
  | (k, a) :: ns, pv, x :: xs, _, ⟨i₀, i₁, _, h1, h2⟩, hnd, hpv => by
    obtain ⟨d, hd, h3, h4⟩ := isNode_of_rcNode h1
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := chainDrop_at hn hp he heA h2 hnd.2 fun q hq => by
      obtain rfl : (k, a) = q := by simpa using hq
      exact ⟨⟨d, hd⟩, hnd.1⟩
    have e1 : at8 d (24 + (c.nextOff - 24)) = optPtrBytes (chainDrop c pf e (some (k, a)) ns).ptr := by
      rw [chainDrop_ptr, ← h3]; congr 1; omega
    have hw : (RcDrop.weak pv).At (c.links pf) c.size A := fun q hq => (hpv q hq).1
    have hne : ∀ q ∈ pv, q.1 ≠ k := fun q hq hk => (hpv q hq).2 (by simp [hk])
    refine ⟨d, hd, ?_⟩
    cases hc : c.prevOff with
    | none =>
      simp only [RcCfg.links, hc] at ih hw ⊢
      exact ⟨⟨chainDrop_isWeak he, e1, by simp⟩, ih, trivial⟩
    | some p =>
      have e2 : at8 d (24 + (p - 24)) = optPtrBytes (RcDrop.weak pv).ptr := by
        rw [RcDrop.ptr, ← h4 p hc]; congr 1; have := hp p hc; omega
      cases pf <;> simp only [RcCfg.links, hc, Bool.false_eq_true, ite_true, ite_false] at ih hw ⊢
      · exact ⟨⟨chainDrop_isWeak he, e1, by simp⟩, ih, ⟨rfl, e2, fun _ => hne⟩, hw, trivial⟩
      · exact ⟨⟨rfl, e2, fun _ => hne⟩, hw, ⟨chainDrop_isWeak he, e1, by simp⟩, ih, trivial⟩
  | _ :: _, _, [], _, h, _, _ => h.elim

theorem count_eq_one_of_nodup {l : List Nat} (h : l.Nodup) {k : Nat} (hk : k ∈ l) : l.count k = 1 := by rw [h.count]; simp [hk]

/-- Without back links, a segment does not say what comes before it. -/
theorem _root_.MiniRust.Seg.congr_prev {A : List Allocation} {st : Nat → RcState} (hp : c.prevOff = none) : ∀ {pv pv' : Option (Nat × Int)} {ns : List (Nat × Int)}
    {xs : List α} {q : Option (Nat × Int)} {ids : List Nat}, Seg c r A st pv ns xs q ids → Seg c r A st pv' ns xs q ids
  | _, _, [], [], _, _, h => h
  | _, _, (k, a) :: ns, x :: xs, q, _, ⟨i₀, i₁, hi, ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, _⟩, h'⟩ =>
    ⟨i₀, i₁, hi, ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, by simp [hp]⟩, h'⟩
  | _, _, [], _ :: _, _, _, h => h.elim
  | _, _, _ :: _, [], _, _, h => h.elim

theorem fits_own {w c : Nat} (h : w ≤ c) (hc : c < 18446744073709551616) : RcDrop.Fits 1 1 w (1, c) :=
  ⟨Nat.le_refl 1, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), h, fun h => absurd h (by decide), by simp, hc⟩

theorem fits_held {s : Nat} (h : 1 < s) (hs : s < 18446744073709551616) : RcDrop.Fits 0 1 0 (s, 1) :=
  ⟨Nat.zero_le 1, fun h => absurd h (by decide), fun _ _ => h, Nat.zero_le 1, fun _ h => absurd h (by decide), hs, by simp⟩

/-- The end of the nodes that die: the next node, which another handle keeps. -/
def keptHead : List (Nat × Int) → RcDrop
  | [] => .null
  | n :: _ => .held n.1 n.2

/-- **The last handle of a chain's first node**: the nodes `ns₁`, which no other handle outside the chain keeps, die with
their back links; the rest, `ns₂`, which another handle keeps (or empty), is the chain it was. With `RcGlue.drop` and
`RcGlue.dropRc` at `t := chainDrop c pf (keptHead ns₂) none ns₁` and `K := (ns₁ ++ ns₂).map (·.1)`. -/
theorem _root_.MiniRust.RcChainAt.drop_prefix (pf : Bool) (hr : r.Good) (hv : 16 ≤ c.valOff) (hn : 24 ≤ c.nextOff) (hp : ∀ o, c.prevOff = some o → 24 ≤ o)
    {A : List Allocation} {n : Nat × Int} {ns₁ ns₂ : List (Nat × Int)} {xs₁ xs₂ : List α} {ext ids : List Nat} (hnd : ids.Nodup)
    (hl : (n :: ns₁).length = xs₁.length) (h : RcChainAt c r A false ((n :: ns₁) ++ ns₂) (xs₁ ++ xs₂) (n.1 :: ext) ids)
    (h₁ : ∀ m ∈ n :: ns₁, m.1 ∉ ext) (h₂ : ns₂ = [] ∨ c.prevOff = none ∧ ∀ m ∈ ns₂.head?, m.1 ∈ ext)
    (hb : ext.length + 1 < 18446744073709551616) (hbn : (n :: ns₁ ++ ns₂).length + 1 < 18446744073709551616) :
    ∃ st : Nat → Nat × Nat, ∃ i₁ i₂, let t := chainDrop c pf (keptHead ns₂) none (n :: ns₁); let K := (n :: ns₁ ++ ns₂).map (·.1)
      let A' := recount K (RcDrop.after st t.strong t.weaks) A
      ids = i₁ ++ i₂ ∧ HasCounts st A K ∧ t.At (c.links pf) c.size A ∧ t.Ok st ∧ (∀ k, k ∈ t.strong ∨ k ∈ t.weaks → k ∈ K) ∧
      (∀ m ∈ n :: ns₁, ∀ b ∈ A'[m.1]?, b.live = false) ∧ RcChainAt c r A' false ns₂ xs₂ ext i₂ := by
  obtain ⟨st, h1, h2, h3⟩ := h
  simp only [Bool.false_eq_true, ite_false] at h2 h3
  obtain ⟨i₁, i₂, rfl, hs1, hs2⟩ := (Seg.append hl).mp h2
  have hC := hasCounts_of_rcChain h2 fun m hm => by rw [h3 m hm]; simp
  have hnd' := h1
  rw [List.map_append, List.nodup_append] at hnd'
  obtain ⟨nd1, nd2, nd3⟩ := hnd'
  -- the counts of the handles dropped, and the counts in memory
  have hstr : ∀ k, (chainDrop c pf (keptHead ns₂) none (n :: ns₁)).strong.count k = ((n :: ns₁).map (·.1)).count k + (ns₂.head?.toList.map (·.1)).count k := by
    intro k; rw [chainDrop_strong]; cases ns₂ <;> simp [keptHead, RcDrop.strong]
  have how : ∀ k, (chainDrop c pf (keptHead ns₂) none (n :: ns₁)).owns.count k = ((n :: ns₁).map (·.1)).count k := by
    intro k; rw [chainDrop_owns]; cases ns₂ <;> simp [keptHead, RcDrop.owns]
  have hwk : ∀ k, (chainDrop c pf (keptHead ns₂) none (n :: ns₁)).weaks.count k = ((n :: ns₁).map (·.1)).count k + (prevTargets c (n :: ns₁ ++ ns₂) none).count k := by
    intro k; rw [chainDrop_weaks]
    rcases h₂ with rfl | ⟨h₂, -⟩
    · simp [keptHead, RcDrop.weaks]
    · cases ns₂ <;> simp [keptHead, RcDrop.weaks, prevTargets, h₂]
  have hst1 : ∀ m ∈ n :: ns₁, st m.1 = ⟨1, (prevTargets c (n :: ns₁ ++ ns₂) none).count m.1 + 1, 0⟩ ∧ ((n :: ns₁).map (·.1)).count m.1 = 1 ∧
      (ns₂.head?.toList.map (·.1)).count m.1 = 0 := by
    intro m hm
    have hm1 := List.mem_map_of_mem (f := (·.1)) hm
    have e1 := count_eq_one_of_nodup nd1 hm1
    have e2 : (ns₂.map (·.1)).count m.1 = 0 := List.count_eq_zero.mpr fun h => nd3 _ hm1 _ h rfl
    have e3 : ext.count m.1 = 0 := List.count_eq_zero.mpr (h₁ m hm)
    refine ⟨?_, e1, ?_⟩
    · rw [h3 m (by simp at hm ⊢; tauto)]
      simp only [linkTargets, List.cons_append, List.tail_cons, List.map_append, List.count_append, List.count_cons, List.map_cons, Option.toList_none,
        List.map_nil, List.count_nil, e2, e3] at e1 ⊢
      simp only [RcState.mk.injEq, and_true]; omega
    · cases ns₂ with
      | nil => rfl
      | cons p ns => simp only [List.map_cons, List.count_cons, List.head?_cons, Option.toList_some, List.map_nil, List.count_nil] at e2 ⊢; omega
  have hst2 : ∀ m ∈ ns₂, st m.1 = ⟨1 + ext.count m.1, 1, 0⟩ ∧ ((n :: ns₁).map (·.1)).count m.1 = 0 ∧ c.prevOff = none := by
    intro m hm
    have hp0 : c.prevOff = none := by
      rcases h₂ with rfl | h₂
      · simp at hm
      · exact h₂.1
    have hm2 := List.mem_map_of_mem (f := (·.1)) hm
    have e1 := count_eq_one_of_nodup nd2 hm2
    have e2 : ((n :: ns₁).map (·.1)).count m.1 = 0 := List.count_eq_zero.mpr fun h => nd3 _ h _ hm2 rfl
    refine ⟨?_, e2, hp0⟩
    rw [h3 m (by simp; tauto)]
    simp only [linkTargets, List.cons_append, List.tail_cons, List.map_append, List.count_append, List.count_cons, List.map_cons, Option.toList_none,
        List.map_nil, List.count_nil, e1, prevTargets, hp0] at e2 ⊢
    simp only [RcState.mk.injEq, and_true]; constructor
    · omega
    · simp
  have hst2h : ∀ m ∈ ns₂, (ns₂.head?.toList.map (·.1)).count m.1 + (ns₂.tail.map (·.1)).count m.1 = 1 := by
    intro m hm
    have e1 := count_eq_one_of_nodup nd2 (List.mem_map_of_mem (f := (·.1)) hm)
    cases ns₂ with
    | nil => simp at hm
    | cons p ns => simp only [List.map_cons, List.count_cons, List.head?_cons, Option.toList_some, List.map_nil, List.count_nil, List.tail_cons] at e1 ⊢; omega
  have hpt : ∀ k, (prevTargets c (n :: ns₁ ++ ns₂) none).count k ≤ (n :: ns₁ ++ ns₂).length := fun k => by
    refine Nat.le_trans List.count_le_length ?_
    simp only [prevTargets]; split <;> simp
  have hmem : ∀ k, k ∈ (chainDrop c pf (keptHead ns₂) none (n :: ns₁)).strong ∨ k ∈ (chainDrop c pf (keptHead ns₂) none (n :: ns₁)).weaks →
      (∃ m ∈ n :: ns₁, m.1 = k) ∨ ∃ m ∈ ns₂.head?, m.1 = k := by
    intro k hk
    rw [← List.count_pos_iff, ← List.count_pos_iff, hstr, hwk] at hk
    by_cases h5 : k ∈ (n :: ns₁).map (·.1)
    · exact .inl (List.mem_map.mp h5)
    by_cases h6 : k ∈ ns₂.head?.toList.map (·.1)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h6; exact .inr ⟨m, by simpa using hm, rfl⟩
    have h7 : k ∈ prevTargets c (n :: ns₁ ++ ns₂) none := by
      rw [← List.count_pos_iff]; rw [List.count_eq_zero.mpr h5, List.count_eq_zero.mpr h6] at hk; omega
    simp only [prevTargets] at h7
    split at h7
    · rename_i hps
      rcases h₂ with rfl | ⟨h₂, -⟩
      · refine absurd ?_ h5
        simp only [Option.toList_none, List.map_nil, List.nil_append, List.append_nil] at h7
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h7
        exact List.mem_map_of_mem (f := (·.1)) ((List.dropLast_sublist _).subset hm)
      · simp [h₂] at hps
    · simp at h7
  refine ⟨fun k => (st k).counts, i₁, i₂, rfl, hC, ?_, ?_, ?_, ?_, ?_⟩
  · refine chainDrop_at (r := r) hn hp (by cases ns₂ <;> rfl) ?_ (st := st) (xs := xs₁) (ids := i₁) ?_ nd1 (by simp)
    · cases ns₂ with
      | nil => trivial
      | cons p ns =>
        cases xs₂ with
        | nil => exact hs2.elim
        | cons x xs => obtain ⟨_, _, _, h4, _⟩ := hs2; obtain ⟨d, hd, -⟩ := isNode_of_rcNode h4; exact ⟨d, hd⟩
    · cases ns₂ <;> exact hs1
  · intro k hk
    rw [how, hstr, hwk]
    rcases hmem k hk with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨e1, e2, e3⟩ := hst1 m hm
      have := hpt m.1
      rw [e2, e3, show (fun k => (st k).counts) m.1 = (1, _) from by simp only [RcState.counts, e1]; rfl]
      exact fits_own (by omega) (by omega)
    · have hm2 := List.mem_of_mem_head? hm
      obtain ⟨e1, e2, e3⟩ := hst2 m hm2
      have e4 : (ns₂.head?.toList.map (·.1)).count m.1 = 1 := by
        rw [Option.mem_def] at hm; simp [hm]
      have e5 : 1 ≤ ext.count m.1 := by
        refine List.count_pos_iff.mpr ?_
        rcases h₂ with rfl | ⟨-, h₂⟩
        · simp at hm2
        · exact h₂ m hm
      have e6 : (prevTargets c (n :: ns₁ ++ ns₂) none).count m.1 = 0 := by simp [prevTargets, e3]
      have e7 := List.count_le_length (a := m.1) (l := ext)
      rw [e2, e4, e6, show (fun k => (st k).counts) m.1 = (1 + ext.count m.1, 1) from by simp only [RcState.counts, e1]]
      exact fits_held (by omega) (by omega)
  · intro k hk
    rcases hmem k hk with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact List.mem_map_of_mem (f := (·.1)) (List.mem_append_left _ hm)
    · exact List.mem_map_of_mem (f := (·.1)) (List.mem_append_right _ (List.mem_of_mem_head? hm))
  · intro m hm b hb'
    have hmK : m.1 ∈ (n :: ns₁ ++ ns₂).map (·.1) := List.mem_map_of_mem (f := (·.1)) (List.mem_append_left _ hm)
    obtain ⟨e1, e2, e3⟩ := hst1 m hm
    rw [getElem?_recount, Option.mem_def, Option.map_eq_some_iff] at hb'
    obtain ⟨b', -, rfl⟩ := hb'
    simp only [hmK, ite_true, withCounts, RcDrop.after, RcState.counts, hwk, e1, e2]
    simp only [decide_eq_false_iff_not, not_not]; omega
  · have hnd2 := (List.nodup_append.mp hnd).2.1
    have hsub : ∀ m ∈ ns₂, m.1 ∈ (n :: ns₁ ++ ns₂).map (·.1) := fun m hm => List.mem_map_of_mem (f := (·.1)) (List.mem_append_right _ hm)
    cases hns : ns₂ with
    | nil =>
      subst hns
      cases xs₂ with
      | nil => exact ⟨st, by simp, hs2, by simp [Counted]⟩
      | cons _ _ => exact hs2.elim
    | cons p ns =>
      have hpn : c.prevOff = none := (hst2 p (by simp [hns])).2.2
      rw [← hns]
      refine ⟨_, nd2, (hs2.congr_prev hpn).recount hr hv (by omega) (by simp [hpn]) hnd2 fun i hi hk => ?_, ?_⟩
      · rw [List.map_append, List.mem_append] at hk
        rcases hk with hk | hk
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
          exact absurd rfl ((List.nodup_append.mp hnd).2.2 _ (hs1.nodes_sub m hm) _ hi)
        · refine ⟨hk, ?_⟩
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
          obtain ⟨e1, e2, -⟩ := hst2 m hm
          have e6 : (prevTargets c (n :: ns₁ ++ ns₂) none).count m.1 = 0 := by simp [prevTargets, hpn]
          simp only [RcDrop.after, RcState.counts, hwk, e1, e2, e6]; omega
      · intro m hm
        obtain ⟨e1, e2, -⟩ := hst2 m hm
        have e3 := hst2h m hm
        have e6 : (prevTargets c (n :: ns₁ ++ ns₂) none).count m.1 = 0 := by simp [prevTargets, hpn]
        simp only [hsub m hm, ite_true, RcState.recount, RcDrop.after, RcState.counts, hstr, hwk, e1, e2, linkTargets, prevTargets, hpn,
          Bool.false_eq_true, ite_false, Option.isSome_none, List.count_append, Option.toList_none, List.map_nil, List.count_nil]
        simp only [RcState.mk.injEq, and_true]; omega
end
end
end MiniRust.Library
