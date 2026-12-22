import MiniRustLean.Proof.DropGlue
import MiniRustLean.Proof.LayoutRcTree

/-!
# The drop of a structure of `Rc<RefCell<_>>` nodes, whatever its shape

The drop of one handle runs through the nodes it is the last to hold (`RcDrop.own`), the nodes that other handles keep
(`held`: the strong count goes down), the `Weak` links of the nodes that die (`weak`: the weak count goes down), and
null links. `RcDrop` is that finite tree of handles; the graph behind it may have cycles and shared nodes. The memory
is `recount K st A`: the allocations `A`, with the counts `st` in the headers of the nodes `K`. `drop_handle`: if the
counts allow the drop (`Ok`), it leaves `recount K (after st ..) A`, the counts less the handles dropped; a node whose weak count becomes
`0` (the strong handles together hold one) is deallocated.

Nothing is executed here: `RcGlue` says what each function of the drop glue does on one handle; `Library/DropRc.lean`
proves it of a program's functions, and `Library/RcDropChain.lean` gives `RcDrop`s for chains and trees.
-/

namespace MiniRust.Library
open MiniRust

/-! ## Counts -/

/-- The bytes `d` of an `RcInner` with the strong and weak counts `c`. -/
def countBytes (c : Nat × Nat) (d : Bytes) : Bytes :=
  (u64Bytes c.1).toList ++ ((u64Bytes c.2).toList ++ d.drop 16)

/-- An `RcInner`'s allocation with the counts `c`; it is deallocated if the weak count is `0` (the strong references
count as one weak one). -/
def withCounts (c : Nat × Nat) (a : Allocation) : Allocation :=
  { a with data := (countBytes c a.data.toList).toArray, live := decide (c.2 ≠ 0) }

/-- **The memory `A` with the counts `st` in the nodes `K`.** -/
def recount (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation) : List Allocation :=
  A.mapIdx fun k a => if k ∈ K then withCounts (st k) a else a

@[simp, minirust_simps, minirust_length] theorem length_recount (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation) :
    (recount K st A).length = A.length := by simp [recount]

theorem getElem?_recount (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation) (k : Nat) :
    (recount K st A)[k]? = A[k]?.map fun a => if k ∈ K then withCounts (st k) a else a := by
  simp [recount, List.getElem?_mapIdx]

theorem getElem?_recount_of_not_mem {K : List Nat} {k : Nat} (st : Nat → Nat × Nat) (A : List Allocation) (h : k ∉ K) :
    (recount K st A)[k]? = A[k]? := by
  simp [getElem?_recount, h]

theorem countBytes_length (c : Nat × Nat) {d : Bytes} (h : 16 ≤ d.length) : (countBytes c d).length = d.length := by
  simp [countBytes, u64Bytes_size]; omega

theorem drop_countBytes (c : Nat × Nat) (d : Bytes) {n : Nat} (h : 16 ≤ n) : (countBytes c d).drop n = d.drop n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (countBytes c d).drop 16 = d.drop 16 := by
    rw [countBytes, ← List.append_assoc]
    exact List.drop_left' (by simp [u64Bytes_size])
  rw [← List.drop_drop, e, List.drop_drop]

theorem countBytes_countBytes (c c' : Nat × Nat) (d : Bytes) : countBytes c (countBytes c' d) = countBytes c d := by
  rw [countBytes, drop_countBytes c' d (Nat.le_refl 16)]; rfl

theorem at8_countBytes (c : Nat × Nat) (d : Bytes) {n : Nat} (h : 16 ≤ n) : at8 (countBytes c d) n = at8 d n := by
  rw [at8, drop_countBytes c d h]; rfl

theorem countBytes_self {c : Nat × Nat} {d : Bytes} (h0 : at8 d 0 = (u64Bytes c.1).toList) (h8 : at8 d 8 = (u64Bytes c.2).toList) :
    countBytes c d = d := by
  have e2 : (d.drop 8).take 8 ++ d.drop 16 = d.drop 8 := by
    rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  rw [countBytes, ← h0, ← h8, at8, at8, List.drop_zero, e2, List.take_append_drop]

/-- One node's counts changed. -/
theorem recount_set {K : List Nat} {k : Nat} (hk : k ∈ K) {st st' : Nat → Nat × Nat} {A : List Allocation} {a : Allocation}
    (ha : A[k]? = some a) (hst : ∀ j ∈ K, j ≠ k → st' j = st j) :
    (recount K st A).set k (withCounts (st' k) a) = recount K st' A := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_set, getElem?_recount, getElem?_recount]
  by_cases h : k = i
  · subst h
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp ha
    simp [hk, hl, he]
  · simp only [h, ite_false]
    congr 1; funext b
    by_cases hi : i ∈ K
    · simp [hi, hst i hi (Ne.symm h)]
    · simp [hi]

theorem recount_congr {K : List Nat} {st st' : Nat → Nat × Nat} (A : List Allocation) (h : ∀ k ∈ K, st' k = st k) :
    recount K st' A = recount K st A := by
  apply List.ext_getElem?; intro i
  rw [getElem?_recount, getElem?_recount]
  congr 1; funext b
  by_cases hi : i ∈ K
  · simp [hi, h i hi]
  · simp [hi]

/-- **An `RcInner` node**: a live heap allocation of `sI` bytes aligned to 8, with the bytes `d`. -/
def IsNode (sI : Nat) (A : List Allocation) (k : Nat) (a : Int) (d : Bytes) : Prop :=
  A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ d.length = sI ∧ BoxAddr a sI

/-- The counts in memory are `st`. -/
def HasCounts (st : Nat → Nat × Nat) (A : List Allocation) (K : List Nat) : Prop :=
  ∀ k ∈ K, ∃ d : Bytes, ∃ a, A[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧ (st k).2 ≠ 0 ∧
    at8 d 0 = (u64Bytes (st k).1).toList ∧ at8 d 8 = (u64Bytes (st k).2).toList

theorem HasCounts.recount_self {st : Nat → Nat × Nat} {A : List Allocation} {K : List Nat} (h : HasCounts st A K) :
    recount K st A = A := by
  apply List.ext_getElem?; intro i
  rw [getElem?_recount]
  by_cases hi : i ∈ K
  · obtain ⟨d, a, hA, hw, h0, h8⟩ := h i hi
    simp [hA, hi, withCounts, countBytes_self h0 h8, hw]
  · simp [hi]

/-! ## The handles a drop drops -/

/-- **What the drop of one handle runs through**: a null link, an `Rc` to a node that other handles keep alive, the last
`Rc` of a node with the fields of its value that need a drop (in the order of the drop), or a `Weak` link. -/
inductive RcDrop where
  | null
  | held (k : Nat) (a : Int)
  | own (k : Nat) (a : Int) (fs : List RcDrop)
  | weak (p : Option (Nat × Int))

namespace RcDrop

/-- The pointer the handle holds. -/
def ptr : RcDrop → Option (Nat × Int)
  | null => none
  | held k a => some (k, a)
  | own k a _ => some (k, a)
  | weak p => p

def isWeak : RcDrop → Bool
  | weak _ => true
  | _ => false

mutual
/-- The nodes that lose their last strong handle. -/
def owns : RcDrop → List Nat
  | own k _ fs => k :: ownsL fs
  | _ => []
def ownsL : List RcDrop → List Nat
  | [] => []
  | f :: fs => owns f ++ ownsL fs
end

mutual
/-- The nodes whose `Rc`s are dropped, one entry per handle. -/
def strong : RcDrop → List Nat
  | null => []
  | held k _ => [k]
  | own k _ fs => k :: strongL fs
  | weak _ => []
def strongL : List RcDrop → List Nat
  | [] => []
  | f :: fs => strong f ++ strongL fs
end

mutual
/-- The nodes whose `Weak`s are dropped, one entry per handle; the implicit one of the strong handles too. -/
def weaks : RcDrop → List Nat
  | null => []
  | held _ _ => []
  | own k _ fs => k :: weaksL fs
  | weak p => p.toList.map (·.1)
def weaksL : List RcDrop → List Nat
  | [] => []
  | f :: fs => weaks f ++ weaksL fs
end

mutual
theorem owns_le (k : Nat) : ∀ t : RcDrop, (owns t).count k ≤ (strong t).count k ∧ (owns t).count k ≤ (weaks t).count k
  | null => by simp [owns]
  | held _ _ => by simp [owns]
  | own j _ fs => by
    have := ownsL_le k fs
    simp only [owns, strong, weaks, List.count_cons]; omega
  | weak _ => by simp [owns]
theorem ownsL_le (k : Nat) : ∀ ts : List RcDrop, (ownsL ts).count k ≤ (strongL ts).count k ∧ (ownsL ts).count k ≤ (weaksL ts).count k
  | [] => by simp [ownsL]
  | f :: fs => by
    have h1 := owns_le k f
    have h2 := ownsL_le k fs
    simp only [ownsL, strongL, weaksL, List.count_append]; omega
end

mutual
/-- The handle in the memory `A`, whatever the counts are: the nodes are there, and the links of every node that dies are
the fields of its value, `fo` (offset in the value, whether a `Weak`). -/
def At (fo : List (Nat × Bool)) (sI : Nat) (A : List Allocation) : RcDrop → Prop
  | null => True
  | held k a => ∃ d, IsNode sI A k a d
  | own k a fs => ∃ d, IsNode sI A k a d ∧ FieldsAt fo sI A k d fo fs
  | weak p => ∀ q ∈ p, ∃ d, IsNode sI A q.1 q.2 d
def FieldsAt (fo : List (Nat × Bool)) (sI : Nat) (A : List Allocation) (k : Nat) (d : Bytes) : List (Nat × Bool) → List RcDrop → Prop
  | [], [] => True
  | (off, w) :: os, f :: fs => (f.isWeak = w ∧ at8 d (24 + off) = optPtrBytes f.ptr ∧ (w = true → ∀ q ∈ f.ptr, q.1 ≠ k)) ∧
      At fo sI A f ∧ FieldsAt fo sI A k d os fs
  | _, _ => False
end

/-- The drop of the handles with `o` last ones, `s` strong and `w` weak ones of a node is right for its counts `c`: the
last strong handle is the only one, another leaves one, and weak handles go to `0` only after the strong ones. -/
def Fits (o s w : Nat) (c : Nat × Nat) : Prop :=
  o ≤ 1 ∧ (o = 1 → c.1 = 1 ∧ s = 1) ∧ (o = 0 → 1 ≤ s → s < c.1) ∧ w ≤ c.2 ∧ (o = 0 → 1 ≤ w → 1 ≤ c.1 → w < c.2) ∧
    c.1 < 18446744073709551616 ∧ c.2 < 18446744073709551616

/-- **The counts allow the drop.** -/
def Ok (st : Nat → Nat × Nat) (t : RcDrop) : Prop := ∀ k, (k ∈ strong t ∨ k ∈ weaks t) → Fits ((owns t).count k) ((strong t).count k) ((weaks t).count k) (st k)
def OkL (st : Nat → Nat × Nat) (ts : List RcDrop) : Prop :=
  ∀ k, (k ∈ strongL ts ∨ k ∈ weaksL ts) → Fits ((ownsL ts).count k) ((strongL ts).count k) ((weaksL ts).count k) (st k)

/-- **The counts after the drop**: less the handles dropped. -/
def after (st : Nat → Nat × Nat) (s w : List Nat) : Nat → Nat × Nat := fun k => ((st k).1 - s.count k, (st k).2 - w.count k)

theorem after_append (st : Nat → Nat × Nat) (s s' w w' : List Nat) : after st (s ++ s') (w ++ w') = after (after st s w) s' w' := by
  funext k; simp [after, List.count_append, Nat.sub_sub]

theorem OkL.head {st : Nat → Nat × Nat} {f : RcDrop} {fs : List RcDrop} (h : OkL st (f :: fs)) : Ok st f := by
  intro k hk
  have := h k (by simp only [strongL, weaksL, List.mem_append]; tauto)
  have h1 := owns_le k f
  have h2 := ownsL_le k fs
  simp only [← List.count_pos_iff] at hk
  simp only [ownsL, strongL, weaksL, List.count_append, Fits] at this ⊢
  omega

theorem OkL.tail {st : Nat → Nat × Nat} {f : RcDrop} {fs : List RcDrop} (h : OkL st (f :: fs)) :
    OkL (after st (strong f) (weaks f)) fs := by
  intro k hk
  have := h k (by simp only [strongL, weaksL, List.mem_append]; tauto)
  have h1 := owns_le k f
  have h2 := ownsL_le k fs
  simp only [← List.count_pos_iff] at hk
  simp only [ownsL, strongL, weaksL, List.count_append, Fits, after] at this ⊢
  omega

end RcDrop
/-! ## The glue of a node type -/

/-- The drop glues `os` (offset in the allocation, function) run one after the other on pointers into allocation
`kn`, at `a`, which is live with `sz` bytes before each. -/
def DropsFields (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (sz kn : Nat) (a : Int) : List (Nat × FnName) → List Allocation → List Allocation → Prop
  | [], pre, post => post = pre
  | (off, n) :: os, pre, post => LiveAt pre kn a sz ∧
      ∃ m, DropsTo o prog gp fp vp n kn (a + off) pre m ∧ DropsFields o prog gp fp vp sz kn a os m post

/-- **The drop glue of a node type `Rc<RefCell<T>>`** whose value's fields that need a drop are `fo` (offset in `T`,
whether a `Weak` link), in this order: `nR` is the glue of `Rc<RefCell<T>>`, `nO` of `Option<Rc<RefCell<T>>>`, `nW` of
`Option<Weak<RefCell<T>>>`. What a program's functions do, one by one; `rcGlue` (`Library/DropRc.lean`) proves it. -/
structure RcGlue (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (fo : List (Nat × Bool)) (sI : Nat) (nR nO nW : FnName) : Prop where
  offs : ∀ f ∈ fo, f.1 % 8 = 0 ∧ 24 + f.1 + 8 ≤ sI
  sz : 24 ≤ sI
  shared : ∀ (kx kn : Nat) (ax an : Int) (kd kd' kdn : AllocationKind) (dl dr dl' dr' dn : Bytes) (s : Nat) (pre : List Allocation),
    pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
    pre[kn]? = some ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
    dn.length + 8 = sI → BoxAddr an sI → 1 ≤ s → s + 1 < 18446744073709551616 →
    (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kx]? =
      some ⟨(dl' ++ ptrBytes kn an ++ dr').toArray, ax, 8, kd', true, ()⟩ →
    dl'.length = dl.length → dr'.length = dr.length →
    DropsTo o prog gp fp vp nR kx (ax + dl.length) pre (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)
  last : ∀ (kx kn : Nat) (ax an : Int) (kd : AllocationKind) (dl dr dn dn' : Bytes) (w w' : Nat) (pre m1 : List Allocation),
    pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
    pre[kn]? = some ⟨((u64Bytes 1).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ →
    dn.length + 16 = sI → BoxAddr an sI →
    DropsFields o prog gp fp vp sI kn an (fo.map fun f => (24 + f.1, if f.2 then nW else nO))
      (pre.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩) m1 →
    m1[kn]? = some ⟨((u64Bytes 0).toList ++ ((u64Bytes (w' + 1)).toList ++ dn')).toArray, an, 8, .Heap, true, ()⟩ →
    dn'.length + 16 = sI → w' + 1 < 18446744073709551616 →
    DropsTo o prog gp fp vp nR kx (ax + dl.length) pre
      (m1.set kn ⟨((u64Bytes 0).toList ++ ((u64Bytes w').toList ++ dn')).toArray, an, 8, .Heap, decide (w' ≠ 0), ()⟩)
  optNone : ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (pre : List Allocation),
    pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → DropsTo o prog gp fp vp nO kx (ax + dl.length) pre pre
  optSome : ∀ (kx kn : Nat) (ax an : Int) (kd : AllocationKind) (dl dr : Bytes) (pre post : List Allocation),
    pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → BoxAddr an sI →
    DropsTo o prog gp fp vp nR kx (ax + dl.length) pre post → DropsTo o prog gp fp vp nO kx (ax + dl.length) pre post
  weakNone : true ∈ fo.map (·.2) → ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (pre : List Allocation),
    pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → DropsTo o prog gp fp vp nW kx (ax + dl.length) pre pre
  weakSome : true ∈ fo.map (·.2) → ∀ (kx kn : Nat) (ax an : Int) (kd : AllocationKind) (dl dr dn : Bytes) (s w : Nat) (pre : List Allocation),
    pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ kn →
    pre[kn]? = some ⟨((u64Bytes s).toList ++ ((u64Bytes (w + 1)).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ →
    dn.length + 16 = sI → BoxAddr an sI → (w = 0 → s = 0) → s < 18446744073709551616 → w + 1 < 18446744073709551616 →
    DropsTo o prog gp fp vp nW kx (ax + dl.length) pre
      (pre.set kn ⟨((u64Bytes s).toList ++ ((u64Bytes w).toList ++ dn)).toArray, an, 8, .Heap, decide (w ≠ 0), ()⟩)

/-! ## The drop of any structure -/

theorem recount_node {sI : Nat} {A : List Allocation} {k : Nat} {a : Int} {d : Bytes} {K : List Nat} (hk : k ∈ K)
    (h : IsNode sI A k a d) (st : Nat → Nat × Nat) (hw : (st k).2 ≠ 0) :
    (recount K st A)[k]? = some ⟨((u64Bytes (st k).1).toList ++ ((u64Bytes (st k).2).toList ++ d.drop 16)).toArray, a, 8, .Heap, true, ()⟩ := by
  simp [getElem?_recount, h.1, hk, withCounts, countBytes, hw]

theorem recount_cell {K : List Nat} {st : Nat → Nat × Nat} {A : List Allocation} {kx : Nat} {ax : Int} {kd : AllocationKind}
    {dl p dr : Bytes} (st' : Nat → Nat × Nat)
    (hX : (recount K st A)[kx]? = some ⟨(dl ++ p ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hx : kx ∈ K → 16 ≤ dl.length ∧ (st' kx).2 ≠ 0) :
    ∃ dl', dl'.length = dl.length ∧ (recount K st' A)[kx]? = some ⟨(dl' ++ p ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
  rw [getElem?_recount] at hX
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp hX
  by_cases hk : kx ∈ K
  · obtain ⟨h16, hw⟩ := hx hk
    rw [ite_eq_left hk] at he
    refine ⟨countBytes (st' kx) dl, countBytes_length _ h16, ?_⟩
    rw [getElem?_recount, hb]
    obtain ⟨d, a, al, kd', lv, ex⟩ := b
    simp only [withCounts, Allocation.mk.injEq] at he
    obtain ⟨h1, rfl, rfl, rfl, -, -⟩ := he
    have h1 : countBytes (st kx) d.toList = dl ++ p ++ dr := by simpa using congrArg Array.toList h1
    have h2 : d.toList.drop 16 = dl.drop 16 ++ p ++ dr := by
      rw [← drop_countBytes (st kx) d.toList (Nat.le_refl 16), h1, List.append_assoc, List.drop_append_of_le_length h16,
        List.append_assoc]
    simp [hk, withCounts, countBytes, h2, hw]
  · refine ⟨dl, rfl, ?_⟩
    rw [ite_eq_right hk] at he
    rw [getElem?_recount, hb, ← he]
    simp [hk]

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
  {fo : List (Nat × Bool)} {sI : Nat} {nR nO nW : FnName}

/-- An `Rc` (not an option) to a node that other handles keep alive. -/
theorem drop_held (G : RcGlue o prog gp fp vp fo sI nR nO nW) {K : List Nat} {st : Nat → Nat × Nat} {A : List Allocation}
    {k : Nat} {a : Int} (hN : ∃ d, IsNode sI A k a d) (hk : k ∈ K) (h1 : 1 < (st k).1) (h1' : (st k).1 < 18446744073709551616) (h2 : (st k).2 ≠ 0)
    {kx : Nat} {ax : Int} {kd : AllocationKind} {dl dr : Bytes}
    (hX : (recount K st A)[kx]? = some ⟨(dl ++ ptrBytes k a ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 8 + dr.length)) (hx : kx ∈ K → 16 ≤ dl.length ∧ (st kx).2 ≠ 0) :
    DropsTo o prog gp fp vp nR kx (ax + dl.length) (recount K st A) (recount K (RcDrop.after st [k] []) A) := by
  obtain ⟨d, hd⟩ := hN
  obtain ⟨s, hs⟩ : ∃ s, (st k).1 = s + 1 := ⟨(st k).1 - 1, by omega⟩
  have e : recount K (RcDrop.after st [k] []) A = (recount K st A).set k (withCounts (s, (st k).2) ⟨d.toArray, a, 8, .Heap, true, ()⟩) := by
    rw [← recount_set hk (st := st) hd.1 fun j _ hj => by simp [RcDrop.after, List.count_cons, Ne.symm hj]]
    simp [RcDrop.after, hs]
  obtain ⟨dl', hl, hX1⟩ := recount_cell (RcDrop.after st [k] []) hX fun h => ⟨(hx h).1, by simpa [RcDrop.after] using (hx h).2⟩
  have hn := recount_node hk hd st h2
  rw [hs] at hn
  rw [e] at hX1 ⊢
  simp only [withCounts, countBytes, h2, ne_eq, not_false_eq_true, decide_true] at hX1 ⊢
  exact G.shared kx k ax a kd kd .Heap dl dr dl' dr _ s _ hX hdl hax (by exact_mod_cast hn)
    (by have := hd.2.1; have := G.sz; simp [u64Bytes_size]; omega) hd.2.2 (by omega) (by omega) hX1 hl rfl

mutual
/-- **The drop of one handle**: an `Option<Rc<_>>` or an `Option<Weak<_>>` at offset `dl.length` of allocation `kx`. From
the counts `st` of the nodes `K`, the drop leaves the counts less the handles it dropped, and every node without a handle
deallocated. -/
theorem drop_handle (G : RcGlue o prog gp fp vp fo sI nR nO nW) :
    ∀ (t : RcDrop) (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes),
      (t.isWeak = true → true ∈ fo.map (·.2) ∧ ∀ q ∈ t.ptr, q.1 ≠ kx) → t.At fo sI A → t.Ok st → (∀ k, k ∈ t.strong ∨ k ∈ t.weaks → k ∈ K) →
      (∀ k ∈ t.strong, (st k).2 ≠ 0) →
      (recount K st A)[kx]? = some ⟨(dl ++ optPtrBytes t.ptr ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ∉ t.owns → (kx ∈ K → 16 ≤ dl.length ∧ (st kx).2 ≠ 0) →
      DropsTo o prog gp fp vp (if t.isWeak then nW else nO) kx (ax + dl.length) (recount K st A)
        (recount K (RcDrop.after st t.strong t.weaks) A)
  | .null, K, st, A, kx, ax, kd, dl, dr, _, _, _, _, _, hX, hdl, hax, _, _ => by
    rw [recount_congr (st := st) A fun k _ => by simp [RcDrop.after, RcDrop.strong, RcDrop.weaks]]
    exact G.optNone kx ax kd dl dr _ hX hdl hax
  | .weak none, K, st, A, kx, ax, kd, dl, dr, hw, _, _, _, _, hX, hdl, hax, _, _ => by
    rw [recount_congr (st := st) A fun k _ => by simp [RcDrop.after, RcDrop.strong, RcDrop.weaks]]
    exact G.weakNone (hw rfl).1 kx ax kd dl dr _ hX hdl hax
  | .weak (some (k, a)), K, st, A, kx, ax, kd, dl, dr, hw, hA, hok, hK, _, hX, hdl, hax, _, _ => by
    obtain ⟨d, hd⟩ := hA (k, a) rfl
    have hk : k ∈ K := hK k (by simp [RcDrop.weaks])
    have hc : RcDrop.Fits 0 0 1 (st k) := by
      simpa [RcDrop.owns, RcDrop.strong, RcDrop.weaks] using hok k (by simp [RcDrop.weaks])
    obtain ⟨-, -, -, h4, h5, h6, h7⟩ := hc
    have h5 := h5 rfl (Nat.le_refl 1)
    obtain ⟨w, hs⟩ : ∃ w, (st k).2 = w + 1 := ⟨(st k).2 - 1, by omega⟩
    have hn := recount_node hk hd st (by omega)
    rw [hs] at hn
    have e : recount K (RcDrop.after st [] [k]) A = (recount K st A).set k (withCounts ((st k).1, w) ⟨d.toArray, a, 8, .Heap, true, ()⟩) := by
      rw [← recount_set hk (st := st) hd.1 fun j _ hj => by simp [RcDrop.after, List.count_cons, Ne.symm hj]]
      simp [RcDrop.after, hs]
    simp only [RcDrop.strong, RcDrop.weaks, Option.toList_some, List.map_cons, List.map_nil, RcDrop.isWeak, ite_true]
    rw [e]
    exact G.weakSome (hw rfl).1 kx k ax a kd dl dr _ (st k).1 w _ hX hdl hax (Ne.symm ((hw rfl).2 (k, a) rfl)) (by exact_mod_cast hn)
      (by have := hd.2.1; have := G.sz; simp; omega) hd.2.2 (by omega) (by omega) (by omega)
  | .held k a, K, st, A, kx, ax, kd, dl, dr, _, hA, hok, hK, hl, hX, hdl, hax, _, hx => by
    have hk : k ∈ K := hK k (by simp [RcDrop.strong])
    have hc : RcDrop.Fits 0 1 0 (st k) := by
      simpa [RcDrop.owns, RcDrop.strong, RcDrop.weaks] using hok k (by simp [RcDrop.strong])
    obtain ⟨-, -, h4, -, -, h6, -⟩ := hc
    have h4 := h4 rfl (Nat.le_refl 1)
    have h := drop_held G hA hk (by omega) (by omega) (hl k (by simp [RcDrop.strong])) hX hdl hax hx
    obtain ⟨d, hd⟩ := hA
    exact G.optSome kx k ax a kd dl dr _ _ hX hdl hax hd.2.2 h
  | .own k a fs, K, st, A, kx, ax, kd, dl, dr, _, hA, hok, hK, hl, hX, hdl, hax, hkx, hx => by
    have h := drop_own G k a fs K st A kx ax kd dl dr hA hok hK hl hX hdl hax hkx
    obtain ⟨d, hd, -⟩ := hA
    exact G.optSome kx k ax a kd dl dr _ _ hX hdl hax hd.2.2 h
termination_by t => (sizeOf t, 0)

/-- The last `Rc` (not an option) of a node. -/
theorem drop_own (G : RcGlue o prog gp fp vp fo sI nR nO nW) (k : Nat) (a : Int) (fs : List RcDrop) :
    ∀ (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes),
      (RcDrop.own k a fs).At fo sI A → (RcDrop.own k a fs).Ok st →
      (∀ j, j ∈ (RcDrop.own k a fs).strong ∨ j ∈ (RcDrop.own k a fs).weaks → j ∈ K) →
      (∀ j ∈ (RcDrop.own k a fs).strong, (st j).2 ≠ 0) →
      (recount K st A)[kx]? = some ⟨(dl ++ ptrBytes k a ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ∉ (RcDrop.own k a fs).owns →
      DropsTo o prog gp fp vp nR kx (ax + dl.length) (recount K st A)
        (recount K (RcDrop.after st (RcDrop.own k a fs).strong (RcDrop.own k a fs).weaks) A) := by
  intro K st A kx ax kd dl dr hA hok hK hl hX hdl hax hkx
  obtain ⟨d, hd, hf⟩ := hA
  simp only [RcDrop.strong, RcDrop.weaks, List.mem_cons] at hK hl
  simp only [RcDrop.owns, List.mem_cons, not_or] at hkx
  have hk : k ∈ K := hK k (.inl (.inl rfl))
  have hc := hok k (by simp [RcDrop.strong])
  have hle := RcDrop.ownsL_le k fs
  simp only [RcDrop.owns, RcDrop.strong, RcDrop.weaks, List.count_cons_self, RcDrop.Fits] at hc
  obtain ⟨w, hs⟩ : ∃ w, (st k).2 = w + 1 := ⟨(st k).2 - 1, by omega⟩
  have hn := recount_node hk hd st (by omega)
  rw [hs, show (st k).1 = 1 by omega] at hn
  -- the counts while the value is dropped
  let st0 : Nat → Nat × Nat := RcDrop.after st [k] []
  have hst0 : st0 k = (0, w + 1) := by simp [st0, RcDrop.after, hs]; omega
  have hst0' : ∀ j, j ≠ k → st0 j = st j := fun j hj => by simp [st0, RcDrop.after, List.count_cons, Ne.symm hj]
  have e0 : recount K st0 A = (recount K st A).set k (withCounts (0, w + 1) ⟨d.toArray, a, 8, .Heap, true, ()⟩) := by
    rw [← hst0]; exact (recount_set hk hd.1 fun j _ hj => hst0' j hj).symm
  have hokL : RcDrop.OkL st0 fs := by
    intro j hj
    have := hok j (by simp only [RcDrop.strong, RcDrop.weaks, List.mem_cons]; tauto)
    have h2 := RcDrop.ownsL_le j fs
    simp only [RcDrop.owns, RcDrop.strong, RcDrop.weaks, List.count_cons, RcDrop.Fits, beq_iff_eq] at this ⊢
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true] at this
      rw [hst0]; simp only; omega
    · simp only [Ne.symm hjk, ite_false] at this
      rw [hst0' j hjk]; omega
  have hF := drop_fields G k a d fs fo K st0 A hd (fun f hf => hf) hf hokL
    (fun j hj => hK j (by tauto))
    (fun j hj => by
      by_cases hjk : j = k
      · subst hjk; rw [hst0]; simp
      · rw [hst0' j hjk]; exact hl j (.inr hj))
    hk (by rw [hst0]; simp only; omega) (by rw [← List.count_eq_zero]; omega)
  -- the counts after it
  have hw1 : (RcDrop.after st0 (RcDrop.strongL fs) (RcDrop.weaksL fs) k) = (0, (w - (RcDrop.weaksL fs).count k) + 1) := by
    simp only [RcDrop.after, hst0, Prod.mk.injEq]; omega
  have hn1 := recount_node hk hd (RcDrop.after st0 (RcDrop.strongL fs) (RcDrop.weaksL fs)) (by rw [hw1]; simp)
  rw [hw1] at hn1
  have e1 : recount K (RcDrop.after st (RcDrop.own k a fs).strong (RcDrop.own k a fs).weaks) A =
      (recount K (RcDrop.after st0 (RcDrop.strongL fs) (RcDrop.weaksL fs)) A).set k
        (withCounts (0, w - (RcDrop.weaksL fs).count k) ⟨d.toArray, a, 8, .Heap, true, ()⟩) := by
    have : RcDrop.after st (RcDrop.own k a fs).strong (RcDrop.own k a fs).weaks k = (0, w - (RcDrop.weaksL fs).count k) := by
      simp only [RcDrop.after, RcDrop.strong, RcDrop.weaks, List.count_cons_self, Prod.mk.injEq]; omega
    rw [← this]
    refine (recount_set hk hd.1 fun j _ hj => ?_).symm
    simp only [RcDrop.after, RcDrop.strong, RcDrop.weaks, List.count_cons, Ne.symm hj, beq_iff_eq, ite_false, hst0' j hj, Nat.add_zero]
  rw [e1]
  rw [e0] at hF
  have hsz := hd.2.1; have := G.sz
  simp only [withCounts, countBytes, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true] at hF ⊢
  exact G.last kx k ax a kd dl dr _ _ w _ _ _ hX hdl hax hkx.1 (by exact_mod_cast hn) (by simp; omega) hd.2.2
    (by exact_mod_cast hF) (by exact_mod_cast hn1) (by simp; omega) (by omega)
termination_by (sizeOf fs, 1)

/-- The fields of a node's value, in a row. -/
theorem drop_fields (G : RcGlue o prog gp fp vp fo sI nR nO nW) (k : Nat) (a : Int) (d : Bytes) :
    ∀ (fs : List RcDrop) (os : List (Nat × Bool)) (K : List Nat) (st : Nat → Nat × Nat) (A : List Allocation),
      IsNode sI A k a d → (∀ f ∈ os, f ∈ fo) → RcDrop.FieldsAt fo sI A k d os fs → RcDrop.OkL st fs →
      (∀ j, j ∈ RcDrop.strongL fs ∨ j ∈ RcDrop.weaksL fs → j ∈ K) → (∀ j ∈ RcDrop.strongL fs, (st j).2 ≠ 0) →
      k ∈ K → (RcDrop.weaksL fs).count k < (st k).2 → k ∉ RcDrop.ownsL fs →
      DropsFields o prog gp fp vp sI k a (os.map fun f => (24 + f.1, if f.2 then nW else nO)) (recount K st A)
        (recount K (RcDrop.after st (RcDrop.strongL fs) (RcDrop.weaksL fs)) A)
  | [], [], K, st, A, _, _, _, _, _, _, _, _, _ =>
    recount_congr A fun k _ => by simp [RcDrop.after, RcDrop.strongL, RcDrop.weaksL]
  | f :: fs, (off, w) :: os, K, st, A, hd, hsub, hf, hok, hK, hl, hk, hlive, hno => by
    obtain ⟨⟨hw, hp, hne⟩, hAf, hfs⟩ := hf
    have hmem := hsub (off, w) List.mem_cons_self
    obtain ⟨h8, hle⟩ := G.offs _ hmem
    simp only at h8 hle
    have hsz := hd.2.1
    simp only [RcDrop.weaksL, List.count_append] at hlive
    simp only [RcDrop.ownsL, List.mem_append, not_or] at hno
    simp only [RcDrop.strongL, RcDrop.weaksL, List.mem_append] at hK hl
    have h2 : (st k).2 ≠ 0 := by omega
    have hn : (recount K st A)[k]? = some ⟨(countBytes (st k) d).toArray, a, 8, .Heap, true, ()⟩ := recount_node hk hd st h2
    have hlb : (countBytes (st k) d).length = sI := by rw [countBytes_length _ (by omega), hsz]
    have e : countBytes (st k) d = (countBytes (st k) d).take (24 + off) ++ optPtrBytes f.ptr ++ (countBytes (st k) d).drop (24 + off + 8) := by
      rw [← hp, ← at8_countBytes (st k) d (by omega : 16 ≤ 24 + off), at8, List.append_assoc,
        show (countBytes (st k) d).drop (24 + off + 8) = ((countBytes (st k) d).drop (24 + off)).drop 8 from List.drop_drop.symm,
        List.take_append_drop, List.take_append_drop]
    have hl1 : ((countBytes (st k) d).take (24 + off)).length = 24 + off := by simp; omega
    have hl2 : ((countBytes (st k) d).drop (24 + off + 8)).length = sI - (24 + off + 8) := by simp [hlb]
    refine ⟨⟨_, 8, .Heap, hlb, hn⟩, recount K (RcDrop.after st f.strong f.weaks) A, ?_, ?_⟩
    · have := drop_handle G f K st A k a .Heap ((countBytes (st k) d).take (24 + off)) ((countBytes (st k) d).drop (24 + off + 8))
        (fun h => by
          rw [hw] at h; subst h
          exact ⟨List.mem_map.mpr ⟨_, hmem, rfl⟩, hne rfl⟩) hAf hok.head
        (fun j hj => hK j (by tauto)) (fun j hj => hl j (.inl hj)) (by rw [← e]; exact hn) (by rw [hl1]; omega)
        (by rw [hl1, hl2]; obtain ⟨h1, h2, h3⟩ := hd.2.2; exact ⟨h1, h2, by omega⟩) hno.1 (fun _ => ⟨by rw [hl1]; omega, h2⟩)
      rw [hl1, hw] at this
      exact this
    · rw [RcDrop.strongL, RcDrop.weaksL, RcDrop.after_append]
      refine drop_fields G k a d fs os K _ A hd (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hfs hok.tail
        (fun j hj => hK j (by tauto)) (fun j hj => ?_) hk (by simp only [RcDrop.after]; omega) hno.2
      have h3 := hl j (.inr hj)
      have h4 := hok j (by simp only [RcDrop.strongL, List.mem_append]; tauto)
      have h5 := RcDrop.owns_le j f
      have h6 := RcDrop.ownsL_le j fs
      rw [← List.count_pos_iff] at hj
      simp only [RcDrop.ownsL, RcDrop.strongL, RcDrop.weaksL, List.count_append, RcDrop.Fits] at h4
      simp only [RcDrop.after]
      omega
  | [], _ :: _, _, _, _, _, _, hf, _, _, _, _, _, _ => hf.elim
  | _ :: _, [], _, _, _, _, _, hf, _, _, _, _, _, _ => hf.elim
termination_by fs => (sizeOf fs, 0)
end
end

end MiniRust.Library
