import MiniRustEntry.Layout.RcUse

/-!
# Two parameters over one chain

`RcJoined`: the layout of a parameter whose list another one (`joins`) continues, in one chain of shared nodes that may be closed
into a ring (`RcJoins` of `MiniRustEntry/Layout/Rc.lean` is the open chain without the footprint of each part).
-/

namespace MiniRust

/-- **`joins k`**: parameters `k` and `j` are one chain, `k`'s nodes `ns₁` (holding `xs₁`) first and
`j`'s `ns₂` (holding `xs₂`) after them, closed into a ring if `circular` and `ns₂` is not empty; `bk`
is `k`'s `Option<Rc<…>>`, and `bj` is `j`'s, the first node of `ns₂`. Both count as strong handles.
`ids₁` is the footprint of `ns₁`, `ids₂` that of `ns₂`. -/
def RcJoined {α : Type} (c : RcCfg) (r : Rep α) (circular : Bool) (a : List Allocation) (xs₁ xs₂ : List α)
    (ids₁ ids₂ : List Nat) (bk bj : Bytes) : Prop :=
  ∃ ns₁ ns₂ st, ns₁.length = xs₁.length ∧ bk = optPtrBytes (ns₁ ++ ns₂).head? ∧ bj = optPtrBytes ns₂.head? ∧
    ((ns₁ ++ ns₂).map (·.1)).Nodup ∧
    Seg c r a st (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).getLast? else none) ns₁ xs₁
      (headOr ns₂ (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).head? else none)) ids₁ ∧
    Seg c r a st (ns₁.getLast?.or (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).getLast? else none)) ns₂ xs₂
      (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).head? else none) ids₂ ∧
    Counted (ns₁ ++ ns₂) st (linkTargets (ns₁ ++ ns₂) (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).head? else none) ++
        ((ns₁ ++ ns₂).head?.toList.map (·.1) ++ ns₂.head?.toList.map (·.1)))
      (prevTargets c (ns₁ ++ ns₂) (if circular && !ns₂.isEmpty then (ns₁ ++ ns₂).getLast? else none))

/-- `RcJoined` is one chain, cut after the first list's nodes. -/
theorem rcJoined_iff {α : Type} {c : RcCfg} {r : Rep α} {circular : Bool} {a : List Allocation} {xs₁ xs₂ : List α}
    {ids : List Nat} {bk bj : Bytes} :
    (∃ ids₁ ids₂, ids = ids₁ ++ ids₂ ∧ RcJoined c r circular a xs₁ xs₂ ids₁ ids₂ bk bj) ↔
      ∃ ns₁ ns₂, ns₁.length = xs₁.length ∧ bk = optPtrBytes (ns₁ ++ ns₂).head? ∧ bj = optPtrBytes ns₂.head? ∧
        RcChainAt c r a (circular && !ns₂.isEmpty) (ns₁ ++ ns₂) (xs₁ ++ xs₂)
          ((ns₁ ++ ns₂).head?.toList.map (·.1) ++ ns₂.head?.toList.map (·.1)) ids := by
  constructor
  · rintro ⟨i₁, i₂, rfl, ns₁, ns₂, st, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨ns₁, ns₂, h1, h2, h3, st, h4, (Seg.append h1).mpr ⟨i₁, i₂, rfl, h5, h6⟩, h7⟩
  · rintro ⟨ns₁, ns₂, h1, h2, h3, st, h4, h5, h7⟩
    obtain ⟨i₁, i₂, rfl, h5, h6⟩ := (Seg.append h1).mp h5
    exact ⟨i₁, i₂, rfl, ns₁, ns₂, st, h1, h2, h3, h4, h5, h6, h7⟩

section
variable {α : Type} {c : RcCfg} {r : Rep α}

/-- **Frame** for `joins`. -/
theorem RcJoined.local_ (hr : r.Good) {circular : Bool} {a a' : List Allocation} {xs₁ xs₂ : List α}
    {ids₁ ids₂ : List Nat} {bk bj : Bytes} (hf : ∀ k ∈ ids₁ ++ ids₂, a'[k]? = a[k]?) :
    RcJoined c r circular a xs₁ xs₂ ids₁ ids₂ bk bj → RcJoined c r circular a' xs₁ xs₂ ids₁ ids₂ bk bj :=
  fun ⟨ns₁, ns₂, st, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨ns₁, ns₂, st, h1, h2, h3, h4, h5.local_ hr fun k hk => hf k (List.mem_append_left _ hk),
      h6.local_ hr fun k hk => hf k (List.mem_append_right _ hk), h7⟩

theorem RcJoined.bound (hr : r.Good) {circular : Bool} {a : List Allocation} {xs₁ xs₂ : List α} {ids₁ ids₂ : List Nat}
    {bk bj : Bytes} (h : RcJoined c r circular a xs₁ xs₂ ids₁ ids₂ bk bj) : ∀ k ∈ ids₁ ++ ids₂, k < a.length := by
  obtain ⟨ns₁, ns₂, -, -, -, h⟩ := rcJoined_iff.mp ⟨_, _, rfl, h⟩
  exact h.bound hr

end

end MiniRust
