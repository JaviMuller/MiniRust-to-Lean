import MiniRustLean.Library.RcDrop
import MiniRustLean.Proof.LayoutRcUse

/-!
# From the chain layouts to the `Rc` summaries

A singly linked chain whose only handles are its own (an argument by value) is uniquely owned: `RcChainAt.uniq` gives the
precondition of `optRcDrop_summary`, for any node type: each node is its bytes before and after the link.
-/

namespace MiniRust.Library
open MiniRust

section
variable {α : Type} {c : RcCfg} {r : Rep α} {A : List Allocation}

/-- A node's allocation, its bytes as `Library/RcDrop.lean` takes them: `pl` between the borrow flag and the link, `pr` after it. -/
theorem rcNode_uniq (ho : 24 ≤ c.nextOff) (hs : c.nextOff + 8 ≤ c.size) {k : Nat} {a : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)}
    {ids : List Nat} (h : RcNode c r A k a s x nx pv ids) :
    ∃ pl pr : Bytes, A[k]? = some ⟨(rcCellBytes s pl nx pr).toArray, a, 8, .Heap, true, ()⟩ ∧ pl.length = c.nextOff - 24 ∧
      24 + (c.nextOff - 24) + 8 + pr.length = c.size ∧ BoxAddr a c.size := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, -, h7, -⟩ := h
  refine ⟨(d.drop 24).take (c.nextOff - 24), d.drop (c.nextOff + 8), ?_, by simp [h2]; omega, by simp [h2]; omega, h1⟩
  have e4 : (d.drop c.nextOff).take 8 ++ d.drop (c.nextOff + 8) = d.drop c.nextOff := by rw [← List.drop_drop, List.take_append_drop]
  have e3 : (d.drop 24).take (c.nextOff - 24) ++ d.drop c.nextOff = d.drop 24 := by
    rw [show d.drop c.nextOff = (d.drop 24).drop (c.nextOff - 24) by rw [List.drop_drop]; congr 1; omega, List.take_append_drop]
  have e2 : (d.drop 16).take 8 ++ d.drop 24 = d.drop 16 := by rw [show 24 = 16 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  have e1 : (d.drop 8).take 8 ++ d.drop 16 = d.drop 8 := by rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
  have e : rcCellBytes s ((d.drop 24).take (c.nextOff - 24)) nx (d.drop (c.nextOff + 8)) = d := by
    simp only [at8, List.drop_zero] at h3 h4 h5 h7
    rw [rcCellBytes, ← h3, ← h4, ← h5, ← h7]
    simp only [List.append_assoc]
    rw [e4, e3, e2, e1, List.take_append_drop]
  rw [h0, e]

theorem seg_uniq (ho : 24 ≤ c.nextOff) (hs : c.nextOff + 8 ≤ c.size) {st : Nat → RcState} :
    ∀ {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List α} {ids : List Nat},
      Seg c r A st pv ns xs none ids → (∀ n ∈ ns, st n.1 = ⟨1, 1, 0⟩) →
      ∃ ds, ds.length = xs.length ∧ RcUniqAt (c.nextOff - 24) c.size A ns.head? ds (ns.map (·.1)) none
  | _, [], [], _, _, _ => ⟨[], rfl, rfl⟩
  | _, (k, a) :: ns, x :: xs, _, ⟨_, _, _, h1, h2⟩, hst => by
    obtain ⟨pl, pr, g1, g2, g3, g4⟩ := rcNode_uniq ho hs h1
    rw [hst (k, a) (by simp)] at g1
    obtain ⟨ds, hl, hu⟩ := seg_uniq ho hs h2 fun n hn => hst n (by simp [hn])
    have e : headOr ns none = ns.head? := by cases ns <;> rfl
    exact ⟨(pl, pr) :: ds, by simp [hl], rfl, _, g1, g2, g3, g4, e ▸ hu⟩
  | _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim

/-- **A chain held only by its first handle** (`Rep.rcChain`, an `Option<Rc<RefCell<Node>>>` by value) is uniquely owned, its nodes
distinct: `optRcDrop_summary`'s precondition. The link is anywhere in the payload; there is no back link. -/
theorem _root_.MiniRust.RcChainAt.uniq (ho : 24 ≤ c.nextOff) (hs : c.nextOff + 8 ≤ c.size) (hp : c.prevOff = none) {ns : List (Nat × Int)}
    {xs : List α} {ids : List Nat} (h : RcChainAt c r A false ns xs (ns.head?.toList.map (·.1)) ids) :
    ∃ ds, ds.length = xs.length ∧ RcUniqAt (c.nextOff - 24) c.size A ns.head? ds (ns.map (·.1)) none ∧ (ns.map (·.1)).Nodup := by
  obtain ⟨st, h1, h2, h3⟩ := h
  obtain ⟨ds, hl, hu⟩ := seg_uniq ho hs h2 fun n hn => by
    rw [h3 n hn]
    have hc : List.count n.1 (linkTargets ns none ++ ns.head?.toList.map (·.1)) = 1 := by
      have hp : (linkTargets ns none ++ ns.head?.toList.map (·.1)).Perm (ns.map (·.1)) := by
        cases ns with
        | nil => simp [linkTargets]
        | cons m ns => simp [linkTargets]
      rw [hp.count_eq]
      exact List.count_eq_one_of_mem h1 (List.mem_map_of_mem hn)
    simp [hc, prevTargets, hp]
  exact ⟨ds, hl, hu, h1⟩

end

end MiniRust.Library
