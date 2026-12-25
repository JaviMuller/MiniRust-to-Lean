import MiniRustEntry.Values.Rc

/-!
# Using the layouts over shared chains

The other side of `MiniRustEntry/Layout/Rc.lean` and `MiniRustEntry/Values/Rc.lean`: what a proof or the entry lemma reads off a chain.

* `RcNode.target`, `Seg.node_mem`: a node's address facts; every node of a segment is an `RcNode`;
* `Seg.evalR_iff`, `RcChainAt.evalR_iff`: payloads given by their own layout predicates, or by one `Rep`;
* `RcChainAt.ext_perm`: the handles outside a chain count, not their order;
* `RcNode.bytes`: a node's bytes as the summaries of `MiniRustStd/Rc/Ref.lean` and `MiniRustStd/Rc/Parts.lean` take them.
-/

namespace MiniRust
open Entry

section
variable {α : Type} {c : RcCfg} {r : Rep α} {A : List Allocation}

/-- A node is a live allocation of its type's size, at an address for it. -/
theorem RcNode.target {M : Machine BasicMemory} {k : Nat} {a : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (h : RcNode c r M.mem.memory.allocations.arr.toList k a s x nx pv ids) : AddrAt c.size 8 a ∧ Entry.Target M c.size 8 k a := by
  obtain ⟨d, h0, h1, h2, -⟩ := h
  exact ⟨⟨h1.2.1, h1.1, h1.2.2⟩, _, by simpa using h0, rfl, rfl, by simp [Allocation.size, h2]⟩

theorem Seg.node_mem {st : Nat → RcState} : ∀ {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List α} {q : Option (Nat × Int)} {ids : List Nat},
    Seg c r A st pv ns xs q ids → ∀ n ∈ ns, ∃ x nx pv i, RcNode c r A n.1 n.2 (st n.1) x nx pv i
  | _, [], [], _, _, _, _, hn => by simp at hn
  | _, (k, a) :: ns, x :: xs, q, _, ⟨i₀, i₁, _, h1, h2⟩, n, hn => by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, _, _, _, h1⟩
    · exact Seg.node_mem h2 n hn
  | _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _ :: _, [], _, _, h, _, _ => h.elim

/-- The payloads by their own predicates (`evalR`), or by `r`. -/
theorem Seg.evalR_iff {st : Nat → RcState} : ∀ {pv : Option (Nat × Int)} {ns : List (Nat × Int)} {xs : List α} {q : Option (Nat × Int)} {ids : List Nat},
    Seg c evalR A st pv ns (xs.map fun x A => r A x) q ids ↔ Seg c r A st pv ns xs q ids
  | _, [], [], _, _ => Iff.rfl
  | _, (k, a) :: ns, x :: xs, q, ids => by
    simp only [List.map_cons, Seg, Seg.evalR_iff (xs := xs)]
    exact Iff.rfl
  | _, [], _ :: _, _, _ => Iff.rfl
  | _, _ :: _, [], _, _ => Iff.rfl

theorem RcChainAt.evalR_iff {circ : Bool} {ns : List (Nat × Int)} {xs : List α} {ext ids : List Nat} :
    RcChainAt c evalR A circ ns (xs.map fun x A => r A x) ext ids ↔ RcChainAt c r A circ ns xs ext ids := by
  simp only [RcChainAt, Seg.evalR_iff]

/-- Only how often a node is in `ext` matters. -/
theorem RcChainAt.ext_perm {circ : Bool} {ns : List (Nat × Int)} {xs : List α} {ext ext' ids : List Nat} (hp : ext.Perm ext')
    (h : RcChainAt c r A circ ns xs ext ids) : RcChainAt c r A circ ns xs ext' ids := by
  obtain ⟨st, h1, h2, h3⟩ := h
  refine ⟨st, h1, h2, fun n hn => ?_⟩
  rw [h3 n hn, List.count_append, List.count_append, hp.count_eq]

/-- **A node's bytes**: the counts, the flag, then the node struct's. -/
theorem RcNode.bytes {k : Nat} {a : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (h : RcNode c r A k a s x nx pv ids) : ∃ dn : Bytes, dn.length = c.size - 24 ∧ BoxAddr a c.size ∧
      A[k]? = some ⟨((u64Bytes s.strong).toList ++ (u64Bytes s.weak).toList ++ i64Bytes s.flag ++ dn).toArray, a, 8, .Heap, true, ()⟩ := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, -⟩ := h
  refine ⟨d.drop 24, by simp [h2], h1, ?_⟩
  have e : d = d.take 8 ++ ((d.drop 8).take 8 ++ ((d.drop 16).take 8 ++ d.drop 24)) := by
    have e3 : (d.drop 16).take 8 ++ d.drop 24 = d.drop 16 := by rw [show 24 = 16 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
    have e2 : (d.drop 8).take 8 ++ d.drop 16 = d.drop 8 := by rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
    rw [e3, e2, List.take_append_drop]
  rw [h0, ← h3, ← h4, ← h5]
  simp only [at8, List.drop_zero, List.append_assoc]
  rw [← e]

end

end MiniRust
