import MiniRustLean.Proof.CallHeap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# How much live memory an execution can hold

The allocator never lets two live allocations overlap (`noOverlap`, `BasicMemory::allocate`, spec/mem/basic.md), so
live allocations of `s` bytes together fit the address space: `s ≤ 2 ^ 64`. `Room A s` says that `A` holds pairwise
disjoint live allocations of `s` bytes together. A summary of a recursive function takes it for its caller's
allocations and calls itself with the bytes of one of its own locals added (`Room.push`): `Room.le` then bounds the
depth of the recursion, and with it whatever the recursion builds (the length of a `Vec` it extends at each return).
-/

namespace MiniRust

/-- The allocation `i` of `A` is live, at the address `a`, with `n` bytes. -/
def HoldsBytes (A : List Allocation) (x : Nat × Int × Nat) : Prop :=
  ∃ al : Allocation, A[x.1]? = some al ∧ al.live = true ∧ al.addr = x.2.1 ∧ al.data.size = x.2.2

/-- **`A` holds pairwise disjoint live allocations of `s` bytes together**, inside the address space. -/
def Room (A : List Allocation) (s : Nat) : Prop :=
  ∃ L : List (Nat × Int × Nat), (∀ x ∈ L, HoldsBytes A x ∧ 0 ≤ x.2.1 ∧ x.2.1 + (x.2.2 : Int) ≤ 18446744073709551616) ∧
    L.Pairwise (fun x y => y.2.1 + (y.2.2 : Int) ≤ x.2.1 ∨ x.2.1 + (x.2.2 : Int) ≤ y.2.1) ∧ (L.map (·.2.2)).sum = s

theorem Room.zero (A : List Allocation) : Room A 0 := ⟨[], by simp, .nil, rfl⟩

/-- `Room` reads the live allocations' addresses and sizes only. -/
theorem Room.of_lookup {A B : List Allocation} {s : Nat} (h : Room A s)
    (hB : ∀ (i : Nat) (x : Allocation), A[i]? = some x → x.live = true →
      ∃ y : Allocation, B[i]? = some y ∧ y.live = true ∧ y.addr = x.addr ∧ y.data.size = x.data.size) : Room B s := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, fun x hx => ?_, h2, h3⟩
  obtain ⟨⟨al, e1, e2, e3, e4⟩, h4⟩ := h1 x hx
  obtain ⟨y, f1, f2, f3, f4⟩ := hB _ _ e1 e2
  exact ⟨⟨y, f1, f2, f3.trans e3, f4.trans e4⟩, h4⟩

theorem Room.append {A : List Allocation} {s : Nat} (h : Room A s) (L : List Allocation) : Room (A ++ L) s :=
  h.of_lookup fun i x hx hl =>
    ⟨x, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx, hl, rfl, rfl⟩

/-- **One more live allocation**, fresh for `A`: the allocation `j` past those of `A`. -/
theorem Room.push {A L : List Allocation} {s j : Nat} {a : Int} {d : Array (AbstractByte BasicProvenance)} {al : Align} {kd : AllocationKind}
    {e : Unit} (h : Room A s) (hj : L[j]? = some ⟨d, a, al, kd, true, e⟩) (hf : Fresh A a d.size) (h0 : 0 ≤ a)
    (h1 : a + (d.size : Int) ≤ 18446744073709551616) : Room (A ++ L) (d.size + s) := by
  obtain ⟨K, k1, k2, k3⟩ := h
  refine ⟨(A.length + j, a, d.size) :: K, ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, k2⟩, by simp [k3]⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨_, by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj, rfl, rfl, rfl⟩, h0, h1⟩
    · obtain ⟨⟨b, e1, e2⟩, e3⟩ := k1 x hx
      exact ⟨⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e1).1]; exact e1, e2⟩, e3⟩
  · obtain ⟨⟨b, e1, e2, e3, e4⟩, -⟩ := k1 y hy
    have := hf _ _ e1 e2
    rwa [e3, e4] at this

/-- **Live allocations fit the address space.** -/
theorem Room.le {A : List Allocation} {s : Nat} (h : Room A s) : s ≤ 18446744073709551616 := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  have key : ∀ L : List (Nat × Int × Nat), (∀ x ∈ L, 0 ≤ x.2.1 ∧ x.2.1 + (x.2.2 : Int) ≤ 18446744073709551616) →
      L.Pairwise (fun x y => y.2.1 + (y.2.2 : Int) ≤ x.2.1 ∨ x.2.1 + (x.2.2 : Int) ≤ y.2.1) →
      ∃ S : Finset Nat, S.card = (L.map (·.2.2)).sum ∧ ∀ n ∈ S, ∃ x ∈ L, x.2.1 ≤ n ∧ (n : Int) < x.2.1 + (x.2.2 : Int) := by
    intro L
    induction L with
    | nil => exact fun _ _ => ⟨∅, rfl, by simp⟩
    | cons x L ih =>
      intro hL hp
      obtain ⟨S, s1, s2⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (List.pairwise_cons.mp hp).2
      have hx := hL x List.mem_cons_self
      refine ⟨Finset.Ico x.2.1.toNat (x.2.1.toNat + x.2.2) ∪ S, ?_, fun n hn => ?_⟩
      · rw [Finset.card_union_of_disjoint, Nat.card_Ico, s1, List.map_cons, List.sum_cons, Nat.add_sub_cancel_left]
        rw [Finset.disjoint_left]
        intro n hn hS
        obtain ⟨y, hy, y1, y2⟩ := s2 n hS
        have := (List.pairwise_cons.mp hp).1 y hy
        rw [Finset.mem_Ico] at hn
        omega
      · rcases Finset.mem_union.mp hn with hn | hn
        · rw [Finset.mem_Ico] at hn
          exact ⟨x, List.mem_cons_self, by omega, by omega⟩
        · obtain ⟨y, hy, h⟩ := s2 n hn
          exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
  obtain ⟨S, s1, s2⟩ := key L (fun x hx => (h1 x hx).2) h2
  rw [← s1, ← Nat.card_Ico 0 18446744073709551616 |>.trans (Nat.sub_zero _)]
  refine Finset.card_le_card fun n hn => ?_
  obtain ⟨x, hx, x1, x2⟩ := s2 n hn
  have := (h1 x hx).2
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

end MiniRust
