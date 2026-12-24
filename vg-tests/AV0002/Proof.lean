import AV0002.Args
import MiniRustLean.Library.CollectSlice

/-! AV-0002's `Impl.Correct` for `rust/bellman_ford.rs` (a test of the proof tools, as `vg-tests/CL0159/Proof.lean`): shortest paths over a
slice of adjacency lists, with the distances in a `Vec<i64>`. That no sum overflows is the binding's restriction (`fit_of_bound`).

The proof is a chain of modules: `Bundle`, `Base`, `Rounds` and `Exit`, `Run`; `Program`; `Args`; this file. They are named `AV0002.<file>`:
from the Rust adapter's folder of a VerificationGym checkout, with `vg-tests` in `LEAN_SRC_PATH` and a folder `out` in `LEAN_PATH`, check them in this
order with `lean -o out/AV0002/<file>.olean`. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
open MiniRust.Entry VG.Rust Problems.AV0002 Problems.AV0002.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
open Problems.AV0002
/-- The edges out of `u`. -/
def row (g : WeightedGraph) (u : Nat) : List (Nat × Int) := (g.adj.getD u #[]).toList

def relaxRow (g : WeightedGraph) (D : List Int) (u : Nat) : List Int := (row g u).foldl (relax u) D

def relaxAll (g : WeightedGraph) (D : List Int) : List Int := (List.range g.size).foldl (relaxRow g) D

def rounds (g : WeightedGraph) (D : List Int) : Nat → List Int
  | 0 => D
  | k + 1 => relaxAll g (rounds g D k)

/-- The distances after the `n - 1` rounds. -/
def dists (g : WeightedGraph) (s : Nat) : List Int := rounds g (start0 g.size s) (g.size - 1)

/-- An edge still relaxes. -/
def Bad (g : WeightedGraph) (D : List Int) : Prop := ∃ u, u < g.size ∧ ∃ e ∈ row g u, D[u]! ≠ INF ∧ D[u]! + e.2 < D[e.1]!

theorem getElem!_set {D : List Int} {v m : Nat} {x : Int} (hv : v < D.length) : (D.set v x)[m]! = if v = m then x else D[m]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split
  · next h => simp [hv]
  · rfl

theorem foldl_row_length (g : WeightedGraph) : ∀ (us : List Nat) (D : List Int), (us.foldl (relaxRow g) D).length = D.length
  | [], _ => rfl
  | u :: us, D => by rw [List.foldl_cons, foldl_row_length g us, relaxRow, foldl_relax_length]

theorem rounds_length (g : WeightedGraph) (D : List Int) : ∀ k, (rounds g D k).length = D.length
  | 0 => rfl
  | k + 1 => by rw [rounds, relaxAll, foldl_row_length, rounds_length g D k]

/-- What a graph in the precondition gives, for its rows. -/
structure Ok (g : WeightedGraph) : Prop where
  tgt : ∀ u, u < g.size → ∀ e ∈ row g u, e.1 < g.size
  wt : ∀ u, u < g.size → ∀ e ∈ row g u, -100000 ≤ e.2 ∧ e.2 ≤ 100000

theorem ok_of_pre {g : WeightedGraph} {s : Nat} (h : bellman_ford_precond g s) : Ok g := by
  obtain ⟨h1, -, -, h3⟩ := h
  refine ⟨fun u hu e he => (h1 u hu).1 e (by simpa [row] using he), fun u hu e he => ?_⟩
  have := h3 u e.1 e.2 ⟨hu, e, by simpa [row] using he, rfl, rfl⟩
  omega

/-! ## No overflow -/

/-- Every distance is `INF` or within `B`. -/
def Bd (n : Nat) (B : Int) (D : List Int) : Prop := D.length = n ∧ ∀ v, v < n → D[v]! = INF ∨ (-B ≤ D[v]! ∧ D[v]! ≤ B)

theorem Bd.mono {n : Nat} {B B' : Int} {D : List Int} (h : Bd n B D) (hB : B ≤ B') : Bd n B' D :=
  ⟨h.1, fun v hv => (h.2 v hv).imp id fun ⟨a, b⟩ => ⟨by omega, by omega⟩⟩

/-- Entries of `es` that go to `u`. -/
def loops (u : Nat) (es : List (Nat × Int)) : Nat := es.countP (·.1 == u)

/-- In row `u`: `dist[u]` within `B0 + l * 10^5`, the others within `B0 + (l + 1) * 10^5`, `l` the self-loops so far. -/
def RowInv (n u : Nat) (B0 : Int) (l : Nat) (D : List Int) : Prop :=
  D.length = n ∧ (D[u]! = INF ∨ (-(B0 + l * 100000) ≤ D[u]! ∧ D[u]! ≤ B0 + l * 100000)) ∧ Bd n (B0 + (l + 1) * 100000) D

theorem rowInv_step {n u : Nat} {B0 : Int} {l : Nat} {D : List Int} {e : Nat × Int} (h : RowInv n u B0 l D) (he : e.1 < n)
    (hw : -100000 ≤ e.2 ∧ e.2 ≤ 100000) : RowInv n u B0 (l + if e.1 = u then 1 else 0) (relax u D e) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : Bd n (B0 + ((l + if e.1 = u then 1 else 0 : Nat) + 1) * 100000) D := h3.mono (by split <;> push_cast <;> omega)
  by_cases hc : D[u]! ≠ INF ∧ D[u]! + e.2 < D[e.1]!
  · have hr := h2.resolve_left hc.1
    rw [relax, ite_eq_left hc]
    have hr1 := hr.1
    have hr2 := hr.2
    clear hr
    refine ⟨by simpa using h1, ?_, by simpa using h1, fun v hv => ?_⟩
    · rw [getElem!_set (by omega)]
      by_cases h : e.1 = u
      · rw [ite_eq_left h, ite_eq_left h]; right; push_cast; omega
      · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]; exact h2
    · rw [getElem!_set (by omega)]
      by_cases h : e.1 = v
      · rw [ite_eq_left h]; right; split <;> push_cast <;> omega
      · rw [ite_eq_right h]; exact hm.2 v hv
  · rw [relax, ite_eq_right hc]
    refine ⟨h1, h2.imp id fun ⟨a, b⟩ => ?_, hm⟩
    generalize D[u]! = du at a b
    constructor <;> split <;> push_cast <;> omega

theorem loops_append (u : Nat) (a : List (Nat × Int)) (e : Nat × Int) : loops u (a ++ [e]) = loops u a + if e.1 = u then 1 else 0 := by
  unfold loops; rw [List.countP_append, List.countP_singleton]; simp

theorem rowInv_foldl {n u : Nat} {B0 : Int} {D : List Int} (hu : u < n) (hB : 0 ≤ B0) (h : Bd n B0 D) : ∀ es : List (Nat × Int),
    (∀ e ∈ es, e.1 < n ∧ -100000 ≤ e.2 ∧ e.2 ≤ 100000) → RowInv n u B0 (loops u es) (es.foldl (relax u) D) := by
  intro es
  induction es using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨h.1, ?_, h.mono (by simp [loops])⟩
    simpa [loops] using h.2 u hu
  | append_singleton es e ih =>
    intro he
    rw [List.foldl_append, loops_append]
    have h1 := ih fun x hx => he x (List.mem_append_left _ hx)
    obtain ⟨h2, h3⟩ := he e (by simp)
    exact rowInv_step h1 h2 h3

theorem bd_row {g : WeightedGraph} (hg : Ok g) {u : Nat} {B0 : Int} {D : List Int} (hu : u < g.size) (hB : 0 ≤ B0) (h : Bd g.size B0 D) :
    Bd g.size (B0 + (loops u (row g u) + 1) * 100000) (relaxRow g D u) :=
  (rowInv_foldl hu hB h _ fun e he => ⟨hg.tgt u hu e he, hg.wt u hu e he⟩).2.2

/-- The self-loops of the first `i` rows. -/
def loopsTo (g : WeightedGraph) (i : Nat) : Nat := ((List.range i).map fun u => loops u (row g u)).sum

theorem loopsTo_succ (g : WeightedGraph) (i : Nat) : loopsTo g (i + 1) = loopsTo g i + loops i (row g i) := by
  simp [loopsTo, List.range_succ]

theorem loopsTo_mono (g : WeightedGraph) {i j : Nat} (h : i ≤ j) : loopsTo g i ≤ loopsTo g j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.le_refl _
    · rw [loopsTo_succ]; exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem bd_rows {g : WeightedGraph} (hg : Ok g) {B0 : Int} {D : List Int} (hB : 0 ≤ B0) (h : Bd g.size B0 D) : ∀ i, i ≤ g.size →
    Bd g.size (B0 + (i + loopsTo g i) * 100000) ((List.range i).foldl (relaxRow g) D) := by
  intro i
  induction i with
  | zero => intro _; simpa [loopsTo] using h
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.foldl_append, loopsTo_succ]
    have := bd_row hg (u := i) (by omega) (by positivity) (ih (by omega))
    refine this.mono ?_
    push_cast; ring_nf; omega

/-- The bound of a round. -/
abbrev R (g : WeightedGraph) : Nat := (g.size + loopsTo g g.size) * 100000

theorem bd_rounds {g : WeightedGraph} (hg : Ok g) {D : List Int} (h : Bd g.size 0 D) : ∀ k, Bd g.size (k * R g : Nat) (rounds g D k)
  | 0 => by simpa [rounds] using h
  | k + 1 => by
    have := bd_rows hg (by positivity) (bd_rounds hg h k) g.size (Nat.le_refl _)
    refine this.mono ?_
    simp only [R]; push_cast; ring_nf; omega

theorem bd_start0 {n s : Nat} : Bd n 0 (start0 n s) := by
  refine ⟨by simp [start0], fun v hv => ?_⟩
  simp only [start0, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_replicate]
  split
  · next h => subst h; rw [ite_eq_left hv]; right; simp
  · left; simp [List.getElem?_replicate, hv]

/-- The restriction of the translation. -/
def Fit (g : WeightedGraph) : Prop := g.size * R g ≤ 9223372036854775807

/-- **`dist[u] + w` fits `i64`** in round `k`, at row `u`, after the entries `a`. -/
theorem add_fits {g : WeightedGraph} (hg : Ok g) (hf : Fit g) {s k u : Nat} (hk : k < g.size) (hu : u < g.size) {a b : List (Nat × Int)} {e : Nat × Int}
    (hr : row g u = a ++ e :: b) :
    let D := a.foldl (relax u) ((List.range u).foldl (relaxRow g) (rounds g (start0 g.size s) k))
    D[u]! ≠ INF → -9223372036854775807 < D[u]! + e.2 ∧ D[u]! + e.2 < INF := by
  intro D hD
  have h1 := bd_rows hg (by positivity) (bd_rounds hg (bd_start0 (s := s)) k) u (by omega)
  have hes : ∀ x ∈ a ++ e :: b, x.1 < g.size ∧ -100000 ≤ x.2 ∧ x.2 ≤ 100000 := fun x hx => ⟨hg.tgt u hu x (hr ▸ hx), hg.wt u hu x (hr ▸ hx)⟩
  have h2 := (rowInv_foldl hu (by positivity) h1 a fun x hx => hes x (List.mem_append_left _ hx)).2.1.resolve_left hD
  have hw := (hes e (by simp)).2
  have h3 : loops u a ≤ loops u (row g u) := by rw [hr]; unfold loops; rw [List.countP_append]; omega
  have h4 : loopsTo g u + loops u (row g u) ≤ loopsTo g g.size := by rw [← loopsTo_succ]; exact loopsTo_mono g (by omega)
  have h5 : k * R g + (u + loopsTo g u) * 100000 + loops u a * 100000 + 100000 ≤ g.size * R g := by
    have : (k + 1) * R g ≤ g.size * R g := Nat.mul_le_mul_right _ hk
    have e1 : (k + 1) * R g = k * R g + (g.size + loopsTo g g.size) * 100000 := by simp only [R]; ring
    omega
  unfold Fit at hf
  have h6 : g.size * R g = (g.size * (g.size + loopsTo g g.size)) * 100000 := by simp only [R]; ring
  generalize g.size * (g.size + loopsTo g g.size) = T at h6
  have h7 : ((k * R g : Nat) : Int) + (u + loopsTo g u) * 100000 + loops u a * 100000 + 100000 ≤ T * 100000 := by
    rw [h6] at h5; exact_mod_cast h5
  rw [h6] at hf
  have hD' : D[u]! = (a.foldl (relax u) ((List.range u).foldl (relaxRow g) (rounds g (start0 g.size s) k)))[u]! := rfl
  refine ⟨?_, show _ < (9223372036854775807 : Int) from ?_⟩ <;> omega

theorem add_fits_last {g : WeightedGraph} (hg : Ok g) (hf : Fit g) {s u : Nat} (h0 : 0 < g.size) (hu : u < g.size) {e : Nat × Int} (he : e ∈ row g u) :
    (dists g s)[u]! ≠ INF → -9223372036854775807 < (dists g s)[u]! + e.2 ∧ (dists g s)[u]! + e.2 < INF := by
  intro hD
  have h1 := (bd_rounds hg (bd_start0 (s := s)) (g.size - 1)).2 u hu
  have h2 := h1.resolve_left hD
  have hw := hg.wt u hu e he
  have h5 : (g.size - 1) * R g + 100000 ≤ g.size * R g := by
    have e1 : g.size * R g = (g.size - 1) * R g + R g := by conv => lhs; rw [show g.size = (g.size - 1) + 1 by omega]
                                                            rw [Nat.add_mul, Nat.one_mul]
    have : 100000 ≤ R g := by simp only [R]; omega
    omega
  unfold Fit at hf
  have h6 : g.size * R g = (g.size * (g.size + loopsTo g g.size)) * 100000 := by simp only [R]; ring
  generalize g.size * (g.size + loopsTo g g.size) = T at h6
  have h7 : (((g.size - 1) * R g : Nat) : Int) + 100000 ≤ T * 100000 := by rw [h6] at h5; exact_mod_cast h5
  rw [h6] at hf
  unfold dists at *
  refine ⟨?_, show _ < (9223372036854775807 : Int) from ?_⟩ <;> omega

/-! ## Correctness of the algorithm -/

/-- A walk from `u` to `v` over the vertices `p`, of weight `w`. -/
inductive Walk (g : WeightedGraph) : Nat → Nat → List Nat → Int → Prop
  | one (u : Nat) : Walk g u u [u] 0
  | cons {u x v : Nat} {p : List Nat} {w w' : Int} : g.has_edge u x w → Walk g x v p w' → Walk g u v (u :: p) (w + w')

theorem Walk.head {g : WeightedGraph} {u v : Nat} {p : List Nat} {w : Int} (h : Walk g u v p w) : ∃ q, p = u :: q := by
  cases h <;> exact ⟨_, rfl⟩

theorem Walk.path {g : WeightedGraph} {u v : Nat} {p : List Nat} {w : Int} (h : Walk g u v p w) :
    g.is_path p ∧ p.head? = some u ∧ p.getLast? = some v ∧ g.path_has_weight p w := by
  induction h with
  | one u => simp [WeightedGraph.is_path, WeightedGraph.path_has_weight]
  | @cons u x v p w w' he hw ih =>
    obtain ⟨q, rfl⟩ := hw.head
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨⟨by simp, ⟨w, he⟩, h1⟩, rfl, ?_, w, w', he, h4, rfl⟩
    rw [List.getLast?_cons_cons]; exact h3

theorem Walk.of_path {g : WeightedGraph} : ∀ (p : List Nat) (u v : Nat) (w : Int), g.is_path p → p.head? = some u → p.getLast? = some v →
    g.path_has_weight p w → Walk g u v p w
  | [], _, _, _, _, h, _, _ => by simp at h
  | [a], u, v, w, _, h1, h2, h3 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2
    simp only [WeightedGraph.path_has_weight] at h3
    subst h3; exact .one _
  | a :: b :: r, u, v, w, h0, h1, h2, h3 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    obtain ⟨w1, w2, h4, h5, rfl⟩ := h3
    exact .cons h4 (Walk.of_path (b :: r) b v w2 h0.2.2 rfl (by rwa [List.getLast?_cons_cons] at h2) h5)

theorem Walk.append {g : WeightedGraph} {u x v : Nat} {p q : List Nat} {w w' : Int} (h : Walk g u x p w) (h' : Walk g x v (x :: q) w') :
    Walk g u v (p ++ q) (w + w') := by
  induction h with
  | one u => simpa using h'
  | cons he _ ih => rw [List.cons_append, Int.add_assoc]; exact .cons he (ih h')

theorem Walk.split {g : WeightedGraph} : ∀ (a : List Nat) {u v x : Nat} {b : List Nat} {w : Int}, Walk g u v (a ++ x :: b) w →
    ∃ w1 w2, Walk g u x (a ++ [x]) w1 ∧ Walk g x v (x :: b) w2 ∧ w = w1 + w2
  | [], u, v, x, b, w, h => by
    obtain ⟨q, hq⟩ := h.head
    simp only [List.nil_append, List.cons.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    exact ⟨0, w, .one _, h, by omega⟩
  | c :: a, u, v, x, b, w, h => by
    rw [List.cons_append] at h
    generalize hr : a ++ x :: b = r at h
    cases h with
    | one => simp at hr
    | cons he hw =>
      subst hr
      obtain ⟨w1, w2, h1, h2, rfl⟩ := Walk.split a hw
      exact ⟨_, w2, .cons he h1, h2, by omega⟩

theorem Walk.lt {g : WeightedGraph} (hg : Ok g) {u v : Nat} {p : List Nat} {w : Int} (h : Walk g u v p w) (hu : u < g.size) :
    (∀ x ∈ p, x < g.size) ∧ v < g.size := by
  induction h with
  | one u => simpa using hu
  | cons he _ ih =>
    obtain ⟨-, e, h1, rfl, rfl⟩ := he
    obtain ⟨h2, h3⟩ := ih (hg.tgt _ hu e (by simpa [row] using h1))
    exact ⟨by simpa using ⟨hu, h2⟩, h3⟩

theorem Walk.weight {g : WeightedGraph} (hg : Ok g) {u v : Nat} {p : List Nat} {w : Int} (h : Walk g u v p w) : w ≤ (p.length - 1 : Int) * 100000 := by
  induction h with
  | one u => simp
  | cons he hw ih =>
    obtain ⟨h0, e, h1, rfl, rfl⟩ := he
    have := hg.wt _ h0 e (by simpa [row] using h1)
    rw [List.length_cons]; push_cast; omega

/-- No negative cycle is reachable from `s`. -/
def NoNeg (g : WeightedGraph) (s : Nat) : Prop := ∀ x p q w w', Walk g s x p w → Walk g x x q w' → 0 ≤ w'

theorem dup_split {p : List Nat} (h : ¬ p.Nodup) : ∃ x a b c, p = a ++ x :: (b ++ x :: c) := by
  induction p with
  | nil => simp at h
  | cons y p ih =>
    by_cases hy : y ∈ p
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hy
      exact ⟨y, [], b, c, rfl⟩
    · obtain ⟨x, a, b, c, rfl⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨hy, hn⟩))
      exact ⟨x, y :: a, b, c, rfl⟩

theorem short_walk {g : WeightedGraph} (hg : Ok g) {s : Nat} (hs : s < g.size) (hn : NoNeg g s) : ∀ (k : Nat) (p : List Nat) (v : Nat) (w : Int), p.length ≤ k →
    Walk g s v p w → ∃ p' w', Walk g s v p' w' ∧ p'.length ≤ g.size ∧ w' ≤ w := by
  intro k
  induction k with
  | zero => intro p v w hk h; obtain ⟨q, rfl⟩ := h.head; simp at hk
  | succ k ih =>
    intro p v w hk h
    by_cases hp : p.length ≤ g.size
    · exact ⟨p, w, h, hp, le_refl _⟩
    · have hd : ¬ p.Nodup := fun hd => hp (by
        have h1 : p ⊆ List.range g.size := fun x hx => List.mem_range.mpr ((h.lt hg hs).1 x hx)
        simpa using (List.subperm_of_subset hd h1).length_le)
      obtain ⟨x, a, b, c, rfl⟩ := dup_split hd
      obtain ⟨w1, w2, h1, h2, rfl⟩ := Walk.split a h
      obtain ⟨w3, w4, h3, h4, rfl⟩ := Walk.split (x :: b) (by simpa using h2)
      have h5 := hn _ _ _ _ _ h1 h3
      obtain ⟨p', w', h6, h7, h8⟩ := ih _ v _ (by simp at hk ⊢; omega) (h1.append h4)
      exact ⟨p', w', h6, h7, by omega⟩

/-! ### One pass -/

theorem relax_le {n u : Nat} {D : List Int} {e : Nat × Int} (hD : D.length = n) (he : e.1 < n) (v : Nat) : (relax u D e)[v]! ≤ D[v]! := by
  unfold relax
  split
  · next h => rw [getElem!_set (by omega)]; split
              · next h' => subst h'; exact Int.le_of_lt h.2
              · exact le_refl _
  · exact le_refl _

theorem foldl_relax_le {n u : Nat} (v : Nat) : ∀ (es : List (Nat × Int)) (D : List Int), D.length = n → (∀ e ∈ es, e.1 < n) →
    (es.foldl (relax u) D)[v]! ≤ D[v]!
  | [], D, _, _ => le_refl _
  | e :: es, D, h, he => (foldl_relax_le v es (relax u D e) (by rw [relax_length, h]) fun x hx => he x (by simp [hx])).trans
      (relax_le h (he e (by simp)) v)

theorem foldl_relax_edge {n u : Nat} : ∀ (es : List (Nat × Int)) (D : List Int), D.length = n → (∀ e ∈ es, e.1 < n) → D[u]! < INF →
    ∀ e ∈ es, (es.foldl (relax u) D)[e.1]! ≤ D[u]! + e.2
  | [], _, _, _, _, _, h => by simp at h
  | x :: es, D, hD, hes, hu, e, he => by
    have h1 : (relax u D x).length = n := by rw [relax_length, hD]
    have h2 : ∀ e ∈ es, e.1 < n := fun y hy => hes y (by simp [hy])
    have h3 := relax_le (u := u) hD (hes x (by simp)) u
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · refine (foldl_relax_le e.1 es _ h1 h2).trans ?_
      have hx := hes e (by simp)
      unfold relax
      by_cases h : D[u]! ≠ INF ∧ D[u]! + e.2 < D[e.1]!
      · rw [ite_eq_left h, getElem!_set (by omega), ite_eq_left rfl]
      · rw [ite_eq_right h]
        have h4 : D[u]! ≠ INF := by omega
        exact not_lt.mp fun h5 => h ⟨h4, h5⟩
    · have := foldl_relax_edge (u := u) es (relax u D x) h1 h2 (by omega) e he
      omega

theorem foldl_row_le {g : WeightedGraph} (hg : Ok g) (v : Nat) : ∀ (us : List Nat) (D : List Int), D.length = g.size → (∀ u ∈ us, u < g.size) →
    (us.foldl (relaxRow g) D)[v]! ≤ D[v]!
  | [], _, _, _ => le_refl _
  | u :: us, D, hD, hu => (foldl_row_le hg v us (relaxRow g D u) (by rw [relaxRow, foldl_relax_length, hD]) fun x hx => hu x (by simp [hx])).trans
      (foldl_relax_le v _ D hD (hg.tgt u (hu u (by simp))))

theorem foldl_row_edge {g : WeightedGraph} (hg : Ok g) : ∀ (us : List Nat) (D : List Int), D.length = g.size → (∀ u ∈ us, u < g.size) →
    ∀ u ∈ us, D[u]! < INF → ∀ e ∈ row g u, (us.foldl (relaxRow g) D)[e.1]! ≤ D[u]! + e.2
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | x :: us, D, hD, hus, u, hu, hlt, e, he => by
    have h1 : (relaxRow g D x).length = g.size := by rw [relaxRow, foldl_relax_length, hD]
    have h2 : ∀ u ∈ us, u < g.size := fun y hy => hus y (by simp [hy])
    have h3 := foldl_relax_le (u := x) u (row g x) D hD (hg.tgt x (hus x (by simp)))
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (foldl_row_le hg e.1 us _ h1 h2).trans (foldl_relax_edge _ D hD (hg.tgt u (hus u (by simp))) hlt e he)
    · have h4 : (relaxRow g D x)[u]! ≤ D[u]! := h3
      have := foldl_row_edge hg us (relaxRow g D x) h1 h2 u hu (by omega) e he
      omega

theorem rounds_le {g : WeightedGraph} (hg : Ok g) (v : Nat) {D : List Int} (hD : D.length = g.size) : ∀ k, (rounds g D k)[v]! ≤ D[v]!
  | 0 => le_refl _
  | k + 1 => (foldl_row_le hg v _ _ (by rw [rounds_length, hD]) fun _ h => List.mem_range.mp h).trans (rounds_le hg v hD k)

/-! ### The distances are weights of walks -/

/-- Every distance that is not `INF` is the weight of a walk from `s`. -/
def Snd (g : WeightedGraph) (s : Nat) (D : List Int) : Prop := D.length = g.size ∧ ∀ v, v < g.size → D[v]! ≠ INF → ∃ p, Walk g s v p D[v]!

theorem snd_relax {g : WeightedGraph} (hg : Ok g) {s u : Nat} {D : List Int} {e : Nat × Int} (hu : u < g.size) (he : e ∈ row g u) (h : Snd g s D) :
    Snd g s (relax u D e) := by
  refine ⟨by rw [relax_length, h.1], fun v hv => ?_⟩
  have h1 := hg.tgt u hu e he
  unfold relax
  split
  · next hc =>
    rw [getElem!_set (by rw [h.1]; exact h1)]
    split
    · next h' =>
      intro _
      subst h'
      obtain ⟨p, hp⟩ := h.2 u hu hc.1
      have h2 : Walk g u e.1 [u, e.1] (e.2 + 0) := .cons ⟨hu, e, by simpa [row] using he, rfl, rfl⟩ (.one _)
      rw [Int.add_zero] at h2
      exact ⟨_, hp.append h2⟩
    · exact h.2 v hv
  · exact h.2 v hv

theorem snd_foldl {g : WeightedGraph} (hg : Ok g) {s u : Nat} (hu : u < g.size) : ∀ (es : List (Nat × Int)) (D : List Int), (∀ e ∈ es, e ∈ row g u) → Snd g s D →
    Snd g s (es.foldl (relax u) D)
  | [], _, _, h => h
  | e :: es, D, he, h => snd_foldl hg hu es _ (fun x hx => he x (by simp [hx])) (snd_relax hg hu (he e (by simp)) h)

theorem snd_rows {g : WeightedGraph} (hg : Ok g) {s : Nat} : ∀ (us : List Nat) (D : List Int), (∀ u ∈ us, u < g.size) → Snd g s D →
    Snd g s (us.foldl (relaxRow g) D)
  | [], _, _, h => h
  | u :: us, D, hu, h => snd_rows hg us _ (fun x hx => hu x (by simp [hx])) (snd_foldl hg (hu u (by simp)) _ D (fun _ h => h) h)

theorem start0_get {n s v : Nat} (hv : v < n) : (start0 n s)[v]! = if s = v then 0 else INF := by
  simp only [start0, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_replicate]
  split
  · next h => subst h; simp [hv]
  · simp [hv]

theorem snd_rounds {g : WeightedGraph} (hg : Ok g) {s : Nat} : ∀ k, Snd g s (rounds g (start0 g.size s) k)
  | 0 => by
    refine ⟨by simp [rounds, start0], fun v hv => ?_⟩
    rw [rounds, start0_get hv]
    split
    · next h => subst h; exact fun _ => ⟨_, .one _⟩
    · intro h; exact absurd rfl h
  | k + 1 => snd_rows hg _ _ (fun _ h => List.mem_range.mp h) (snd_rounds hg k)

/-- After `k` rounds no walk of `k` edges is shorter. -/
theorem rounds_short {g : WeightedGraph} (hg : Ok g) (hn : g.size ≤ 100000) {s : Nat} (hs : s < g.size) : ∀ k, k ≤ g.size → ∀ (p : List Nat) (v : Nat) (w : Int),
    p.length ≤ k + 1 → Walk g s v p w → (rounds g (start0 g.size s) k)[v]! ≤ w := by
  intro k
  induction k with
  | zero =>
    intro _ p v w hp h
    cases h with
    | one => rw [rounds, start0_get hs, ite_eq_left rfl]
    | cons he hw => obtain ⟨q, rfl⟩ := hw.head; simp at hp
  | succ k ih =>
    intro hk p v w hp h
    -- the last edge
    rcases List.eq_nil_or_concat p with rfl | ⟨q, y, rfl⟩
    · obtain ⟨q, hq⟩ := h.head; simp at hq
    rcases List.eq_nil_or_concat q with rfl | ⟨a, x, rfl⟩
    · have h0 := ih (by omega) _ v w (by simp) h
      exact (foldl_row_le hg v _ _ (by rw [rounds_length]; simp [start0]) fun _ h => List.mem_range.mp h).trans h0
    · rw [List.concat_eq_append, List.concat_eq_append, List.append_assoc] at h
      obtain ⟨w1, w2, h1, h2, rfl⟩ := Walk.split a (by simpa using h)
      cases h2 with
      | cons he hw =>
        cases hw with
        | one =>
          have hx := h1.lt hg hs
          have hl : (a ++ [x]).length ≤ k + 1 := by simp at hp ⊢; omega
          have h3 := ih (by omega) _ x w1 hl h1
          have h4 := h1.weight hg
          obtain ⟨-, e, h5, rfl, rfl⟩ := he
          have := foldl_row_edge hg (List.range g.size) (rounds g (start0 g.size s) k) (by rw [rounds_length]; simp [start0])
            (fun _ h => List.mem_range.mp h) x (List.mem_range.mpr hx.2)
            (show _ < (9223372036854775807 : Int) by omega) e (by simpa [row] using h5)
          rw [rounds, relaxAll]
          omega
        | cons _ hw => obtain ⟨q, hq⟩ := hw.head; simp at hq

theorem bad_neg {g : WeightedGraph} (hg : Ok g) (hn : g.size ≤ 100000) {s : Nat} (hs : s < g.size) (hb : Bad g (dists g s)) : ¬ NoNeg g s := by
  intro hN
  obtain ⟨u, hu, e, he, h1, h2⟩ := hb
  obtain ⟨p, hp⟩ := (snd_rounds hg (s := s) (g.size - 1)).2 u hu h1
  have h3 : Walk g u e.1 [u, e.1] (e.2 + 0) := .cons ⟨hu, e, by simpa [row] using he, rfl, rfl⟩ (.one _)
  obtain ⟨p', w', h4, h5, h6⟩ := short_walk hg hs hN _ _ _ _ (le_refl _) (hp.append h3)
  have := rounds_short hg hn hs (g.size - 1) (by omega) p' e.1 w' (by omega) h4
  unfold dists at *
  omega

theorem good_walk {g : WeightedGraph} (hg : Ok g) (hf : Fit g) {s : Nat} (hs : s < g.size) (hb : ¬ Bad g (dists g s)) {u v : Nat} {p : List Nat} {w : Int}
    (h : Walk g u v p w) : u < g.size → (dists g s)[u]! ≠ INF → (dists g s)[v]! ≠ INF ∧ (dists g s)[v]! ≤ (dists g s)[u]! + w := by
  induction h with
  | one u => exact fun _ h => ⟨h, by omega⟩
  | @cons u x v p w w' he hw ih =>
    intro hu h
    obtain ⟨-, e, h1, rfl, rfl⟩ := he
    have h1 : e ∈ row g u := by simpa [row] using h1
    have h2 := (add_fits_last hg hf (by omega) hu h1 h).2
    have h3 : (dists g s)[e.1]! ≤ (dists g s)[u]! + e.2 := not_lt.mp fun h3 => hb ⟨u, hu, e, h1, h, h3⟩
    obtain ⟨h4, h5⟩ := ih (hg.tgt u hu e h1) (by omega)
    exact ⟨h4, by omega⟩

/-- The program's result from the distances. -/
def result (D : List Int) : List (Option Int) := D.map fun d => if d = INF then none else some d

/-- **The specification half.** -/
theorem spec_ok {g : WeightedGraph} {s : Nat} (hpre : bellman_ford_precond g s) (hf : Fit g) :
    (Bad g (dists g s) → bellman_ford_postcond g s none hpre) ∧
    (¬ Bad g (dists g s) → bellman_ford_postcond g s (some (result (dists g s))) hpre) := by
  have hg := ok_of_pre hpre
  have hs := hpre.2.1
  have hn := hpre.2.2.1
  constructor
  · intro hb
    have h := bad_neg hg hn hs hb
    unfold NoNeg at h
    simp only [not_forall, not_le] at h
    obtain ⟨x, p, q, w, w', h1, h2, h3⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := h1.path
    obtain ⟨b1, b2, b3, b4⟩ := h2.path
    refine ⟨q, w', b1, ?_, b2.trans b3.symm, b4, h3, p, a1, a2, a3.trans b2.symm⟩
    cases h2 with
    | one => simp at h3
    | cons _ hw => obtain ⟨r, rfl⟩ := hw.head; simp
  · intro hb
    have hS := snd_rounds hg (s := s) (g.size - 1)
    have hs0 : (dists g s)[s]! ≤ 0 := by
      have := rounds_le hg s (D := start0 g.size s) (by simp [start0]) (g.size - 1)
      rwa [start0_get hs, ite_eq_left rfl] at this
    have hs1 : (dists g s)[s]! ≠ INF := by intro h; rw [h] at hs0; exact absurd hs0 (by decide)
    have hw : ∀ v p w, Walk g s v p w → (dists g s)[v]! ≠ INF ∧ (dists g s)[v]! ≤ w := fun v p w h => by
      obtain ⟨h1, h2⟩ := good_walk hg hf hs hb h hs hs1
      exact ⟨h1, by omega⟩
    refine ⟨by rw [result, List.length_map]; exact hS.1, fun v hv => ?_⟩
    have hv' : v < (dists g s).length := by rw [show (dists g s).length = g.size from hS.1]; exact hv
    have e : (result (dists g s)).getD v none = if (dists g s)[v]! = INF then none else some (dists g s)[v]! := by
      rw [result, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hv']; rfl
    rw [e]
    by_cases h : (dists g s)[v]! = INF
    · rw [ite_eq_left h]
      rintro ⟨p, h1, h2, h3⟩
      have : ∃ w, g.path_has_weight p w := by
        clear h2 h3 e
        induction p with
        | nil => exact ⟨0, rfl⟩
        | cons a r ih =>
          cases r with
          | nil => exact ⟨0, rfl⟩
          | cons b r => obtain ⟨-, ⟨w, hw⟩, h5⟩ := h1; obtain ⟨w', hw'⟩ := ih h5; exact ⟨w + w', w, w', hw, hw', rfl⟩
      obtain ⟨w, h4⟩ := this
      exact (hw v p w (.of_path p s v w h1 h2 h3 h4)).1 h
    · rw [ite_eq_right h]
      obtain ⟨p, hp⟩ := hS.2 v hv h
      exact ⟨⟨p, hp.path⟩, fun q w h1 h2 h3 h4 => (hw v q w (.of_path q s v w h1 h2 h3 h4)).2⟩

/-! ## The rows in memory and the graph -/

/-- The rows the program holds are those of the graph. -/
structure RowsOf (rows : List Row) (g : WeightedGraph) : Prop where
  len : rows.length = g.size
  row : ∀ u, u < g.size → rowE rows u = row g u

theorem RowsOf.ok {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (hg : Ok g) : RowsOk rows := by
  intro u hu e he
  have hu' : u < g.size := h.len ▸ hu
  rw [h.row u hu'] at he
  exact ⟨h.len ▸ hg.tgt u hu' e he, hg.wt u hu' e he⟩

theorem RowsOf.passTo {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (D : List Int) : ∀ u, u ≤ g.size →
    passTo rows D u = (List.range u).foldl (relaxRow g) D
  | 0, _ => rfl
  | u + 1, hu => by
    rw [passTo_succ, RowsOf.passTo h D u (by omega), h.row u (by omega), List.range_succ, List.foldl_append]; rfl

theorem RowsOf.rounds {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (D : List Int) : ∀ t, roundsOf rows D t = rounds g D t
  | 0 => rfl
  | t + 1 => by rw [roundsOf, RowsOf.rounds h D t, h.len, h.passTo _ _ (Nat.le_refl _)]; rfl

theorem RowsOf.fits {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (hg : Ok g) (hf : Fit g) (s : Nat) {t : Nat} (ht : t < g.size) :
    PassFits rows (roundsOf rows (start0 g.size s) t) := by
  intro u hu a e b he
  have hu' : u < g.size := h.len ▸ hu
  rw [h.rounds, h.passTo _ u (by omega)]
  intro hD
  have := add_fits hg hf ht hu' (s := s) ((h.row u hu').symm.trans he) hD
  exact ⟨by omega, Int.lt_trans this.2 (by decide)⟩

theorem start0_I64 (n s : Nat) : ∀ x ∈ start0 n s, I64 x :=
  I64_set (fun y hy => by obtain ⟨-, rfl⟩ := List.mem_replicate.mp hy; simp [I64_iff]) (by simp [I64_iff])

theorem RowsOf.i64 {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (hg : Ok g) (hf : Fit g) (s : Nat) : ∀ t, t < g.size →
    ∀ x ∈ roundsOf rows (start0 g.size s) t, I64 x
  | 0, _ => start0_I64 _ _
  | t + 1, ht => by
    rw [roundsOf]
    exact passTo_I64 (RowsOf.i64 h hg hf s t (by omega)) (h.fits hg hf s (by omega)) _ (Nat.le_refl _)

theorem RowsOf.last {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) (hg : Ok g) (hf : Fit g) (s : Nat) : ∀ u, u < g.size → ∀ e ∈ rowE rows u,
    (dists g s)[u]! ≠ INF → -9223372036854775808 ≤ (dists g s)[u]! + e.2 ∧ (dists g s)[u]! + e.2 < 9223372036854775808 := by
  intro u hu e he hD
  rw [h.row u hu] at he
  have := add_fits_last hg hf (by omega) hu he hD
  exact ⟨by omega, Int.lt_trans this.2 (by decide)⟩

theorem RowsOf.bad {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) {D : List Int} (hb : ∃ v, v < g.size ∧ ∃ e ∈ rowE rows v, BadE v D e) : Bad g D := by
  obtain ⟨v, hv, e, he, h1⟩ := hb
  exact ⟨v, hv, e, h.row v hv ▸ he, h1⟩

theorem RowsOf.good {rows : List Row} {g : WeightedGraph} (h : RowsOf rows g) {D : List Int} (hb : ∀ v, 0 ≤ v → v < g.size → ∀ e ∈ rowE rows v, ¬ BadE v D e) : ¬ Bad g D := by
  rintro ⟨v, hv, e, he, h1⟩
  exact hb v (Nat.zero_le _) hv e (h.row v hv ▸ he) h1

theorem selfLoops_eq (g : WeightedGraph) : Problems.AV0002.rust.selfLoops g = loopsTo g g.size := rfl

/-- The restriction of `rust/Impl.lean`. -/
theorem fit_of_bound {g : WeightedGraph} (h : VG.Rust.I64 (g.size * (g.size + Problems.AV0002.rust.selfLoops g) * 100000 : Nat)) : Fit g := by
  have h' : ((g.size * (g.size + Problems.AV0002.rust.selfLoops g) * 100000 : Nat) : Int) ≤ 9223372036854775807 := h.2
  have e : g.size * R g = g.size * (g.size + Problems.AV0002.rust.selfLoops g) * 100000 := by
    rw [selfLoops_eq]; simp only [R]; rw [Nat.mul_assoc]
  unfold Fit
  rw [e]
  exact_mod_cast h'
end

/-! ## The callees outside the bundle -/

theorem outside_drop {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
    (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes) (hB : VecBuf 8 8 pre cap p d) (h0 : 0 ≤ n) (h1 : n ≤ cap) :
    DropsSliceTo o program gp fp vp program.BF_names.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre :=
  dropSliceNop o program gp fp vp program.DropSliceNop_names _ 8 8 program.DropSliceNop_body (DropSliceNop.ptrs_of_fns program.DropSliceNop_body hfn)
    rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) pre p cap n d hB h0 h1

theorem outside_zero {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
    (hg : ∃ (a : Int) (k : Nat), List.lookup program.IsZeroInt_names.g0 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616) :
    RefCallTo o program gp fp vp program.BF_names.FromElem.usize_is_zero 8 8 .Bool 1 1 (i64Bytes 0) [.Init 1 none] := by
  have h := isZeroInt_refCall o program gp fp vp program.IsZeroInt_names .Signed 8 program.IsZeroInt_body (IsZeroInt.ptrs_of_fns program.IsZeroInt_body hfn) hg
    (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl 0 (i64Bytes 0) (by simp [i64Bytes, i64LE]) (by minirust_typed_bytes [])
  exact h

theorem outside_global {gp : Map GlobalName (ThinPointer BasicProvenance)} {pre : List Allocation} (hgl : GlobalsAt program gp pre) :
    ∃ (a : Int) (k : Nat), List.lookup program.IsZeroInt_names.g0 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616 := by
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ program.globals, x.1 = program.IsZeroInt_names.g0 := by
    have h : program.globals.any (fun x => x.1 == program.IsZeroInt_names.g0) = true := by decide +kernel
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    exact ⟨x, hx, by simpa using e⟩
  obtain ⟨a, k, hl, -, hf⟩ := hgl x hx
  obtain ⟨-, h1, h2⟩ := AddrFit.bounds hf
  exact ⟨a, k, hn ▸ hl, h1, by omega⟩

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

theorem encode_u64 {n : Nat} (h : n < 18446744073709551616) : u64T.encode (P := BasicProvenance) (.Int n) = .ok (u64Bytes n).toList := by
  simpa only [Ty.encode] using encodeInt_u64 (x := n) (by omega) (by omega)

/-- The bytes of `None` and of `Some` of the result. -/
theorem encode_noneVec : optVecTy.encode (P := BasicProvenance) (.Variant 0 (.Tuple [])) =
    .ok noneBytes := by
  have hv : findVariant [(0, Variant.mk (.Tuple [] (headL 24 8) none) [(0, ((⟨.Unsigned, 8⟩ : IntType), (18446744073709551615 : Int)))]),
      (1, .mk (.Tuple [(0, vecTy)] (headL 24 8) none) [])] 0 =
      some ⟨.mk (.Tuple [] (headL 24 8) none) [(0, ((⟨.Unsigned, 8⟩ : IntType), (18446744073709551615 : Int)))], by simp⟩ := rfl
  have h1 : (Ty.Tuple [] (headL 24 8) none).encode (P := BasicProvenance) (.Tuple []) = .ok (List.replicate 24 .Uninit) := by
    simp [Ty.encode, headL, TupleHeadLayout.head_size_and_align, Size.alignTo]; try rfl
  have h2 := encodeInt_u64 (x := 18446744073709551615) (by decide) (by decide)
  rw [optVecTy, noneBytes]
  simp only [Ty.encode]
  split
  · next heq => rw [hv] at heq; cases heq; simp only [h1]; simp [encode_discriminant, h2, liftResult, writeSubsliceAtIndex]; first | rfl | trace_state
  · next heq => rw [hv] at heq; cases heq

theorem encode_someTuple {v : Val BasicMemory} {bs : Bytes} (h : vecTy.encode (P := BasicProvenance) v = .ok bs) (hl' : bs.length = 24) :
    (Ty.Tuple [(0, vecTy)] (headL 24 8) none).encode (P := BasicProvenance) (.Tuple [v]) = .ok bs := by
  obtain ⟨b, e, l, H⟩ := encode_tuple_ok [(0, vecTy)] (headL 24 8) [v] rfl (by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Nat.le_refl 24, _, h, hl'⟩) (List.pairwise_singleton _ _)
  obtain ⟨b', e1, e2⟩ := H ((0, vecTy), v) (List.mem_singleton_self _)
  have e3 : b' = bs := Except.ok.inj (e1.symm.trans h)
  rw [show (headL 24 8).head_size_and_align.1 = 24 from rfl] at l
  rw [e, ← e3, ← e2, subsliceWithLength, List.drop_zero, show vecTy.sizeN = 24 from rfl, List.take_of_length_le (Nat.le_of_eq l)]

theorem encode_someVec {n kv : Nat} {av : Int} (h0 : 0 ≤ av) (h1 : av < 18446744073709551616) (hn : n < 9223372036854775808) :
    optVecTy.encode (P := BasicProvenance) (.Variant 1 (.Tuple [vecVal ⟨av, some (⟨kv⟩, ())⟩ n n])) = .ok (vecHdr n (vecPtr 8 (some (kv, av))) n) := by
  have h : vecTy.encode (P := BasicProvenance) (vecVal ⟨av, some (⟨kv⟩, ())⟩ n n) = .ok (vecHdr n (vecPtr 8 (some (kv, av))) n) :=
    encode_vecVal (p := ⟨av, some (⟨kv⟩, ())⟩) (cap := n) (n := n) (encode_ptr_bytes (k := kv) h0 h1) rfl (by omega) (by omega) (by omega) (by omega)
  have hv : findVariant [(0, Variant.mk (.Tuple [] (headL 24 8) none) [(0, ((⟨.Unsigned, 8⟩ : IntType), (18446744073709551615 : Int)))]),
      (1, .mk (.Tuple [(0, vecTy)] (headL 24 8) none) [])] 1 = some ⟨.mk (.Tuple [(0, vecTy)] (headL 24 8) none) [], by simp⟩ := rfl
  rw [optVecTy]
  simp only [Ty.encode]
  split
  · next heq => rw [hv] at heq; cases heq; simp only [encode_someTuple h rfl]; simp [encode_discriminant]
  · next heq => rw [hv] at heq; cases heq

/-- The bytes of a `None` of `Option<i64>`, of a `Some`. -/
theorem optB_rep (A : List Allocation) {x : Option Int} (hx : ∀ i, x = some i → MiniRust.I64 i) : optR A x [] (optB x) := by
  cases x with
  | none =>
    refine ⟨by simp [optB, u64Bytes], ?_, rfl⟩
    simp only [List.drop_zero, optB]
    exact List.take_left' rfl
  | some i =>
    refine ⟨by simp [optB, u64Bytes, i64Bytes, i64LE], ?_, [], [], rfl, ⟨rfl, ?_⟩, rfl⟩
    · simp only [List.drop_zero, optB]
      exact List.take_left' rfl
    · have e : ((optB (some i)).drop 8).take (Ty.sizeN (.Int i64w)) = i64Bytes i := by
        simp only [optB]
        rw [List.drop_left' (by simp [u64Bytes])]
        exact List.take_of_length_le (by simp [i64Bytes, i64LE, Ty.sizeN, Ty.layout, LayoutStrategy.size?])
      rw [e]
      exact encodeInt_i64 (hx i rfl)

/-- The buffer of the result. -/
theorem out_rep (A : List Allocation) : ∀ {xs : List Int}, (∀ x ∈ xs, MiniRust.I64 x) → Rep.seq 16 optR A (xs.map obs) [] (outB xs)
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    have h1 : outB (x :: xs) = optB (obs x) ++ outB xs := by simp only [outB, List.flatMap_cons]
    refine ⟨by rw [h1, List.length_append, optB_length]; omega, [], [], rfl, ?_, ?_⟩
    · rw [h1, List.take_left' (optB_length _)]
      refine optB_rep A fun i hi => ?_
      unfold obs at hi
      split at hi
      · cases hi
      · cases hi; exact h _ (List.mem_cons_self ..)
    · rw [h1, List.drop_left' (optB_length _)]
      exact out_rep A fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem outB_length (xs : List Int) : (outB xs).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [show outB (x :: xs) = optB (obs x) ++ outB xs by simp only [outB, List.flatMap_cons], List.length_append, optB_length, ih, List.length_cons]; omega

/-- A row buffer's allocation is one of the machine's. -/
theorem buf_lt {A : List Allocation} {r : Row} (h : VecBuf 16 8 A r.cap r.q (rowData r.es ++ r.sp)) {i : Nat} {a : Int} (e : r.q = some (i, a)) : i < A.length := by
  rw [e] at h
  exact (List.getElem?_eq_some_iff.mp h.2.2.1).1

/-- What the callees outside the bundle do: the drop of the distances' elements, `is_zero`, `map`, `collect`. -/
structure Outside (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) : Prop where
  hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o program gp fp vp program.BF_names.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre
  hz : RefCallTo o program gp fp vp program.BF_names.FromElem.usize_is_zero 8 8 .Bool 1 1 (i64Bytes 0) [.Init 1 none]
  hmap : MapTo o program gp fp vp program.BF_names.Iter_map
  hcol : CollectTo o program gp fp vp program.BF_names.Map_collect

/-- **The entry function on the arguments' image.** -/
theorem entry {g : WeightedGraph} {s : Nat} (h : ∀ es ∈ rowsG g, RowFits es) (hs : 24 * (rowsG g).length ≤ 9223372036854775807) (hi : s < (rowsG g).length)
    (hout : ∀ o gp fp vp (pre : List Allocation), (∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt program gp pre → Outside o gp fp vp)
    (hn2 : (16 : Int) * (rowsG g).length < 4611686018427387904) (r : Option (List (Option Int)))
    (hrun : ∀ rows : List Row, rows.map Row.es = rowsG g → RowsOk rows ∧ (∀ t, t + 1 < (rowsG g).length → PassFits rows (roundsOf rows (start0 (rowsG g).length s) t)) ∧
      (∀ t, t < (rowsG g).length → ∀ x ∈ roundsOf rows (start0 (rowsG g).length s) t, MiniRust.I64 x) ∧
      (∀ u, u < (rowsG g).length → ∀ e ∈ rowE rows u, (roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1))[u]! ≠ INF →
        -9223372036854775808 ≤ (roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1))[u]! + e.2 ∧
        (roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1))[u]! + e.2 < 9223372036854775808) ∧
      ((∀ v, v < (rowsG g).length → ∀ e ∈ rowE rows v, ¬ BadE v (roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1)) e) →
        r = some ((roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1)).map obs)) ∧
      ((∃ v, v < (rowsG g).length ∧ ∃ e ∈ rowE rows v, BadE v (roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1)) e) → r = none)) :
    EntrySummaryH program fe optVecTy lts (sliceImage (es (rowsG g) s h hs)) (Post r) := by
  obtain ⟨_, hS⟩ := setup h hs hi
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn hgl hcells hA hAl hret h0 hxl
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xl = [x1, x2] ∧ Init.AddrFit 16 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxl with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hsb : specBytes (es (rowsG g) s h hs) ≤ 2 ^ 63 - 1 := by
    first
      | (show 24 * ((rowsG g).map rowV).length + 0 ≤ 2 ^ 63 - 1; rw [List.length_map]; omega)
      | (show 24 * (rowsG g).length + 0 ≤ 2 ^ 63 - 1; omega)
      | (show 0 * ((rowsG g).map rowV).length + 0 ≤ 2 ^ 63 - 1; omega)
      | (show 0 * (rowsG g).length + 0 ≤ 2 ^ 63 - 1; omega)
  have hP := cells_placed hS.shares hS.fits hsb program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es (rowsG g) s h hs)).cells.length := hcells.length_eq.symm
  -- the slice's cell: the row headers
  have hgood := good_array (τ := vecTy) (js := (EE.of rowV rowR rowPl (rowsG g)).map (EE.it vecTy)) (szd_of (al := 8) rfl) (by simp [EE.it]) (by
    simpa [It.Good, EE.it] using fun x hx => (encs_row (h x hx)).good)
  have hszA := (sizeN_array vecTy ((EE.of rowV rowR rowPl (rowsG g)).map (EE.it vecTy)).length).2
  obtain ⟨N, aa, bs, ids, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := celled_placed (j := 0) hgood (sizeAlign_array (al := 8) rfl _) hP rfl
  have hlen : ((EE.of rowV rowR rowPl (rowsG g)).map (EE.it vecTy)).length = (rowsG g).length := by simp
  rw [hszA, hlen] at k5 k6
  have h24 : vecTy.sizeN = 24 := rfl
  rw [h24] at k5 k6 k8
  have k8' : Rep.seq 24 rowR A (rowsG g) ids bs := by
    refine seq_evalR.mp ?_
    have e : ((EE.of rowV rowR rowPl (rowsG g)).map (EE.it vecTy)).map (·.r) = (rowsG g).map fun x A => rowR A x := by rw [List.map_map, List.map_map]; rfl
    rw [e] at k8; exact k8
  obtain ⟨rows, hR, rfl, hrows⟩ := rows_inv k8'
  have hrl : rows.length = (rowsG g).length := by rw [← hR, List.length_map]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrun rows hR
  clear hrun
  obtain ⟨n, hn⟩ : ∃ n, (rowsG g).length = n := ⟨_, rfl⟩
  have hs' : 24 * n ≤ 9223372036854775807 := hn ▸ hs
  rw [hn] at hi hn2 hrl hlen k5 k6
  simp only [hn] at r2 r3 r4 r5 r6
  have lk := (List.getElem?_eq_some_iff.mp k7).1
  have hargs : (sliceImage (es (rowsG g) s h hs)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨aa, some (⟨pre.length + N⟩, ())⟩, some (.ElementCount n)⟩, .Int s] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es (rowsG g) s h hs)).args (cellPtrs pre.length addrs) = [v0, .Int s] := ⟨_, rfl⟩
    rw [hv] at k1 ⊢
    have e0 : v0 = _ := Option.some.inj k1
    rw [e0]
    show [MiniRust.Value.Ptr ⟨(cellPtrs pre.length addrs).getD N default, some (.ElementCount _)⟩, _] = _
    rw [k2, hlen]
  rw [hargs]
  have hm : argLocals lts [x1, x2] [.Ptr ⟨⟨aa, some (⟨pre.length + N⟩, ())⟩, some (.ElementCount n)⟩, .Int s] =
      [⟨(ptrBytes (pre.length + N) aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, encode_slicePtr (mu := .Immutable) (pt := ⟨.Slice 24 8, true, .Slice [], true, true⟩) rfl (k := pre.length + N) (a := aa) (m := n) (by omega) (by omega) (by omega), encode_u64 (show s < 18446744073709551616 by omega)]; rfl
  rw [hm]
  have hbody := program.BF_body
  obtain ⟨hd, hz, hmap, hcol⟩ := hout o gp fp vp pre hfn hgl
  have hk0 : (A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).length = A.length + 1 := by simp
  obtain ⟨P, hPd⟩ : ∃ P : List Allocation, P = A ++ [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩] ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
      ⟨(ptrBytes (pre.length + N) aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩] := ⟨_, rfl⟩
  have hPl : P.length = A.length + 1 + 3 := by rw [hPd]; simp
  have hPA : ∀ i, i < A.length → P[i]? = A[i]? := fun i hi => by rw [hPd, List.append_assoc, List.getElem?_append_left hi]
  have hP0 : P[A.length]? = some ⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ := by
    rw [hPd, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hP1 : ∀ j, P[A.length + 1 + j]? = ([⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
      ⟨(ptrBytes (pre.length + N) aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩] : List Allocation)[j]? := fun j => by
    rw [hPd, List.getElem?_append_right (by rw [hk0]; omega), hk0, Nat.add_sub_cancel_left]
  have hAdj : Adj (A.length + 1) P (pre.length + N) aa .Heap rows := by
    refine ⟨by omega, by rw [hPA _ lk]; exact k7, ⟨k4, k3, by rw [hrl]; push_cast; omega⟩, fun r hr => (hrows r hr).1.frame fun i a e => hPA _ (buf_lt (hrows r hr).1 e),
      fun r hr => (hrows r hr).2, fun r hr i a e => by have := buf_lt (hrows r hr).1 e; omega⟩
  have hsum := bf_run o program gp fp vp program.BF_names hbody (BF.ptrs_of_fns hbody hfn) cf callers nb ub A.length raddr out hd hz hmap hcol
    P acc ch (A.length + 1) x0 x1 x2 n s (pre.length + N) aa .Heap rows hPl (by omega) hs' (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2)
    (by unfold RetSlot; have := hP1 0; simp only [Nat.add_zero] at this; rw [this]; rfl) (hP1 1) (hP1 2) hAdj hrl r1 r2 r3 r4 hn2 (by omega)
    (by unfold RetSlot; rw [hP0]; rfl) (AddrFit.bounds hret)
  rw [hPd] at hsum
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rw [← hPd]
  clear hsum hm hargs k1 hgood
  rintro m ⟨P', acc', c', rfl, hcase⟩
  -- what both exits share: the machine's memory is the arguments' cells, the return place, dead or returned allocations
  have key : ∀ (bs : Bytes) (N' : Nat → Prop), P'[A.length]? = some ⟨bs.toArray, raddr, 8, .Stack, true, ()⟩ →
      Ext (fun i => i = A.length) N' (fun i => A.length + 1 ≤ i ∧ i < A.length + 1 + 3) P P' →
      P' = A ++ ⟨bs.toArray, raddr, 8, .Stack, true, ()⟩ :: P'.drop (A.length + 1) ∧
      (∀ j a, (P'.drop (A.length + 1))[j]? = some a → a.live = false ∨ N' (A.length + 1 + j)) := by
    intro bs N' hr hE
    have hl := hE.len
    refine ⟨?_, fun j a ha => ?_⟩
    · refine List.ext_getElem? fun i => ?_
      rcases Nat.lt_trichotomy i A.length with hi | rfl | hi
      · rw [List.getElem?_append_left hi, ← hPA i hi]
        exact hE.keep i (by omega) (by omega) (by omega)
      · rw [hr, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · rw [List.getElem?_append_right (by omega), show i - A.length = (i - A.length - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
    · rw [List.getElem?_drop] at ha
      by_cases h1 : A.length + 1 + j < P.length
      · exact .inl (hE.dead _ h1 ⟨by omega, by omega⟩ a ha)
      · by_cases h2 : N' (A.length + 1 + j)
        · exact .inr h2
        · exact .inl (hE.new _ (by omega) h2 a ha)
  have hIn : ∀ (X : Allocation) (junk : List Allocation), (After.mk (cellPtrs pre.length addrs) (A.drop pre.length) (A.length + 1) junk).In (A ++ X :: junk) := by
    intro X junk
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by omega), show A.length + 1 + j - A.length = j + 1 by omega, List.getElem?_cons_succ]
  rcases hcase with ⟨hno, kv, av, v0, ⟨v1, v2, v3⟩, gr, gv, hE⟩ | ⟨hbad, gr, hE⟩
  · obtain ⟨e1, e2⟩ := key _ _ gr hE
    have hr' := r5 hno
    generalize hDs : roundsOf rows (start0 n s) (n - 1) = Ds at *
    have hDl : Ds.length = n := by rw [← hDs, roundsOf_length]; simp [start0]
    have hDI : ∀ x ∈ Ds, MiniRust.I64 x := by rw [← hDs]; exact r3 _ (by omega)
    generalize P'.drop (A.length + 1) = junk at *
    have hB : VecBuf 16 8 P' n (some (kv, av)) (outB Ds) :=
      ⟨by omega, by omega, gv, ⟨v1, v2, by rw [outB_length, hDl]; push_cast; omega⟩, by rw [outB_length, hDl]⟩
    have hw := encode_someVec (n := n) (kv := kv) (av := av) (by omega) (by omega) (by omega)
    refine ⟨_, _, A, junk, acc', out, c', rfl, fun _ _ => rfl, ⟨P', [kv], _, by rw [e1]; exact hIn _ _, hw, List.nodup_singleton _, ?_, ?_, fun j a ha => ?_⟩, hw, by first | (rw [e1]; done) | (rw [e1]; rfl)⟩
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact .inr ⟨i - (A.length + 1), by simp only; omega⟩
    · rw [hr']
      refine Rep.vec_iff.mpr ⟨n, some (kv, av), outB Ds, [], by simp [hDl], hB, by simp [hDl], rfl, ?_⟩
      rw [List.take_of_length_le (by rw [outB_length]; simp)]
      exact out_rep _ hDI
    · rcases e2 j a ha with h | h
      · exact .inl h
      · exact .inr (by simpa using h)
  · obtain ⟨e1, e2⟩ := key _ _ gr hE
    generalize P'.drop (A.length + 1) = junk at *
    have hw := encode_noneVec
    refine ⟨_, _, A, junk, acc', out, c', rfl, fun _ _ => rfl, ⟨P', [], _, by rw [e1]; exact hIn _ _, hw, List.nodup_nil, by simp, ?_, fun j a ha => ?_⟩, hw, by first | (rw [e1]; done) | (rw [e1]; rfl)⟩
    · rw [r6 hbad]
      exact ⟨by simp [noneBytes], by decide, rfl⟩
    · rcases e2 j a ha with h | h
      · exact .inl h
      · exact h.elim

/-- The buffer of `collect`, element by element. -/
theorem flatMap_range {α β : Type} [Inhabited α] (f : α → List β) (xs : List α) :
    (List.range xs.length).flatMap (fun i => f xs[i]!) = xs.flatMap f := by
  have e : (List.range xs.length).map (fun i => xs[i]!) = xs := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [getElem!_pos, h2]
  conv => rhs; rw [← e, List.flatMap_map]

/-! ## `map`, from the library -/

abbrev iterF : List (Nat × Ty) := [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, .Ptr (.Raw .None)), (16, .Tuple [] ⟨0, 1, none⟩ none)]

/-- The bytes of a `slice::Iter<i64>`: two pointers. -/
theorem iter_typed (pre : List Allocation) (kd : Nat) (a b : Int) (ha : 0 < a) (ha' : a < 18446744073709551616) (hb : 0 < b) (hb' : b < 18446744073709551616) :
    ∃ v, TypedAt pre (iterV iterF).ty v (ptrBytes kd a ++ ptrBytes kd b) := by
  have l1 : (ptrBytes kd a).length = 8 := by simp [ptrBytes]
  have l2 : (ptrBytes kd b).length = 8 := by simp [ptrBytes]
  have e1 := Entry.encode_ptr_bytes (k := kd) (a := a) (by omega) ha'
  have e2 := Entry.encode_ptr_bytes (k := kd) (a := b) (by omega) hb'
  have t1 := TypedAt.tuple1 (sz := 8) (al := 8) (TypedAt.raw (pre := pre) e1) rfl (by omega) rfl l1
  refine ⟨_, TypedAt.tuple (hl := by rw [List.length_append, l1, l2]; rfl) (hf := FieldsAt.cons t1 (n := 8) rfl (by simp [l1, l2]) (by
      rw [List.drop_zero, ← l1, List.take_left])
    (FieldsAt.cons (TypedAt.raw e2) (n := 8) rfl (by simp [l1, l2]) (by rw [← l1, List.drop_left, l1, ← l2, List.take_length])
      (FieldsAt.cons (TypedAt.unit pre) (n := 0) rfl (by simp [l1, l2]) (by simp) (show FieldsAt pre _ [] [] from trivial)))) (hpad := ?_)⟩
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have s1 : (Ty.Tuple [(0, Ty.Ptr (.Raw .None))] ⟨8, 8, none⟩ none).sizeN = 8 := rfl
  have s2 : (Ty.Ptr (.Raw .None)).sizeN = 8 := rfl
  rw [s1, s2] at hf
  simp [l1, l2] at hi; omega

theorem map_to (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : IterMap.Names) (hb : IterMap.Body prog ns [(0, iterT), (16, unitT)] 16 iterF [] 0 1)
    (hp : IterMap.Ptrs fp ns) : MapTo o prog gp fp vp ns.Range_map := by
  intro kd a b ha ha' hb1 hb2
  obtain ⟨vi, hI⟩ := iter_typed [] kd a b ha ha' hb1 hb2
  exact iterMap o prog gp fp vp ns _ 16 iterF [] 0 1 hb hp (.inl rfl) rfl (ptrBytes kd a ++ ptrBytes kd b) [] _
    ⟨rfl, by decide, .inr ⟨0, rfl, rfl, by simp⟩⟩ (by simp [ptrBytes]) rfl [] vi _ hI (TypedAt.unit [])

/-! ## `collect`, from the library -/

/-- An `Option<i64>` and its bytes. -/
theorem optB_typed (pre : List Allocation) {x : Int} (hx : I64 x) : ∃ v, TypedAt pre (optIntTy .Signed) v (optB (obs x)) := by
  obtain ⟨h0, h1⟩ := hx.bounds
  unfold obs
  split
  · exact ⟨.Variant 0 (.Tuple []), TypedBytes.at (by simp only [optB]; minirust_typed_bytes [optIntTy]) pre⟩
  · exact ⟨.Variant 1 (.Tuple [.Int x]), TypedBytes.at (by simp only [optB]; minirust_typed_bytes [optIntTy]) pre⟩

/-- The data around the number `i`. -/
theorem i64Data_at {xs : List Int} {i : Nat} (hi : i < xs.length) (sp : Bytes) :
    i64Data xs ++ sp = i64Data (xs.take i) ++ i64Bytes xs[i]! ++ (i64Data (xs.drop (i + 1)) ++ sp) := by
  have e : xs = xs.take i ++ (xs[i]! :: xs.drop (i + 1)) := by
    rw [getElem!_pos xs i hi, List.getElem_cons_drop, List.take_append_drop]
  conv => lhs; rw [e]
  simp [i64Data, i64Bytes, List.append_assoc]

theorem collect_to (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : ForEach.Names) (nsR : SliceFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : SliceSizeHint.Names)
    (hbC : Collect.Body prog nsC 16 [(0, iterT), (16, unitT)] 16 8) (hpC : Collect.Ptrs fp nsC)
    (hbF : ForEach.Body prog nsF [(0, iterT), (16, unitT)] 16 iterF [] 0 1 24) (hpF : ForEach.Ptrs fp nsF)
    (hbR : SliceFoldUnit.Body prog nsR 24 (.Int ⟨.Signed, 8⟩) 8 8 [] 0 1 8 (sharedRefTy 8 8) (optIntTy .Signed) 16 8 16) (hpR : SliceFoldUnit.Ptrs fp nsR)
    (hbH : MapSizeHint.Body prog nsH [(0, iterT), (16, unitT)] 16) (hpH : MapSizeHint.Ptrs fp nsH) (hbS : SliceSizeHint.Body prog nsS 8) (hpS : SliceSizeHint.Ptrs fp nsS)
    (hn1 : nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint) (hn2 : nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint)
    (hn3 : nsH.range_size_hint = nsS.Iter_size_hint) (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Iter_fold)
    (hn5 : nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each)
    (hcl : ∀ (pre : List Allocation) (kd : Nat) (ad : Int) (dl dr : Bytes) (x : Int), I64 x →
      pre[kd]? = some ⟨(dl ++ i64Bytes x ++ dr).toArray, ad, 8, .Heap, true, ()⟩ → dl.length % 8 = 0 → LocalAddr ad 8 (dl.length + 8 + dr.length) →
      ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨optIntTy .Signed, 16, 8⟩ [] (ptrBytes kd (ad + dl.length)) pre
        (optB (obs x)) [] pre) :
    CollectTo o prog gp fp vp nsC.Map_collect := by
  refine ⟨hpC.Map_collect, Collect.Map_collect nsC 16 [(0, iterT), (16, unitT)] 16 8, _, _, _, rfl, hbC.Map_collect, ?_⟩
  intro xs sp kd ad pre k r raddr x0 x1 acc cf callers nb ub c out hK had hI hn hcs hk hr ha h0 h1
  have hl8 := i64Data_length xs
  obtain ⟨a0, a1, a2⟩ := id had
  have hq : SliceRef 8 8 pre xs.length (some (kd, ad)) :=
    ⟨ad, 8, .Heap, [], i64Data xs, sp, by simpa using hK, hl8, by simp, a0, ⟨by omega, a1, by simpa using a2⟩, by omega⟩
  have hin : ∀ i, i < xs.length → I64 xs[i]! := fun i hi => hI _ (by rw [getElem!_pos xs i hi]; exact List.getElem_mem hi)
  have h := collectSlice_summary o prog gp fp vp nsC nsF nsR nsH nsS [(0, iterT), (16, unitT)] [] 16 0 1 24 (.Int ⟨.Signed, 8⟩) 8 8 (optIntTy .Signed) 16 8
    hbC hpC hbF hpF hbR hpR hbH hpH hbS hpS hn1 hn2 hn3 hn4 hn5 rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (.inl rfl) rfl (by decide)
    0 rfl rfl (by decide) rfl (by decide) (by decide) rfl (.inr (.inr (.inr rfl))) pre xs.length (some (kd, ad)) hq
    (fun i => optB (obs xs[i]!)) (fun _ => []) (fun _ _ => rfl) (fun i _ => optB_length _) (fun i hi => optB_typed pre (hin i hi))
    (fun i hi => by
      have e := i64Data_at hi sp
      have l1 : (i64Data (xs.take i)).length = 8 * i := by rw [i64Data_length, List.length_take]; omega
      have l2 := congrArg List.length e
      simp only [List.length_append, l1, show (i64Bytes xs[i]!).length = 8 by simp [i64Bytes, i64LE]] at l2
      have := hcl pre kd ad (i64Data (xs.take i)) (i64Data (xs.drop (i + 1)) ++ sp) xs[i]! (hin i hi) (by rw [← e]; exact hK) (by omega)
        ⟨a0, a1, by simp only [l1, List.length_append] at a2 ⊢; omega⟩
      rw [l1] at this
      simpa only [vecPtrAt, Int.natCast_mul, Nat.cast_ofNat] using this)
    (ptrBytes kd ad ++ ptrBytes kd (ad + 8 * xs.length)) ⟨rfl, by decide, .inr ⟨0, rfl, rfl, by simp [vecPtr, vecPtrAt]⟩⟩ (.Tuple []) (TypedAt.unit pre) hn (by omega)
    k r raddr x0 x1 acc cf callers nb ub c out hk hr ha h0 h1
  rw [flatMap_range (fun x => optB (obs x)) xs] at h
  exact h

/-- What the callees outside the bundle do. -/
theorem outside_all {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
    (hgl : GlobalsAt program gp pre) : Outside o gp fp vp where
  hd := outside_drop hfn
  hz := outside_zero hfn (outside_global hgl)
  hmap := map_to o program gp fp vp program.IterMap_names program.IterMap_body (IterMap.ptrs_of_fns program.IterMap_body hfn)
  hcol := collect_to o program gp fp vp program.Collect_names program.ForEach_names program.SliceFoldUnit_names program.MapSizeHint_names program.SliceSizeHint_names
    program.Collect_body (Collect.ptrs_of_fns program.Collect_body hfn) program.ForEach_body (ForEach.ptrs_of_fns program.ForEach_body hfn)
    program.SliceFoldUnit_body (SliceFoldUnit.ptrs_of_fns program.SliceFoldUnit_body hfn) program.MapSizeHint_body (MapSizeHint.ptrs_of_fns program.MapSizeHint_body hfn)
    program.SliceSizeHint_body (SliceSizeHint.ptrs_of_fns program.SliceSizeHint_body hfn) rfl rfl rfl rfl rfl
    fun pre kd ad dl dr x hx hK hdl had =>
      clos o program gp fp vp program.CL_names program.CL_body (CL.ptrs_of_fns program.CL_body hfn) pre kd ad dl dr x hx hK hdl had

/-! ## The theorem -/

theorem rowsOf {rows : List Row} {g : WeightedGraph} (h : rows.map Row.es = rowsG g) : RowsOf rows g := by
  have hl : rows.length = g.size := by
    have := congrArg List.length h
    simpa [rowsG, WeightedGraph.size] using this
  refine ⟨hl, fun u hu => ?_⟩
  have e : rowE rows u = ((rows.map Row.es)[u]?).getD [] := by rw [rowE, List.getElem?_map]
  have hu' : u < g.adj.size := hu
  rw [e, h]
  simp [rowsG, row, hu']

theorem rowsG_length (g : WeightedGraph) : (rowsG g).length = g.size := by simp [rowsG, WeightedGraph.size]

theorem mem_rowsG {g : WeightedGraph} {es : List (Nat × Int)} (h : es ∈ rowsG g) : ∃ u, u < g.size ∧ row g u = es := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨u, hu, e⟩ := List.mem_iff_getElem.mp hr
  have hu' : u < g.adj.size := by simpa using hu
  refine ⟨u, hu', ?_⟩
  simp only [Array.getElem_toList] at e
  simp [row, hu', e]

/-- **AV-0002's `Impl.Correct`.** -/
theorem correct : impl.Correct := by
  rintro ⟨g, s⟩ hpre hadm
  have hpre' : bellman_ford_precond g s := hpre
  have hs : s < g.size := hpre'.2.1
  have hn : g.size ≤ 100000 := hpre'.2.2.1
  have hg := ok_of_pre hpre'
  have hf : Fit g := fit_of_bound (hadm.2 _ (List.mem_singleton_self _))
  have hw : Val.weightL (problem.args.toVals (g, s)) ≤ 2 ^ 47 := hadm.1 _ (List.mem_append_left _ (List.mem_append_right _ (by
    have : (impl.binding.binding.params.any fun p => !p.isScalarSlice && p.layout.holdsVec) = true := by decide
    simp only [this, ite_true]; exact List.mem_singleton_self _)))
  have hw' : Val.weightL [VG.Abstract.toVal g, .int s] ≤ 2 ^ 47 := hw
  rw [toVal_g] at hw'
  simp only [Val.weightL, Val.weight] at hw'
  have hrows : ∀ es ∈ rowsG g, RowFits es := by
    intro es hes
    obtain ⟨u, hu, rfl⟩ := mem_rowsG hes
    have h1 := Val.weight_le_weightL (List.mem_map_of_mem (f := rowV) hes)
    have h2 := Val.length_lt_weight ((row g u).map edgeV)
    simp only [List.length_map] at h2
    refine ⟨fun e he => ?_, by simp only [rowV] at h1; omega⟩
    have h3 := hg.tgt u hu e he
    have h4 := hg.wt u hu e he
    constructor <;> simp only [IntTy.Fits, IntTy.range] <;> omega
  have hl := rowsG_length g
  have h24 : 24 * (rowsG g).length ≤ 9223372036854775807 := by omega
  have hi : s < (rowsG g).length := by omega
  obtain ⟨hbad, hgood⟩ := spec_ok hpre' hf
  have hok : ∀ r : Option (List (Option Int)), bellman_ford_postcond g s r hpre' →
      impl.Ok (g, s) (fun r _ => bellman_ford_postcond g s r hpre') (resV r) [.seq ((rowsG g).map rowV), .int s] := by
    intro r hr
    rw [resV_eq, ← toVal_g]
    refine ⟨r, (g, s), VG.Abstract.ofVal_toVal _, problem.args.ofVals_toVals (g, s), ?_, hr⟩
    intro n p hn _ hobs hdel
    match n with
    | 0 => exact absurd hobs (by decide)
    | 1 => exact absurd hobs (by decide)
    | n + 2 => simp [problem] at hn
  have run : ∀ r, ((¬ Bad g (dists g s) → r = some (result (dists g s))) ∧ (Bad g (dists g s) → r = none)) →
      EntrySummaryH program fe optVecTy lts (sliceImage (es (rowsG g) s hrows h24)) (Post r) := by
    rintro r ⟨r1, r2⟩
    refine entry hrows h24 hi (fun _ _ _ _ _ hfn hgl => outside_all hfn hgl) (by omega) r fun rows hR => ?_
    have H := rowsOf hR
    have hD : roundsOf rows (start0 (rowsG g).length s) ((rowsG g).length - 1) = dists g s := by rw [H.rounds, hl]; rfl
    rw [hD]
    simp only [hl]
    exact ⟨H.ok hg, fun t ht => H.fits hg hf s (by omega), fun t ht => H.i64 hg hf s t ht, H.last hg hf s,
      fun h => r1 (H.good fun v _ hv e he => h v hv e he), fun h => r2 (H.bad h)⟩
  rcases Classical.em (Bad g (dists g s)) with hb | hb
  · exact total none hrows h24 hi _ (run none ⟨fun h => absurd hb h, fun _ => rfl⟩) (hok _ (hbad hb))
  · exact total (some (result (dists g s))) hrows h24 hi _ (run _ ⟨fun _ => rfl, fun h => absurd h hb⟩) (hok _ (hgood hb))

end MiniRust.VGTest.AV0002
#print axioms MiniRust.VGTest.AV0002.correct
