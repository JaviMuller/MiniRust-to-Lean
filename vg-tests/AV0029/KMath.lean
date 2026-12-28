import Problems.AV0029.Problem

/-! The mathematics of the problem: the table after each item and each capacity holds the best value (no Rust here). -/
namespace AV0029
open Problems.AV0029

/-- The total of `counts` over `xs`, by recursion. -/
def tot : List Nat → List Nat → Nat
  | c :: cs, x :: xs => c * x + tot cs xs
  | _, _ => 0

theorem foldl_tot (cs xs : List Nat) (a : Int) :
    ((list_nat_to_int cs).zip (list_nat_to_int xs)).foldl (fun acc p => acc + p.1 * p.2) a = a + (tot cs xs : Int) := by
  unfold list_nat_to_int
  induction cs generalizing xs a with
  | nil => simp [tot]
  | cons c cs ih => cases xs with
    | nil => simp [tot]
    | cons x xs => 
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, ih, tot]; push_cast; simp only [Int.ofNat_eq_natCast]; ring

theorem tot_inc (cs xs : List Nat) (j : Nat) (hj : j < cs.length) (hj' : j < xs.length) :
    tot (cs.set j (cs[j] + 1)) xs = tot cs xs + xs[j] := by
  induction cs generalizing xs j with
  | nil => simp at hj
  | cons c cs ih => cases xs with
    | nil => simp at hj'
    | cons x xs => cases j with
      | zero => simp [tot, Nat.add_mul]; omega
      | succ j =>
        have := ih xs j (by simpa using hj) (by simpa using hj')
        simp only [List.set_cons_succ, List.getElem_cons_succ, tot, this]; omega

theorem tot_dec (cs xs : List Nat) (j : Nat) (hj : j < cs.length) (hj' : j < xs.length) (h : 0 < cs[j]) :
    tot (cs.set j (cs[j] - 1)) xs + xs[j] = tot cs xs := by
  have := tot_inc (cs.set j (cs[j] - 1)) xs j (by simpa using hj) hj'
  simp only [List.getElem_set_self, List.set_set] at this
  rw [← this, show cs[j] - 1 + 1 = cs[j] by omega, List.set_getElem_self]

theorem tot_zero (cs xs : List Nat) (h : ∀ j (hj : j < cs.length), cs[j] = 0) : tot cs xs = 0 := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih => cases xs with
    | nil => rfl
    | cons x xs =>
      have h0 := h 0 (by simp)
      have := ih xs fun j hj => h (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_zero] at h0
      simp [tot, this, h0]

theorem tot_le (cs ws vs : List Nat) (hl : ws.length = vs.length) (hw : ∀ i (h : i < ws.length), 0 < ws[i])
    (hv : ∀ i (h : i < vs.length), vs[i] ≤ 1000) : tot cs vs ≤ 1000 * tot cs ws := by
  induction cs generalizing ws vs with
  | nil => simp [tot]
  | cons c cs ih => cases vs with
    | nil => simp [tot]
    | cons v vs => cases ws with
      | nil => simp at hl
      | cons w ws =>
        have h1 := hw 0 (by simp)
        have h2 := hv 0 (by simp)
        have := ih ws vs (by simpa using hl) (fun i h => hw (i + 1) (by simpa using h)) (fun i h => hv (i + 1) (by simpa using h))
        simp only [List.getElem_cons_zero] at h1 h2
        have h3 : c * v ≤ c * (1000 * w) := Nat.mul_le_mul_left c (by omega)
        have h4 : c * (1000 * w) = 1000 * (c * w) := by ring
        simp only [tot]; omega

/-- `v` is reached at capacity `c`. -/
def Reach (ws vs : List Nat) (c v : Nat) : Prop := ∃ cs : List Nat, cs.length = ws.length ∧ tot cs ws ≤ c ∧ tot cs vs = v
/-- `v` is the best value at capacity `c`. -/
def Best (ws vs : List Nat) (c v : Nat) : Prop :=
  Reach ws vs c v ∧ ∀ cs : List Nat, cs.length = ws.length → tot cs ws ≤ c → tot cs vs ≤ v

/-- The table at the head of the inner loop: optimal before `c`, the best of the first `i` items at `c`, zero behind. -/
structure Table (ws vs : List Nat) (cap c i : Nat) (D : List Nat) : Prop where
  len : D.length = cap + 1
  done : ∀ c' (h : c' < D.length), c' < c → Best ws vs c' D[c']
  here : ∀ (h : c < D.length), Reach ws vs c D[c]
  items : ∀ (h : c < D.length) j (hj : j < ws.length) (hj' : j < vs.length), j < i → (hw : ws[j] ≤ c) → D[c - ws[j]] + vs[j] ≤ D[c]
  zero : ∀ c' (h : c' < D.length), c < c' → D[c'] = 0

structure Input (ws vs : List Nat) : Prop where
  len : ws.length = vs.length
  pos : ∀ i (h : i < ws.length), 0 < ws[i]
  val : ∀ i (h : i < vs.length), vs[i] ≤ 1000

variable {ws vs : List Nat} {cap c i : Nat} {D : List Nat}

theorem reach_zero (ws vs : List Nat) (c : Nat) : Reach ws vs c 0 :=
  ⟨List.replicate ws.length 0, by simp, by rw [tot_zero _ _ (by simp)]; omega, tot_zero _ _ (by simp)⟩

theorem Reach.le (hI : Input ws vs) {v : Nat} (h : Reach ws vs c v) : v ≤ 1000 * c := by
  obtain ⟨cs, _, h1, rfl⟩ := h
  have := tot_le cs ws vs hI.len hI.pos hI.val
  omega

theorem Table.le (hI : Input ws vs) (h : Table ws vs cap c i D) (hc : c ≤ cap) (c' : Nat) (h' : c' < D.length) : D[c'] ≤ 1000 * cap := by
  have hl := h.len
  rcases Nat.lt_trichotomy c' c with h1 | rfl | h1
  · have := (h.done c' h' h1).1.le hI; omega
  · have := (h.here h').le hI; omega
  · have := h.zero c' h' h1; omega

theorem best_zero (hI : Input ws vs) : Best ws vs 0 0 := by
  refine ⟨reach_zero ws vs 0, fun cs _ h => ?_⟩
  have := tot_le cs ws vs hI.len hI.pos hI.val
  omega

/-- The table before the loops. -/
theorem Table.start (hI : Input ws vs) : Table ws vs cap 1 0 (List.replicate (cap + 1) 0) where
  len := by simp
  done c' h hc := by obtain rfl : c' = 0 := by omega
                     simpa using best_zero hI
  here h := by simpa using reach_zero ws vs 1
  items := by intros; omega
  zero := by simp

/-- An item that does not fit. -/
theorem Table.skip (h : Table ws vs cap c i D) (hi : i < ws.length) (hw : c < ws[i]) : Table ws vs cap c (i + 1) D where
  len := h.len
  done := h.done
  here := h.here
  items hc j hj hj' hji hwj := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h1 | rfl
    · exact h.items hc j hj hj' h1 hwj
    · omega
  zero := h.zero

/-- An item that fits. -/
theorem Table.take (hI : Input ws vs) (h : Table ws vs cap c i D) (hc : c < D.length) (hi : i < ws.length) (hi' : i < vs.length) (hw : ws[i] ≤ c) :
    Table ws vs cap c (i + 1) (D.set c (max D[c] (D[c - ws[i]] + vs[i]))) where
  len := by simpa using h.len
  done c' h' hc' := by
    rw [List.getElem_set_ne (by omega)]
    exact h.done c' (by simpa using h') hc'
  here _ := by
    rw [List.getElem_set_self]
    rcases Nat.le_total (D[c - ws[i]] + vs[i]) D[c] with h1 | h1
    · rw [Nat.max_eq_left h1]; exact h.here hc
    · rw [Nat.max_eq_right h1]
      have h0 := hI.pos i hi
      obtain ⟨cs, hl, hW, hV⟩ := (h.done (c - ws[i]) (by omega) (by omega)).1
      refine ⟨cs.set i (cs[i] + 1), by simpa using hl, ?_, ?_⟩
      · rw [tot_inc cs ws i (by omega) hi]; omega
      · rw [tot_inc cs vs i (by omega) hi', hV]
  items _ j hj hj' hji hwj := by
    have h0 := hI.pos j hj
    rw [List.getElem_set_self, List.getElem_set_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h1 | rfl
    · exact Nat.le_trans (h.items hc j hj hj' h1 hwj) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
  zero c' h' hc' := by
    rw [List.getElem_set_ne (by omega)]
    exact h.zero c' (by simpa using h') hc'

/-- All items seen: the entry is optimal. -/
theorem Table.best (hI : Input ws vs) (h : Table ws vs cap c ws.length D) (hc : c < D.length) : Best ws vs c D[c] := by
  refine ⟨h.here hc, fun cs hl hW => ?_⟩
  by_cases hz : ∀ j (hj : j < cs.length), cs[j] = 0
  · rw [tot_zero cs vs hz]; omega
  · push Not at hz
    obtain ⟨j, hj, hne⟩ := hz
    have hj1 : j < ws.length := by omega
    have hj2 : j < vs.length := by have := hI.len; omega
    have h0 := hI.pos j hj1
    have e1 := tot_dec cs ws j hj hj1 (by omega)
    have e2 := tot_dec cs vs j hj hj2 (by omega)
    have := (h.done (c - ws[j]) (by omega) (by omega)).2 (cs.set j (cs[j] - 1)) (by simpa using hl) (by omega)
    have := h.items hc j hj1 hj2 hj1 (by omega)
    omega

/-- The next capacity. -/
theorem Table.next (hI : Input ws vs) (h : Table ws vs cap c ws.length D) : Table ws vs cap (c + 1) 0 D where
  len := h.len
  done c' h' hc' := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h1 | rfl
    · exact h.done c' h' h1
    · exact h.best hI h'
  here hc := by rw [h.zero (c + 1) hc (by omega)]; exact reach_zero ws vs _
  items := by intros; omega
  zero c' h' hc' := h.zero c' h' (by omega)

theorem Table.post (h : Table ws vs cap (cap + 1) 0 D) (hc : cap < D.length) (hp : solve_knapsack_unbounded_precond ws vs cap) :
    solve_knapsack_unbounded_postcond ws vs cap D[cap] hp := by
  obtain ⟨⟨cs, h1, h2, h3⟩, h4⟩ := h.done cap hc (by omega)
  have e : ∀ cs xs : List Nat, ((list_nat_to_int cs).zip (list_nat_to_int xs)).foldl (fun acc p => acc + p.1 * p.2) 0 = (tot cs xs : Int) :=
    fun cs xs => by rw [foldl_tot, Int.zero_add]
  constructor
  · intro cs hv
    obtain ⟨a, b, d⟩ := hv
    obtain ⟨cs, rfl⟩ : ∃ cs' : List Nat, cs = list_nat_to_int cs' := by
      refine ⟨cs.map Int.toNat, ?_⟩
      unfold list_nat_to_int
      apply List.ext_getElem (by simp)
      intro i hi _
      have := b i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      simp only [List.getElem_map, Int.ofNat_eq_natCast]
      omega
    have := h4 cs (by simpa [list_nat_to_int] using a) (by
      unfold total_weight at d; rw [e] at d; simpa using d)
    unfold total_value; rw [e]; simpa using this
  · refine ⟨list_nat_to_int cs, ⟨by simpa [list_nat_to_int] using h1, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simp [list_nat_to_int]
    · unfold total_weight; rw [e]; simpa using h2
    · unfold total_value; rw [e]; simpa using h3

theorem Input.of_pre (hp : solve_knapsack_unbounded_precond ws vs cap) : Input ws vs := by
  obtain ⟨h1, _, _, h2, _, h3⟩ := hp
  refine ⟨h1, fun i hi => ?_, fun i hi => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h2 i hi
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h3 i hi

end AV0029
