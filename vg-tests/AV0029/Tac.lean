import AV0029.State

/-! Re-establishing the invariants after an iteration. -/
namespace AV0029
open MiniRust MiniRust.Library

/-- Live allocations of `M` (from index `n` on) are at indices that satisfy `P`. -/
def LiveIn (P : Nat → Prop) (n : Nat) (M : List Allocation) : Prop :=
  ∀ (j : Nat) (x : Allocation), M[j]? = some x → x.live = true → P (n + j)

theorem Dead.iff {C : Ctx} {L : List Nat} {M : List Allocation} : Dead C L M ↔ LiveIn (fun j => j ≤ C.k + 18 ∨ j ∈ L) 0 M := by
  simp [Dead, LiveIn]

theorem LiveIn.nil {P : Nat → Prop} {n : Nat} : LiveIn P n [] := by intro j x h; simp at h

theorem LiveIn.cons {P : Nat → Prop} {n : Nat} {a : Allocation} {l : List Allocation} (h : a.live = false ∨ P n)
    (hl : LiveIn P (n + 1) l) : LiveIn P n (a :: l) := by
  intro j x hj hx
  cases j with
  | zero => simp at hj; subst hj; rcases h with h | h <;> simp_all
  | succ j => have := hl j x (by simpa using hj) hx; rwa [show n + (j + 1) = n + 1 + j by omega]

theorem LiveIn.append {P : Nat → Prop} {n : Nat} {l₁ l₂ : List Allocation} (h₁ : LiveIn P n l₁) (h₂ : LiveIn P (n + l₁.length) l₂) :
    LiveIn P n (l₁ ++ l₂) := by
  intro j x hj hx
  rcases Nat.lt_or_ge j l₁.length with h | h
  · rw [List.getElem?_append_left h] at hj; exact h₁ j x hj hx
  · rw [List.getElem?_append_right h] at hj
    have := h₂ _ x hj hx
    rwa [show n + l₁.length + (j - l₁.length) = n + j by omega] at this

theorem LiveIn.junk {P : Nat → Prop} {n : Nat} {l : List Allocation} (h : ∀ a ∈ l, a.live = false ∧ a.kind = .Stack) : LiveIn P n l := by
  intro j x hj hx; have := (h x (List.mem_of_getElem? hj)).1; simp_all

theorem LiveIn.set {P : Nat → Prop} {n i : Nat} {l : List Allocation} {a : Allocation} (hi : P (n + i)) (h : LiveIn P n l) :
    LiveIn P n (l.set i a) := by
  intro j x hj hx
  by_cases hij : i = j
  · subst hij; exact hi
  · rw [List.getElem?_set_ne hij] at hj; exact h j x hj hx

theorem LiveIn.setd {P : Nat → Prop} {n i : Nat} {l : List Allocation} {a : Allocation} (ha : a.live = false) (h : LiveIn (fun j => P j ∨ j = n + i) n l) :
    LiveIn P n (l.set i a) := by
  intro j x hj hx
  by_cases hij : i = j
  · subst hij
    have hl : i < l.length := by have := (List.getElem?_eq_some_iff.1 hj).1; simpa using this
    rw [List.getElem?_set_self hl] at hj; cases hj; simp_all
  · rw [List.getElem?_set_ne hij] at hj
    rcases h j x hj hx with h | h
    · exact h
    · omega

theorem LiveIn.lt {P : Nat → Prop} {n : Nat} {l : List Allocation} (h : ∀ j, j < n + l.length → P j) : LiveIn P n l := by
  intro j x hj _; exact h _ (by have := (List.getElem?_eq_some_iff.1 hj).1; omega)

theorem LiveIn.mono {P Q : Nat → Prop} {n : Nat} {l : List Allocation} (h : LiveIn P n l) (hPQ : ∀ j, P j → Q j) : LiveIn Q n l :=
  fun j x hj hx => hPQ _ (h j x hj hx)

/-- A lookup through the writes to other allocations and past new ones. -/
macro "mlook" : tactic => `(tactic| (
  try dsimp only
  simp (disch := (first | omega | (simp only [List.length_set, List.length_append, List.length_cons, List.length_nil]; omega))) only [List.getElem?_append_left, List.getElem?_set_ne, List.getElem?_set_self, List.length_set]
  try first | done | assumption | rfl))

/-- `M'` is `M` after writes that keep the place and size of the blocks at `X`, and allocations. -/
structure Same (N : Nat) (X : Nat → Prop) (M M' : List Allocation) : Prop where
  len : M.length ≤ M'.length
  same : ∀ (j : Nat) (D : Array (AbstractByte BasicProvenance)) (a : Int) (al : Nat) (kd : AllocationKind), j < N → M[j]? = some ⟨D, a, al, kd, true, ()⟩ →
    (X j ∧ ∃ D' : Array (AbstractByte BasicProvenance), D'.size = D.size ∧ M'[j]? = some ⟨D', a, al, kd, true, ()⟩) ∨ M'[j]? = M[j]?
  keep : ∀ j, j < N → j < M.length → ¬ X j → M'[j]? = M[j]?

theorem Same.refl {N : Nat} {X : Nat → Prop} {M : List Allocation} : Same N X M M := ⟨Nat.le_refl _, fun _ _ _ _ _ _ _ => .inr rfl, fun _ _ _ _ => rfl⟩

theorem Same.app {N : Nat} {X : Nat → Prop} {M M₁ T : List Allocation} (h : Same N X M M₁) : Same N X M (M₁ ++ T) := by
  refine ⟨by have := h.len; simp only [List.length_append]; omega, ?_, ?_⟩
  · intro j D a al kd hN hj
    have hl : j < M₁.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hj).1 h.len
    rw [List.getElem?_append_left hl]; exact h.same j D a al kd hN hj
  · intro j hN hj hx
    rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hj h.len)]; exact h.keep j hN hj hx

theorem Same.set {N : Nat} {X : Nat → Prop} {M M₁ : List Allocation} {i : Nat} {D D' : Array (AbstractByte BasicProvenance)} {a : Int} {al : Nat} {kd : AllocationKind}
    (h : Same N X M M₁) (hi : M[i]? = some ⟨D, a, al, kd, true, ()⟩) (hs : D'.size = D.size) (hX : X i) :
    Same N X M (M₁.set i ⟨D', a, al, kd, true, ()⟩) := by
  have hl : i < M₁.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi).1 h.len
  refine ⟨by have := h.len; simp only [List.length_set]; omega, ?_, ?_⟩
  · intro j E b bl ke hN hj
    by_cases hij : i = j
    · subst hij
      rw [hi] at hj; cases hj
      exact .inl ⟨hX, D', hs, List.getElem?_set_self hl⟩
    · rw [List.getElem?_set_ne hij]; exact h.same j E b bl ke hN hj
  · intro j hN hj hx
    have hij : i ≠ j := fun e => hx (e ▸ hX)
    rw [List.getElem?_set_ne hij]; exact h.keep j hN hj hx

theorem Same.any {N : Nat} {X : Nat → Prop} {M M' : List Allocation} (h : Same N X M M') {i : Nat} {a : Int} {sz al : Nat} (hi : Any M i a sz al) (hN : i < N := by omega) :
    Any M' i a sz al := by
  obtain ⟨D, hs, hi⟩ := hi
  rcases h.same _ _ _ _ _ hN hi with ⟨-, D', hs', h'⟩ | h'
  · exact ⟨D', hs'.trans hs, h'⟩
  · exact ⟨D, hs, h'.trans hi⟩

theorem Same.eq {N : Nat} {X : Nat → Prop} {M M' : List Allocation} (h : Same N X M M') {i : Nat} {b : Allocation} (hi : M[i]? = some b) (hx : ¬ X i) (hN : i < N := by omega) :
    M'[i]? = some b := (h.keep i hN (List.getElem?_eq_some_iff.1 hi).1 hx).trans hi

/-- The blocks the outer loop writes. -/
def oX (C : Ctx) (j : Nat) : Prop :=
  j ∈ [C.k, C.k + 4, C.k + 6, C.k + 8, C.k + 10, C.k + 11, C.k + 12, C.k + 13, C.k + 14, C.k + 15, C.k + 16, C.k + 17, C.i11, C.i14]
def iX (C : Ctx) (I : Inn) (j : Nat) : Prop :=
  j ∈ [C.k, C.k + 4, C.k + 6, C.k + 8, C.k + 10, C.k + 11, C.k + 12, C.k + 13, C.k + 14, C.k + 15, C.k + 16, C.k + 17, C.i11, C.kb, I.i17, I.i19, I.i23, I.i26]

theorem Base.next {C : Ctx} (hC : C.Ok) {A M M' : List Allocation} {d d' : Bytes} (hB : Base C A M d) {N : Nat} {X : Nat → Prop} (h : Same N X M M') (hN : C.i14 < N)
    (hX : ∀ j, X j → j = C.k ∨ (C.k + 4 ≤ j ∧ j ≤ C.k + 17 ∧ j ≠ C.k + 5 ∧ j ≠ C.k + 7 ∧ j ≠ C.k + 9) ∨ j = C.kb ∨ C.i11 ≤ j)
    (hdl : d'.length = d.length) (hb : M'[C.kb]? = some ⟨d'.toArray, C.ab, 8, .Heap, true, ()⟩) : Base C A M' d' := by
  obtain ⟨keep, len, dl, lw, lv, s0, s1, s2, s3, s9, s15, s20, s21, s31, s32, s37, s38, s53, s54, s55, s58, s59, s60, s4, s6, b, s10, s11⟩ := hB
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, -⟩ := hC
  have hN' : ∀ j, j < C.k ∨ j = C.k + 1 ∨ j = C.k + 2 ∨ j = C.k + 3 ∨ j = C.k + 5 ∨ j = C.k + 7 ∨ j = C.k + 9 ∨ j = C.k + 18 ∨ j = C.i6 ∨ j = C.i10 → ¬ X j := by
    intro j hj hx; have := hX j hx; omega
  have hl := h.len
  exact ⟨fun j hj => (h.keep j (by omega) (by omega) (hN' j (by omega))).trans (keep j hj), by omega, by omega, h.eq lw (hN' _ (by omega)), h.eq lv (hN' _ (by omega)),
    h.any s0, h.eq s1 (hN' _ (by omega)), h.eq s2 (hN' _ (by omega)), h.eq s3 (hN' _ (by omega)), h.any s9, h.eq s15 (hN' _ (by omega)), h.any s20,
    h.eq s21 (hN' _ (by omega)), h.any s31, h.eq s32 (hN' _ (by omega)), h.any s37, h.any s38, h.any s53, h.any s54, h.any s55, h.any s58, h.any s59, h.any s60,
    h.eq s4 (hN' _ (by omega)), h.eq s6 (hN' _ (by omega)), hb, h.eq s10 (hN' _ (by omega)), h.any s11⟩

/-- An iteration of the inner loop, from what it did to the memory. -/
theorem IInv.next {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Knap.Names} {C : Ctx} {A : List Allocation} {I : Inn} {s c j j' : Int} {x : Bool} {d d' : Bytes}
    {M M' : List Allocation} {acc : List Access} {ch : Nat} (hC : C.Ok) (hI : I.Ok C) (hB : Base C A M d) (hr : M[C.i14]? = some (Stk (rng s C.cap x) C.a14 8))
    (hIM : InnM C I M c j) (h : Same (I.i26 + 1) (iX C I) M M') (hD : Dead C (iDead C I) M')
    (hdl : d'.length = d.length) (hb : M'[C.kb]? = some ⟨d'.toArray, C.ab, 8, .Heap, true, ()⟩)
    (h26 : M'[I.i26]? = some (Stk (u64Bytes j' ++ u64Bytes C.n) I.a26 8)) :
    IInv prog gp fp vp ns C A I s x c j' d' (soloMachine prog gp fp vp M' acc (iFrame ns C I :: C.cf :: C.callers) C.out ch) := by
  have hB' := hB.next hC h (by
    have := hI.h16; have := hI.h17; have := hI.h19; have := hI.h22; have := hI.h23; have := hI.h26; omega) (by
    intro j hj; simp only [iX, List.mem_cons, List.not_mem_nil, or_false] at hj
    have := hI.h16; have := hI.h17; have := hI.h19; have := hI.h22; have := hI.h23; have := hI.h26; have := hC.h14
    omega) hdl hb
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, -⟩ := hC
  obtain ⟨g16, g17, g19, g22, g23, g26, -⟩ := hI
  obtain ⟨ilen, s16, s17, s19, s22, s23, s26⟩ := hIM
  have hl := h.len
  refine ⟨M', acc, ch, hB', h.eq hr ?_, ⟨by omega, h.eq s16 ?_, h.any s17, h.any s19, h.eq s22 ?_, h.any s23, h26⟩, hD, rfl⟩ <;>
    (intro hj; simp only [iX, List.mem_cons, List.not_mem_nil, or_false] at hj; omega)

/-- An iteration of the outer loop, from what it did to the memory. -/
theorem OInv.next {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Knap.Names} {C : Ctx} {A : List Allocation} {I : Inn} {s c j : Int} {x : Bool} {d : Bytes}
    {M M' : List Allocation} {acc : List Access} {ch : Nat} (hC : C.Ok) (hI : I.Ok C) (hB : Base C A M d) (hr : M[C.i14]? = some (Stk (rng s C.cap x) C.a14 8))
    (h : Same I.i16 (iX C I) M M') (hD : Dead C (oDead C) M')
    (hb : M'[C.kb]? = some ⟨d.toArray, C.ab, 8, .Heap, true, ()⟩) :
    OInv prog gp fp vp ns C A s x d (soloMachine prog gp fp vp M' acc (oFrame ns C :: C.cf :: C.callers) C.out ch) := by
  have hB' := hB.next hC h (by
    have := hI.h16; have := hI.h17; have := hI.h19; have := hI.h22; have := hI.h23; have := hI.h26; omega) (by
    intro j hj; simp only [iX, List.mem_cons, List.not_mem_nil, or_false] at hj
    have := hI.h16; have := hI.h17; have := hI.h19; have := hI.h22; have := hI.h23; have := hI.h26; have := hC.h14
    omega) rfl hb
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, -⟩ := hC
  obtain ⟨g16, g17, g19, g22, g23, g26, -⟩ := hI
  refine ⟨M', acc, ch, hB', h.eq hr ?_, hD, rfl⟩
  intro hj; simp only [iX, List.mem_cons, List.not_mem_nil, or_false] at hj; omega

/-- Entering the inner loop. -/
theorem IInv.enter {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Knap.Names} {C : Ctx} {A : List Allocation} {I : Inn} {s c : Int} {x : Bool} {d : Bytes}
    {M M' : List Allocation} {acc : List Access} {ch : Nat} (hC : C.Ok) (hB : Base C A M d)
    (h : Same (C.i14 + 1) (oX C) M M') (hD : Dead C (iDead C I) M')
    (hb : M'[C.kb]? = some ⟨d.toArray, C.ab, 8, .Heap, true, ()⟩)
    (hr : M'[C.i14]? = some (Stk (rng s C.cap x) C.a14 8)) (hIM : InnM C I M' c 0) :
    IInv prog gp fp vp ns C A I s x c 0 d (soloMachine prog gp fp vp M' acc (iFrame ns C I :: C.cf :: C.callers) C.out ch) := by
  have hB' := hB.next hC h (by omega) (by
    intro j hj; simp only [oX, List.mem_cons, List.not_mem_nil, or_false] at hj
    have := hC.h14
    omega) rfl hb
  exact ⟨M', acc, ch, hB', hr, hIM, hD, rfl⟩

theorem Same.set' {N : Nat} {X : Nat → Prop} {M M₁ : List Allocation} {i : Nat} {D D' : Array (AbstractByte BasicProvenance)} {a : Int} {al : Nat} {kd : AllocationKind}
    (hi : M[i]? = some ⟨D, a, al, kd, true, ()⟩) (hs : D'.size = D.size) (hX : X i) (h : Same N X M M₁) :
    Same N X M (M₁.set i ⟨D', a, al, kd, true, ()⟩) := h.set hi hs hX

theorem Same.set2 {N : Nat} {X : Nat → Prop} {M M₁ : List Allocation} {i : Nat} {b : Allocation} (hi : N ≤ i) (h : Same N X M M₁) :
    Same N X M (M₁.set i b) := by
  refine ⟨by have := h.len; simp only [List.length_set]; omega, ?_, ?_⟩
  · intro j E b bl ke hN hj
    rw [List.getElem?_set_ne (by omega)]; exact h.same j E b bl ke hN hj
  · intro j hN hj hx
    rw [List.getElem?_set_ne (by omega)]; exact h.keep j hN hj hx

/-- `Same` for a memory written as sets and appends. -/
macro "msame" : tactic => `(tactic| (
  repeat' first
    | with_reducible exact Same.refl
    | with_reducible refine Same.app ?_
    | (refine Same.set' (by assumption) ?_ ?_ ?_
       · first | (simp [rng, u64Bytes]; done) | rfl
       · simp [iX, oX])
    | with_reducible refine Same.set2 (by omega) ?_))

macro "mdead" : tactic => `(tactic| (
  refine Dead.iff.2 ?_
  repeat' first
    | with_reducible exact LiveIn.nil
    | (with_reducible refine LiveIn.cons (.inl ?_) ?_; rfl)
    | (with_reducible refine LiveIn.setd ?_ ?_; rfl)
    | with_reducible refine LiveIn.set ?_ ?_
    | with_reducible exact LiveIn.junk (by assumption)
    | with_reducible exact Dead.iff.1 (by assumption)
    | (with_reducible refine LiveIn.mono (Dead.iff.1 (by assumption)) ?_
       intro j hj
       simp only [iDead, oDead, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
       clear * - hj
       omega)
    | with_reducible refine LiveIn.append ?_ ?_
    | (with_reducible refine LiveIn.cons (.inr ?_) ?_)
    | (simp [iDead, oDead]; done)
    | (simp only [iDead, oDead, List.mem_cons, List.not_mem_nil, or_false, List.length_append, List.length_set, List.length_cons, List.length_nil]; omega)
    | (left; omega)))

/-- The length of a memory written as sets and appends. -/
macro "mlen" : tactic => `(tactic| (
  with_reducible show @Eq Nat _ _
  simp only [List.length_append, List.length_set, List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add, Nat.reduceAdd]
  try omega))

/-- `minirust_call2` for a summary whose first conditions are the numbers of the callee's locals. -/
macro "mcall " h:term " entering " k:num : tactic => `(tactic| (
      minirust_split_allocs $k
      apply Reaches.call
      case hd => minirust_depth_le
      case summary =>
        apply $h <;> first | mlen | minirust_call_side
      intro _ hexit
      unfold CallExit at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))

end AV0029
