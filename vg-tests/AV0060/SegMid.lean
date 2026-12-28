import AV0060.SegCut
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

theorem mid_get {Q L J J' : List Allocation} {k : Nat} (h : Q.length + L.length ≤ k) (hb : k < Q.length + L.length + J.length) :
    (Q ++ (L ++ (J ++ J')))[k]? = J[k - Q.length - L.length]? := by
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]

theorem mid_agree {Q J J' L L' : List Allocation} {k n : Nat} {P : Prop} (hL : L.length = n) (hL' : L'.length = n)
    (h : (P ∧ k < Q.length) ∨ Q.length + n ≤ k) (hb : k < Q.length + n + J.length) :
    (Q ++ (L ++ (J ++ J')))[k]? = (Q ++ (L' ++ J))[k]? := by
  rcases h with ⟨-, hj⟩ | hj
  · rw [List.getElem?_append_left hj, List.getElem?_append_left hj]
  · have := mid_get (Q := Q) (L := L') (J := J) (J' := []) (k := k) (by omega) (by omega)
    rw [List.append_nil] at this
    rw [mid_get (by omega) (by omega), this, hL, hL']

/-- Forget the bytes of the dead allocations in the goal. -/
elab "seg_dead" : tactic => do
  for _ in [0:80] do
    let g ← Lean.Elab.Tactic.getMainGoal
    let done ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let some e := ty.find? fun e =>
          e.getAppFn.isConstOf ``Allocation.mk && e.getAppNumArgs ≥ 6 &&
          (let q := e.getAppArgs
           let n := q.size
           q[n-2]!.isConstOf ``Bool.false && !q[n-6]!.isFVar && !q[n-6]!.hasLooseBVars) | return true
      let q := e.getAppArgs
      let (_, g') ← g.generalize #[{ expr := q[q.size-6]!, xName? := some `dead }]
      Lean.Elab.Tactic.replaceMainGoal [g']
      return false
    if done then break

/-- Rewrite rules for two values of 40 bytes, stored side by side in 80 bytes. -/
theorem pair_rules {a b : Bytes} (ha : a.length = 40) (hb : b.length = 40) :
    (∀ X : Bytes, (a ++ X).take 40 = a) ∧ (∀ X : Bytes, (a ++ X).drop 40 = X) ∧ (a ++ b).take 80 = a ++ b ∧
    (∀ X : Bytes, List.drop (40 + b.length) (a ++ List.drop a.length X) = X.drop 80) ∧ a ++ b ≠ [] ∧ (a ++ b).drop 80 = [] := by
  refine ⟨fun X => ?_, fun X => ?_, List.take_of_length_le (by simp [ha, hb]), fun X => ?_, ?_, List.drop_of_length_le (by simp [ha, hb])⟩
  · rw [← ha, List.take_left]
  · rw [← ha, List.drop_left]
  · rw [hb, List.drop_append, List.drop_of_length_le (by omega), ha, List.drop_drop, List.nil_append]
  · intro h; have := congrArg List.length h; simp [ha, hb] at this

/-- The tree that the inner call returned is typed in every later memory: the locals in the middle may change. -/
theorem typed_mid {t : ST} (hf : t.Fits) {Q J : List Allocation} {ids : List Nat} {bs : Bytes} {n : Nat} {P : Nat → Prop}
    (h : ∀ L' : List Allocation, L'.length = n → t.repN (Q ++ (L' ++ J)) ids bs)
    (hin : ∀ j ∈ ids, (P j ∧ j < Q.length) ∨ Q.length + n ≤ j) :
    ∃ ol or, bs = nB t.v t.lo t.hi ol or ∧ ∀ (L' L : List Allocation), L'.length = n →
      TypedAt (Q ++ (L' ++ (J ++ L))) nTy (nVal t.v t.lo t.hi ol or) bs := by
  have h0 := h (List.replicate n ⟨#[], 0, 1, .Stack, false, ()⟩) (List.length_replicate ..)
  obtain ⟨ol, or, e, hT⟩ := ST.repN_typed hf h0
  refine ⟨ol, or, e, fun L' L hL' => hT _ fun k hk => ?_⟩
  have hb := ST.repN_bound h0 k hk
  simp only [List.length_append, List.length_replicate] at hb
  exact mid_agree hL' (List.length_replicate ..) (hin k hk) (by omega)
end MiniRust.VGTest.AV0060
