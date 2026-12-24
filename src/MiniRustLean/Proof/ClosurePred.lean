import MiniRustLean.Proof.ClosureCall

/-!
# What the predicate of a `filter` does

`Filter::next` over `Copied` moves an element into a local of its own and calls the predicate on a reference to it. Both the
environment and that local lie behind the memory `pre` the caller speaks about, in either order, so `ClosureTo`
(`Proof/ClosureCall.lean`), whose argument may only point into `pre`, does not fit: `PredTo` has a place for each.
-/

namespace MiniRust

/-- The byte of a `bool`. -/
def boolBytes (b : Bool) : Bytes := [.Init (if b then 1 else 0) none]

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The predicate `n`** (`FnMut(&X) -> bool`, its environment `es` bytes aligned to `ea`), **called on a reference to the bytes
`x` in the memory `pre` with the environment `eb`, returns `b` and changes nothing**, wherever the environment (`ke`) and the
element (`kv`) lie behind `pre`. -/
def PredTo (n : FnName) (es ea : Nat) (X : VTy) (eb x : Bytes) (pre : List Allocation) (b : Bool) : Prop :=
  (∃ p, FnAt fp n p) ∧
  ∃ f ls bl st, f = fn2 .Bool (mutRefTy es ea) (sharedRefTy X.sz X.al) ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes) (kv : Nat) (av : Int),
    pre.length ≤ ke → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea →
    pre.length ≤ kv → kv ≠ ke → (pre ++ L)[kv]? = some ⟨x.toArray, av, X.al, .Stack, true, ()⟩ → LocalAddr av X.al X.sz →
    Run2 o prog gp fp vp (fun r => pre.length ≤ r ∧ ke ≠ r ∧ kv ≠ r) f st ⟨mutRefTy es ea, 8, 8⟩ ⟨sharedRefTy X.sz X.al, 8, 8⟩ ⟨.Bool, 1, 1⟩
      (ptrBytes ke (ae + dl.length)) (ptrBytes kv av) (pre ++ L) (boolBytes b) (pre ++ L)
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem PredTo.append {n : FnName} {es ea : Nat} {X : VTy} {eb x : Bytes} {pre : List Allocation} {b : Bool}
    (h : PredTo o prog gp fp vp n es ea X eb x pre b) (L : List Allocation) : PredTo o prog gp fp vp n es ea X eb x (pre ++ L) b := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' ke ae ab kd dl dr kv av h1 h2 h3 h4 h5 h6
  rw [List.append_assoc] at h2 h5 ⊢
  simp only [List.length_append] at h1 h3
  exact (H (L ++ L') ke ae ab kd dl dr kv av (by omega) h2 (by omega) h4 h5 h6).mono
    fun r h => ⟨by have := h.1; simp only [List.length_append] at this; omega, h.2⟩

/-- `PredTo` as a summary for a caller that has the memory as one list `A`. -/
theorem PredTo.call {n : FnName} {es ea : Nat} {X : VTy} {eb x : Bytes} {pre : List Allocation} {b : Bool}
    (h : PredTo o prog gp fp vp n es ea X eb x pre b) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 .Bool (mutRefTy es ea) (sharedRefTy X.sz X.al) ls bl st ∧ FnIn prog n f ∧
    ∀ (A : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind)
      (dl dr : Bytes) (kv : Nat) (av : Int),
      A.length = k → A.take pre.length = pre → pre.length ≤ r → RetSlot A r raddr 1 1 → LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre.length ≤ ke → ke ≠ r → A[ke]? = some ⟨(dl ++ (eb ++ dr)).toArray, ae, ab, kd, true, ()⟩ → (ae + dl.length) % ea = 0 →
      LocalAddr ae 1 (dl.length + eb.length + dr.length) →
      pre.length ≤ kv → kv ≠ ke → kv ≠ r → A[kv]? = some ⟨x.toArray, av, X.al, .Stack, true, ()⟩ → LocalAddr av X.al X.sz →
      Reaches o (CallExit prog gp fp vp A r raddr 1 (boolBytes b).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (A ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
              ⟨(ptrBytes ke (ae + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨(ptrBytes kv av).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro A k r raddr x0 x1 x2 acc cf callers nb ub c out ke ae ab kd dl dr kv av g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18
  obtain ⟨L, rfl⟩ : ∃ L, A = pre ++ L := ⟨A.drop pre.length, by
    conv => rhs; arg 1; rw [← g2]
    exact (List.take_append_drop _ _).symm⟩
  have := H L ke ae ab kd dl dr kv av g9 ⟨g11, g12, g13⟩ g14 g15 g17 g18 [] k r raddr x0 x1 x2 acc cf callers nb ub c out
    (by simpa using g1) ⟨g3, g10, g16⟩ (by simpa using g4) g5 g6 g7 g8
  simpa only [List.append_nil] using this

end MiniRust
