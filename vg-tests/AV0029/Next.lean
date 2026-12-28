import AV0029.State
/-! `RangeInclusive::next` on `s..=e`, not exhausted: both cases in one statement; `u64::max`. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option linter.unusedVariables false

theorem kNext (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns)
    (kx : Nat) (ax s e s' : Int) (x' : Bool) (hax : LocalAddr ax 8 24) (hs0 : 0 ≤ s) (he : e < U64_MOD)
    (hn : (s < e ∧ s' = s + 1 ∧ x' = false) ∨ (s = e ∧ s' = e ∧ x' = true)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨rng s e false, ax, 8, .Stack, true, ()⟩ →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨rng s' e x', ax, 8, .Stack, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNext.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  rcases hn with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact rangeInclusiveNext_some_summary o prog gp fp vp ns hb hp pre k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack s e
      h1 h2 h3 h4 h5 h6 hax h7 hs0 (by omega) (by omega) he h
  · subst h
    exact rangeInclusiveNext_last_summary o prog gp fp vp ns hb hp pre k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack s s
      h1 h2 h3 h4 h5 h6 hax h7 hs0 (by omega) (by omega) he rfl

theorem kNone (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns)
    (kx : Nat) (ax s e : Int) (x : Bool) (hax : LocalAddr ax 8 24) (hs0 : 0 ≤ s) (hs1 : s < U64_MOD) (he0 : 0 ≤ e) (he : e < U64_MOD)
    (hn : x = true ∨ e < s) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨rng s e x, ax, 8, .Stack, true, ()⟩ →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RangeInclusiveNext.range_next ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) :=
  fun pre k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 =>
    rangeInclusiveNext_none_summary o prog gp fp vp ns hb hp pre k r raddr x0 x1 acc cf callers nb ub c out kx ax .Stack s e x
      h1 h2 h3 h4 h5 h6 hax h7 hs0 hs1 he0 he hn
end AV0029
