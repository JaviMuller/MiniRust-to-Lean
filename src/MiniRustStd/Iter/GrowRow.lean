import MiniRustStd.Iter.NextRow
import MiniRustStd.Iter.MapAdaptor
import MiniRustTools.Closures.RefCallIn
/-!
# A row of calls of `next` and `size_hint`, in a memory given by its beginning

`GrowRow` is `NextRow` with the size hints that `Vec::extend_desugared` asks for when the buffer is full. `NextTo.run` and `RefCallIn.run` give the calls
in any memory that starts with the caller's (`Starts`): the form for a loop whose memory is known by lookups, as in `Iter/ExtendGrow*.lean`.
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The memory `A` starts with `pre`. -/
def Starts (pre A : List Allocation) : Prop := ∀ i < pre.length, A[i]? = pre[i]?

theorem Starts.of {pre A P : List Allocation} (h : Starts pre A) (h' : ∀ i < pre.length, P[i]? = A[i]?) : Starts pre P :=
  fun i hi => (h' i hi).trans (h i hi)

theorem Starts.refl (pre : List Allocation) : Starts pre pre := fun _ _ => rfl

theorem Starts.append {pre A : List Allocation} (h : Starts pre A) (hl : pre.length ≤ A.length) (L : List Allocation) : Starts pre (A ++ L) :=
  fun i hi => by rw [List.getElem?_append_left (by omega)]; exact h i hi

theorem Starts.eq {pre A : List Allocation} (h : Starts pre A) : pre ++ A.drop pre.length = A := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < pre.length
  · rw [List.getElem?_append_left hi]; exact (h i hi).symm
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega

theorem Starts.length {pre A : List Allocation} (h : Starts pre A) : pre.length ≤ A.length := by
  by_contra hc
  have h1 := h A.length (by omega)
  rw [List.getElem?_eq_none (Nat.le_refl _)] at h1
  have := List.getElem?_eq_none_iff.mp h1.symm
  omega

/-- What `size_hint` returns: the lower bound `lo` and the upper bound `Some(hi)`. -/
def hintRange (lo hi : Nat) : Bytes := (u64Bytes lo).toList ++ ((u64Bytes 1).toList ++ (u64Bytes hi).toList)

/-- **The elements of an iterator, with its size hints**: from the state `ib`, `next` returns `g i`, `g (i + 1)`, … (`j` elements), then `None`; after
an element, `size_hint` gives a lower bound that is at most the number of the elements left. -/
def GrowRow (sg : Signedness) (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n sh : FnName) (isz : Nat) (t : Ty) (g : Nat → Int) (pre : List Allocation) : Nat → Nat → Bytes → Prop
  | 0, _, ib => ∃ ib', NextTo o prog gp fp vp n isz 8 (optIntV sg) ib pre noneI64 ib'
  | j + 1, i, ib => ∃ ib1 lo hi, NextTo o prog gp fp vp n isz 8 (optIntV sg) ib pre (someI64 (g i)) ib1 ∧ IntIn sg (g i) ∧ (∃ v, TypedAt pre t v ib1) ∧
      RefCallIn o prog gp fp vp sh isz 8 hintV ib1 pre (hintRange lo hi) ∧ lo ≤ j ∧ GrowRow sg o prog gp fp vp n sh isz t g pre j (i + 1) ib1

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {R : VTy} {pre : List Allocation}

theorem _root_.MiniRust.RefCallIn.starts {sz al : Nat} {pl res : Bytes} (h : RefCallIn o prog gp fp vp n sz al R pl pre res) {A : List Allocation}
    (hA : Starts pre A) : RefCallIn o prog gp fp vp n sz al R pl A res := by
  have := h.append (A.drop pre.length)
  rwa [hA.eq] at this

theorem NextTo.starts {isz ia : Nat} {ib res ib' : Bytes} (h : NextTo o prog gp fp vp n isz ia R ib pre res ib') {A : List Allocation}
    (hA : Starts pre A) : NextTo o prog gp fp vp n isz ia R ib A res ib' := by
  have := h.append (A.drop pre.length)
  rwa [hA.eq] at this

theorem GrowRow.starts {sg : Signedness} {sh : FnName} {isz : Nat} {t : Ty} {g : Nat → Int} {A : List Allocation} (hA : Starts pre A) :
    ∀ {j i : Nat} {ib : Bytes}, GrowRow sg o prog gp fp vp n sh isz t g pre j i ib → GrowRow sg o prog gp fp vp n sh isz t g A j i ib
  | 0, _, _, ⟨ib', h⟩ => ⟨ib', h.starts hA⟩
  | _ + 1, _, _, ⟨ib1, lo, hi, h, hg, ⟨v, hv⟩, hh, hl, hr⟩ =>
    ⟨ib1, lo, hi, h.starts hA, hg, ⟨v, by have := hv.append (A.drop pre.length); rwa [hA.eq] at this⟩, hh.starts hA, hl, GrowRow.starts hA hr⟩

/-- **A call of `next`** on the iterator in the allocation `ke` of a memory `P` that starts with `pre`. -/
theorem NextTo.run {isz ia : Nat} {ib res ib' : Bytes} (h : NextTo o prog gp fp vp n isz ia R ib pre res ib') :
    ib'.length = ib.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (mutRefTy isz ia) ls bl st ∧ FnIn prog n f ∧
    ∀ (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (P : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      P.length = k → RetSlot P r raddr R.sz R.al → LocalAddr raddr R.al R.sz → LocalAddr x0 R.al R.sz → LocalAddr x1 8 8 →
      Starts pre P → pre.length ≤ r → pre.length ≤ ke → ke ≠ r →
      P[ke]? = some ⟨ib.toArray, ae, ab, kd, true, ()⟩ → ae % ia = 0 → LocalAddr ae 1 ib.length →
      Reaches o (CallExit prog gp fp vp (P.set ke ⟨ib'.toArray, ae, ab, kd, true, ()⟩) r raddr R.al res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩, ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hl, hp, f, ls, bl, st, hf, hn, ?_⟩
  intro ke ae ab kd P k r raddr x0 x1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have := H (P.drop pre.length) k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd
  rw [g6.eq] at this
  exact this g1 g7 g2 g3 g4 g5 g8 g9 g10 g11 g12

/-- **A call of a function on a reference** to the value in the allocation `kx` of a memory `P` that starts with `pre`. -/
theorem _root_.MiniRust.RefCallIn.run {sz al : Nat} {pl res : Bytes} (h : RefCallIn o prog gp fp vp n sz al R pl pre res) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
    ∀ (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (P : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      P.length = k → RetSlot P r raddr R.sz R.al → LocalAddr raddr R.al R.sz → LocalAddr x0 R.al R.sz → LocalAddr x1 8 8 →
      Starts pre P → pre.length ≤ r → pre.length ≤ kx → kx ≠ r →
      P[kx]? = some ⟨pl.toArray, ax, ab, kd, true, ()⟩ → ax % al = 0 → LocalAddr ax 1 pl.length →
      Reaches o (CallExit prog gp fp vp P r raddr R.al res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h.call
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro kx ax ab kd P k r raddr x0 x1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have := H (P.drop pre.length) k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd
  rw [g6.eq] at this
  exact this g1 g7 g2 g3 g4 g5 g8 g9 g10 g11 g12
end

namespace Rules.Starts
/-- `minirust_call`'s discharger for `Starts` in a memory with changed and new allocations behind the caller's. -/
scoped macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine Library.Starts.of (by assumption) fun i hi => ?_; minirust_lookup; try rfl; done))
end Rules.Starts

end MiniRust.Library
