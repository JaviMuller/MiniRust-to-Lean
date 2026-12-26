import MiniRustStd.Iter.MapForEach
import MiniRustStd.Int64
/-!
# One call of `next`, and a row of them

`NextTo` states what one call of `next` does to an iterator anywhere behind the caller's memory; `NextRow` a row of calls up to the `None`.
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The function `n` (`Iterator::next`), called on `&mut` of the iterator `ib`** (`is` bytes aligned to `ia`, behind `pre`), returns `res`
and leaves the iterator `ib'`; the rest of the memory does not change. -/
def NextTo (n : FnName) (isz ia : Nat) (R : VTy) (ib : Bytes) (pre : List Allocation) (res ib' : Bytes) : Prop :=
  ib'.length = ib.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (mutRefTy isz ia) ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind),
    (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
    LocalAddr x0 R.al R.sz → LocalAddr x1 8 8 →
    pre.length ≤ ke → ke ≠ r → (pre ++ L)[ke]? = some ⟨ib.toArray, ae, ab, kd, true, ()⟩ → ae % ia = 0 → LocalAddr ae 1 ib.length →
    Reaches o (CallExit prog gp fp vp ((pre ++ L).set ke ⟨ib'.toArray, ae, ab, kd, true, ()⟩) r raddr R.al res.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
                 ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)
end

/-- `Option<T>`. -/
abbrev optIntV (sg : Signedness) : VTy := ⟨optIntTy sg, 16, 8⟩

/-- The bytes of a `Some(v)` and of a `None` of `Option<T>`. -/
def someI64 (v : Int) : Bytes := (u64Bytes 1).toList ++ i64Bytes v

def noneI64 : Bytes := (u64Bytes 0).toList ++ List.replicate 8 .Uninit

/-- **The elements of an iterator**: from the state `ib`, `next` returns `g i`, `g (i + 1)`, … (`j` elements), then `None`. -/
def NextRow (sg : Signedness) (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (isz ia : Nat) (t : Ty) (g : Nat → Int) (pre : List Allocation) : Nat → Nat → Bytes → Prop
  | 0, _, ib => ∃ ib', NextTo o prog gp fp vp n isz ia (optIntV sg) ib pre noneI64 ib'
  | j + 1, i, ib => ∃ ib1, NextTo o prog gp fp vp n isz ia (optIntV sg) ib pre (someI64 (g i)) ib1 ∧ IntIn sg (g i) ∧ (∃ v, TypedAt pre t v ib1) ∧
      NextRow sg o prog gp fp vp n isz ia t g pre j (i + 1) ib1

/-- `NextTo` in a memory that starts with the caller's. -/
theorem NextTo.append {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {isz ia : Nat} {R : VTy} {ib : Bytes} {pre : List Allocation} {res ib' : Bytes}
    (h : NextTo o prog gp fp vp n isz ia R ib pre res ib') (A : List Allocation) : NextTo o prog gp fp vp n isz ia R ib (pre ++ A) res ib' := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hl, hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [List.length_append] at h2 h7
  rw [List.append_assoc] at h1 h3 h9 ⊢
  exact H (A ++ L) k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd h1 (by omega) h3 h4 h5 h6 (by omega) h8 h9 h10 h11

theorem NextTo.at {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {isz ia : Nat} {R : VTy} {ib : Bytes} {pre : List Allocation} {res ib' : Bytes}
    (h : NextTo o prog gp fp vp n isz ia R ib pre res ib') {A : List Allocation} (hA : A.take pre.length = pre) :
    NextTo o prog gp fp vp n isz ia R ib A res ib' := by
  have := h.append (A.drop pre.length)
  rwa [show pre ++ A.drop pre.length = A by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _] at this

end MiniRust.Library
