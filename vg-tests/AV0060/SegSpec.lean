import AV0060.SegRep
import MiniRustStd.Common

/-! What `modify` does, as a statement about one tree. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

/-- The machine after `modify` returned a node `t'` into the allocation `r` of the caller's memory `pre`: the
allocations `ids` of the argument may have changed, the others have not; what the call made is dead, or in `ids'`. -/
def ModExit (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (r : Nat) (raddr : Int) (t' : ST) (ids : List Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (Q J : List Allocation) (bs' : Bytes) (ids' : List Nat) (acc : List Access) (c : Nat),
    Q.length = pre.length ∧ (∀ j, j ∉ ids → Q[j]? = pre[j]?) ∧
    t'.repN (Q ++ J) ids' bs' ∧ ids'.Nodup ∧ (∀ j ∈ ids', j ∈ ids ∨ pre.length ≤ j) ∧ CallJunk pre.length ids' J ∧
    m = soloMachine prog gp fp vp (Q.set r ⟨bs'.toArray, raddr, 8, .Stack, true, ()⟩ ++ J) acc
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c

/-- `modify` on the tree `t`, in any caller. -/
def ModSpec (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ModF.Names) (i x : Int) (t : ST) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ids : List Nat) (bs : Bytes),
    pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 →
    LocalAddr x0 8 40 → LocalAddr x1 8 40 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
    t.repN pre ids bs → ids.Nodup → r ∉ ids →
    Reaches o (ModExit prog gp fp vp pre r raddr (t.mod i x) ids cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨bs.toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(i64Bytes i).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (ModF.translation_modify ns) 42 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c)

/-- `modify` on a subtree in the part `pre` of its caller's memory `pre ++ L`: the caller's locals `L` stay as they are,
except the return place. -/
theorem ModSpec.inner {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : ModF.Names} {i x : Int} {t : ST} (IH : ModSpec o prog gp fp vp ns i x t)
    {pre : List Allocation} {ids : List Nat} {bs : Bytes} (hrep : t.repN pre ids bs) (hnd : ids.Nodup) :
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr 40 8 → LocalAddr raddr 8 40 →
    LocalAddr x0 8 40 → LocalAddr x1 8 40 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
    Reaches o (fun m => ∃ (Q J : List Allocation) (bs' : Bytes) (ids' : List Nat) (acc : List Access) (c : Nat),
        Q.length = pre.length ∧ (∀ j, j ∉ ids → Q[j]? = pre[j]?) ∧
        (∀ L', L'.length = L.length → (t.mod i x).repN (Q ++ (L' ++ J)) ids' bs') ∧ ids'.Nodup ∧
        (∀ j ∈ ids', (j ∈ ids ∧ j < Q.length) ∨ Q.length + L.length ≤ j) ∧ CallJunk (Q.length + L.length) ids' J ∧
        m = soloMachine prog gp fp vp (Q ++ (L.set (r - pre.length) ⟨bs'.toArray, raddr, 8, .Stack, true, ()⟩ ++ J)) acc
          ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        ((pre ++ L) ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨bs.toArray, x1, 8, .Stack, true, ()⟩,
                 ⟨(i64Bytes i).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes x).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (ModF.translation_modify ns) 42 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hr hslot h h0 h1 h2 h3
  have hb := ST.repN_bound hrep
  have hrep' : t.repN (pre ++ L) ids bs := ST.repN_congr (fun j hj => List.getElem?_append_left (hb j hj)) hrep
  refine (IH (pre ++ L) k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ids bs hk hslot h h0 h1 h2 h3 hrep' hnd
    (fun hh => by have := hb r hh; omega)).mono ?_ (fun _ _ h => h)
  rintro m ⟨Q, J, bs', ids', acc', c', hQ, hQ', hrp, hnd', hin, hj, rfl⟩
  obtain ⟨Q0, hQ0, rfl, hQ0'⟩ := split_agree hQ (fun j hj => hQ' j fun hh => by have := hb j hh; omega)
  refine ⟨Q0, J, bs', ids', acc', c', hQ0, fun j hj => ?_, fun L' hL' => ?_, hnd', fun j hj => ?_, ?_, ?_⟩
  · by_cases hjl : j < pre.length
    · rw [hQ0' j hjl, hQ' j hj, List.getElem?_append_left hjl]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · refine ST.repN_congr (fun j hj => ?_) hrp
    rcases hin j hj with hjj | hjj
    · have := hb j hjj
      rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [List.length_append] at hjj
      rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hL']
  · rcases hin j hj with hjj | hjj
    · exact .inl ⟨hjj, hQ0 ▸ hb j hjj⟩
    · exact .inr (by rw [List.length_append] at hjj; omega)
  · rwa [List.length_append, ← hQ0] at hj
  · rw [List.set_append_right _ _ (by omega), hQ0, List.append_assoc]

end MiniRust.VGTest.AV0060
