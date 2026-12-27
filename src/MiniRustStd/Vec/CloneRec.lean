import MiniRustStd.Vec.CloneD

/-!
# `Clone` of a recursive type with a `Vec` of itself

For `struct Node { c: Vec<Node>, … }` the clone of a node calls `Vec::<Node>::clone`, which calls the clone of a node.
`cloneRec` ties the two: if the node's `clone` is right whenever that of its `Vec` of children is (`hnode`, one run of its body),
it is right for every node whose sizes fit (`KidsFit`). `RefCloneTo.retype` names the return type of `Vec::clone`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The bytes that a `Vec::clone` of elements that own memory may copy (`hn` of `vecCloneD_cloneTo`). -/
abbrev CloneBytes (n : Nat) : Prop := n ≤ VEC_BYTES_MAX

/-- **The number of children of `x` and of every node below it satisfies `P`** (`kids x`: the children). In particular the tree
below `x` is finite, so a proof goes by induction on it. -/
inductive KidsFit {α : Type} (kids : α → List α) (P : Nat → Prop) : α → Prop
  | mk (x : α) : P (kids x).length → (∀ y ∈ kids x, KidsFit kids P y) → KidsFit kids P x

/-- A function has one return type: the one of its body in the program. -/
theorem _root_.MiniRust.RefCloneTo.retype {α : Type} {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {rt rt' : Ty} {sz al : Nat} {r : Rep α} {v : α} {pt : Ty} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat}
    (h : RefCloneTo o prog gp fp vp n rt sz al r v) (hf : FnIn prog n (refFn rt' pt ls bl st)) :
    RefCloneTo o prog gp fp vp n rt' sz al r v := by
  obtain ⟨h1, f, ls', bl', st', e, hn, H⟩ := h
  have e1 : f = refFn rt' pt ls bl st := by
    unfold FnIn at hn hf
    rw [hn] at hf
    exact Option.some.inj hf
  have e2 : rt = rt' := by
    have := congrArg (fun f : Function => f.locals.head?) (e.symm.trans e1)
    simp only [refFn, List.head?_cons, Option.some.injEq, Prod.mk.injEq, true_and] at this
    exact this
  subst e2
  exact ⟨h1, f, ls', bl', st', e, hn, H⟩

/-- **The clone of a value of a recursive type**, `kids x` its children in a `Vec`: `hnode` is one run of the body of its `clone`,
`Nc`, given the clone of the `Vec`. -/
theorem cloneRec {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecCloneD.Names) (pt : Ty) (sz : Nat) (hb : VecCloneD.Body prog ns pt sz 8 sz 8) (hp : VecCloneD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    {rt at_ : Ty} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (hrt : VecCloneD.Vec_clone ns pt sz 8 sz 8 = refFn rt at_ ls bl st)
    (kids : α → List α)
    (hnode : ∀ x, RefCloneTo o prog gp fp vp ns.Vec_clone rt 24 8 (Rep.vec sz 8 rp) (kids x) →
      RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x) :
    (∀ x, KidsFit kids (fun n => CloneBytes (sz * n)) x → RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x) ∧
    ∀ xs : List α, CloneBytes (sz * xs.length) → (∀ x ∈ xs, KidsFit kids (fun n => CloneBytes (sz * n)) x) →
      RefCloneTo o prog gp fp vp ns.Vec_clone rt 24 8 (Rep.vec sz 8 rp) xs := by
  have hV : ∀ xs : List α, CloneBytes (sz * xs.length) →
      (∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x) →
      RefCloneTo o prog gp fp vp ns.Vec_clone rt 24 8 (Rep.vec sz 8 rp) xs := fun xs hn hcl => by
    obtain ⟨rt', h⟩ := vecCloneD_cloneTo o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 rp hg hty xs hn hcl
    exact h.retype (hrt ▸ hb.Vec_clone)
  have hN : ∀ x, KidsFit kids (fun n => CloneBytes (sz * n)) x →
      RefCloneTo o prog gp fp vp ns.ToVecInD.ConvertToVecD.Node_clone pt sz 8 rp x := fun x h => by
    induction h with
    | mk x hx _ ih => exact hnode x (hV (kids x) hx ih)
  exact ⟨hN, fun xs hn hx => hV xs hn fun x h => hN x (hx x h)⟩

end MiniRust.Library
