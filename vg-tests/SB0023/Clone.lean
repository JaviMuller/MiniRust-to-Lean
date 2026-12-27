import SB0023.CloneNode
import SB0023.Model
import MiniRustStd.Vec.CloneRec

/-!
# SB-0023: the clone of a whole tree and of a forest

`treeClone_node` with `Vec::<Tree>::clone` (`MiniRustStd/Vec/CloneD.lean`), tied by `cloneRec` (`MiniRustStd/Vec/CloneRec.lean`).
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **The tree fits**: no node has more children than `Vec::clone` may copy. -/
abbrev Tr.Fits : Tr → Prop := KidsFit Tr.kids fun n => CloneBytes (40 * n)

/-- **`<Tree as Clone>::clone` and `<Vec<Tree> as Clone>::clone`**: a new representation of the same tree or forest, in new
allocations; the caller's memory does not change. -/
theorem forest_clones (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : TreeClone.Names) (hb : TreeClone.Body prog ns) (hp : TreeClone.Ptrs fp ns)
    (nC : VecCloneD.Names) (bC : VecCloneD.Body prog nC treeTy 40 8 40 8) (pC : VecCloneD.Ptrs fp nC)
    (eN : nC.ToVecInD.ConvertToVecD.Node_clone = ns.Tree_clone) (eV : nC.Vec_clone = ns.Vec_clone)
    (nU : ScalarClone.Names) (bU : ScalarClone.Body prog nU u64Ty 8) (pU : ScalarClone.Ptrs fp nU) (eU : nU.impls_clone = ns.impls_clone)
    (nI : ScalarClone.Names) (bI : ScalarClone.Body prog nI i64Ty 8) (pI : ScalarClone.Ptrs fp nI) (eI : nI.impls_clone = ns.impls_clone_124) :
    (∀ t : Tr, t.Fits → RefCloneTo o prog gp fp vp ns.Tree_clone treeTy 40 8 trR t) ∧
    ∀ ts : List Tr, CloneBytes (40 * ts.length) → (∀ t ∈ ts, t.Fits) → RefCloneTo o prog gp fp vp ns.Vec_clone vecTy 24 8 forestR ts := by
  have h8 : ElemAlign 8 := .inr (.inr (.inr rfl))
  have h := cloneRec o prog gp fp vp nC treeTy 40 bC pC rfl (by decide) (by decide) (by decide) trR trR_good trR_typed
    (rt := vecTy) (at_ := sharedRefTy 24 8) rfl Tr.kids (by
      rintro ⟨r, x, ts⟩ hts
      rw [eV] at hts
      rw [eN]
      refine treeClone_node o prog gp fp vp ns hb hp r x ts (fun hr => ?_) (fun hx => ?_) hts
      · rw [← eU]
        exact scalarClone_refCall o prog gp fp vp nU u64Ty 8 bU pU (by decide) (by decide) h8 rfl _ _ (by simp [u64Bytes])
          (TypedBytes.int (Entry.encodeInt_u64 (by omega) hr) (by decide))
      · rw [← eI]
        exact scalarClone_refCall o prog gp fp vp nI i64Ty 8 bI pI (by decide) (by decide) h8 rfl _ _ (i64Bytes_length x)
          (TypedBytes.int (encodeInt_i64 hx) (by decide)))
  rwa [eN, eV] at h

mutual
/-- A tree of at most `2^47` nodes (the size restriction of the VerificationGym statement) fits. -/
theorem Tr.fits_of_nodes : ∀ t : Tr, t.nodes ≤ 2 ^ 47 → t.Fits
  | .node r x ts, h => by
    simp only [Tr.nodes] at h
    have hl := Tr.length_le_nodesL ts
    exact KidsFit.mk (Tr.node r x ts) (by simp only [Tr.kids, CloneBytes]; omega) (Tr.fitsL_of_nodes ts (by omega))
theorem Tr.fitsL_of_nodes : ∀ ts : List Tr, Tr.nodesL ts ≤ 2 ^ 47 → ∀ t ∈ ts, t.Fits
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Tr.nodesL] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨Tr.fits_of_nodes t (by omega), Tr.fitsL_of_nodes ts (by omega)⟩
end

end MiniRust.VGTest.SB0023
