import Problems.AV0060.Problem
import Problems.AV0060.rust.Impl
import VGRustAdapterEntry
import MiniRustEntry
import MiniRustLean.Frontend.TypesElab
import MiniRustCore.Start.Program
import MiniRustTools.Speed.Engine
import AV0060.SegEntry
import AV0060.SegModLeaf
import AV0060.SegThenF
import AV0060.SegElseF
import AV0060.SegModel

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Entry Problems.AV0060 Problems.AV0060.rust

minirust_program program from "program.json"
minirust_types types from "types.json"

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := []

minirust_generic_library_in program from "program.json" fn 3 is ModF

theorem segTypes : SegTypes types where
  node := ⟨_, rfl, rfl, rfl⟩
  opt := ⟨_, rfl, rfl, rfl, rfl⟩
  box := ⟨_, rfl, rfl⟩
  i64 := ⟨_, rfl, rfl⟩

theorem entryFacts : EntryFacts program types.entry (ModF.translation_modify program.ModF_names) nTy segLts where
  wf := program.check_wf_eq
  gs := by decide +kernel
  ng := by decide +kernel
  abiS := by
    intro f hf rty hr
    have h1 : program.functions.get? program.start = some _ := rfl
    rw [h1] at hf; cases hf
    cases hr; decide +kernel
  start := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  entryFn := rfl
  ret := rfl
  args := rfl
  argTys := by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨rfl, rfl, rfl⟩
  nd := by decide
  loc := by
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨40, 8, rfl, rfl⟩, ⟨40, 8, rfl, rfl⟩, ⟨8, 8, rfl, rfl⟩, ⟨8, 8, rfl, rfl⟩⟩
  abi := by
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fits_of_admitsN {c : VG.Rust.Checks} (hc : c.ints = true) : ∀ t : ST,
    VG.Rust.Layout.admitsList c (some node) [.int .i64, .int .i64, .int .i64, .option (.box .self), .option (.box .self)]
      (match Node.toV t.toNode with | .ctor _ vs => vs | _ => []) = true → t.Fits
  | .leaf v lo hi, h => by
    simp only [ST.toNode, Node.toV, Node.optToV, VG.Rust.Layout.admitsList, VG.Rust.Layout.admits, hc, VG.Rust.IntTy.range, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ := h
    replace h1 := of_decide_eq_true h1; replace h2 := of_decide_eq_true h2; replace h3 := of_decide_eq_true h3
    replace h1' := of_decide_eq_true h1'; replace h2' := of_decide_eq_true h2'; replace h3' := of_decide_eq_true h3'
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | .node v lo hi l r, h => by
    have hl := fits_of_admitsN hc l
    have hr := fits_of_admitsN hc r
    simp only [ST.toNode, Node.toV, Node.optToV, VG.Rust.Layout.admitsList, VG.Rust.Layout.admits, hc, VG.Rust.IntTy.range, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4, h5⟩ := h
    replace h1 := of_decide_eq_true h1; replace h2 := of_decide_eq_true h2; replace h3 := of_decide_eq_true h3
    replace h1' := of_decide_eq_true h1'; replace h2' := of_decide_eq_true h2'; replace h3' := of_decide_eq_true h3'
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hl ?_, hr ?_⟩
    · generalize l.toNode = n at h4 ⊢
      obtain ⟨a, b, d, e, f⟩ := n
      simpa only [Node.toV, VG.Rust.Layout.admits, VG.Rust.Layout.ctorFields?, node, List.map_cons, List.map_nil] using h4
    · generalize r.toNode = n at h5 ⊢
      obtain ⟨a, b, d, e, f⟩ := n
      simpa only [Node.toV, VG.Rust.Layout.admits, VG.Rust.Layout.ctorFields?, node, List.map_cons, List.map_nil] using h5

theorem node_fits {t : ST} {i x : Int} (hadm : impl.Admits (t.toNode, i, x)) : t.Fits := by
  have hmem : (0, (⟨node, .value⟩ : VG.Rust.Param), VG.Param.of "node" Node) ∈
      (List.range impl.binding.binding.params.length).zip (impl.binding.binding.params.zip impl.binding.sig.params) := .head _
  have h := hadm.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, List.mem_append_left _ (List.mem_singleton_self _)⟩))
  have h' : (some (VG.Rust.Layout.admits { shapes := false } none node (Node.toV t.toNode))) = some true := h
  refine fits_of_admitsN (c := { shapes := false }) rfl t ?_
  generalize t.toNode = n at h' ⊢
  obtain ⟨a, b, d, e, f⟩ := n
  simpa only [Node.toV, VG.Rust.Layout.admits, node, List.map_cons, List.map_nil, Option.some.injEq] using h'

theorem mod_all (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (i x : Int) (gi : I64 i) (gx : I64 x) (hb : ModF.Body program program.ModF_names) (hp : ModF.Ptrs fp program.ModF_names)
    (ag : Int) (kg : Nat) (hg : List.lookup program.ModF_names.NodeF.BoxNew.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < U64_MOD) : ∀ t : ST, t.Fits → ModSpec o program gp fp vp program.ModF_names i x t
  | .leaf v lo hi, ht => mod_leaf o program gp fp vp _ hb hp i x v lo hi gx gi ht
  | .node v lo hi l r, ht => by
    by_cases h : i < l.hi
    · exact then1.2 (then2.2 (then3.2 (then4.2 (then5.2 then6)))) o program gp fp vp _ hb hp i x v lo hi l r gx gi ht ag kg hg hag hag'
        (mod_all o gp fp vp i x gi gx hb hp ag kg hg hag hag' l ht.2.2.2.1) h
    · exact else1.2 (else2.2 (else3.2 (else4.2 (else5.2 else6)))) o program gp fp vp _ hb hp i x v lo hi l r gx gi ht ag kg hg hag hag'
        (mod_all o gp fp vp i x gi gx hb hp ag kg hg hag hag' r ht.2.2.2.2) h

/-- The translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  intro a hpre hadm
  obtain ⟨n, i, x⟩ := a
  obtain ⟨t, rfl, hseg⟩ := ST.ofNode n hpre.2.1
  have gi : I64 i := by
    have := VG.Rust.fits_of_admits impl _ hadm (k := 1) (t := .i64) (n := i) rfl rfl rfl rfl
    obtain ⟨h1, h2⟩ := this
    simp only [VG.Rust.IntTy.range] at h1 h2
    exact ⟨by omega, by omega⟩
  have gx : I64 x := by
    have := VG.Rust.fits_of_admits impl _ hadm (k := 2) (t := .i64) (n := x) rfl rfl rfl rfl
    obtain ⟨h1, h2⟩ := this
    simp only [VG.Rust.IntTy.range] at h1 h2
    exact ⟨by omega, by omega⟩
  have hf : t.Fits := node_fits hadm
  obtain ⟨p, henc⟩ := encN segTypes hf none
  have hsetup : VG.Rust.SharedSetup impl (t.toNode, i, x) (segArgs types t i x p henc) (ModF.translation_modify program.ModF_names) nTy segLts _ .returned :=
    VG.Rust.EntrySetup.shared
      { facts := entryFacts
        args_len := rfl
        tys_len := rfl
        es_len := rfl
        args_match := by
          intro k p' v e ty h1 h2 h3 h4
          match k with
          | 0 => cases h1; cases h2; cases h3; cases h4; exact VG.Rust.valueArg_matches rfl rfl (by omega) henc
          | 1 => cases h1; cases h2; cases h3; cases h4; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
          | 2 => cases h1; cases h2; cases h3; cases h4; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
          | k + 3 => cases h1
        locals := .cons (VG.Rust.ownedArg_localOk (al := 8) rfl) (.cons (.inl ⟨_, _, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 i (fits_i64 gi)⟩)
          (.cons (.inl ⟨_, _, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 x (fits_i64 gx)⟩) .nil))
        fits := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨VG.Rust.ownedArg_fits, trivial, trivial⟩
        size := by show 0 ≤ _; omega
        delivery := rfl
        ret_info := rfl
        ret_ty := rfl }
  refine VG.Rust.total_of_summary_owned impl _ _ hsetup (al := 8) rfl (n := 5) (by simp only [VG.Rust.depthC]; omega) ?_
  refine entry_summary segTypes hf gi gx henc ?_ _ ?_ _
  · intro o gp fp vp pre hfn hgl
    obtain ⟨ag, kg, hg, -, hag⟩ := hgl (program.ModF_names.NodeF.BoxNew.BoxNewUninit.g0, _) (.head _)
    have h1 := hag.1
    have h2 : ag + 0 < U64_MOD := (AddrFit.bounds hag).2.2
    exact mod_all o gp fp vp i x gi gx program.ModF_body (ModF.ptrs_of_fns program.ModF_body hfn) ag kg hg h1 (by omega) t hf
  · refine ⟨(t.mod i x).toNode, _, Node.ofV_toV _, problem.args.ofVals_toVals (t.toNode, i, x), fun k p h1 h2 h3 h4 => rfl, ST.mod_post hpre hseg⟩

#print axioms MiniRust.VGTest.AV0060.correct
