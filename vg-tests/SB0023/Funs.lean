import SB0023.Del
import SB0023.InsGe
import SB0023.InsLt
import SB0023.InsNil
import SB0023.Lib
import SB0023.Link
import SB0023.MerEq
import SB0023.MerGt
import SB0023.MerLt
import SB0023.MinGt
import SB0023.MinLe
import SB0023.MinOne
import SB0023.Rev

/-!
# SB-0023: the program's functions

The cases of `ins_tree`, `merge` and `get_min_rest` put together by induction, for forests of at most `NODES` nodes, up to `del_min`.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library_in program from "program.json" fn 19 is Link
minirust_generic_library_in program from "program.json" fn 20 is Ins
minirust_generic_library_in program from "program.json" fn 7 is Rev
minirust_generic_library_in program from "program.json" fn 8 is Mer
minirust_generic_library_in program from "program.json" fn 5 is Min
minirust_generic_library_in program from "program.json" fn 3 is Del

section
variable {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
  {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
include hfn

theorem fun_link (a b : Tr) (ha : Rk a) (hn : a.nodes + b.nodes ≤ NODES) :
    Takes2 o program gp fp vp ⟨19⟩ treeTy treeTy treeTy 40 40 40 (treeV a) (treeV b) (fun bs es => es = [(treeV (link a b), bs)]) :=
  (link_takes program.Link_body (Link.ptrs_of_fns program.Link_body hfn) (lib_insert hfn) a b ha hn).takes
    (Link.ptrs_of_fns program.Link_body hfn).translation_link program.Link_body.translation_link rfl

theorem fun_rev (xs ys : List Tr) (hn : xs.length + ys.length ≤ NODES) :
    Takes2 o program gp fp vp ⟨7⟩ vecTy vecTy vecTy 24 24 24 (forestV xs) (forestV ys) (fun bs es => es = [(forestV (itrev xs ys), bs)]) :=
  (rev_takes program.Rev_body (Rev.ptrs_of_fns program.Rev_body hfn) (lib_is_empty hfn) (lib_remove hfn) (lib_insert hfn) (lib_drop hfn []) xs ys hn).takes
    (Rev.ptrs_of_fns program.Rev_body hfn).translation_itrev program.Rev_body.translation_itrev rfl

/-- The empty global behind the layout in `Box::new_uninit`. -/
abbrev G0At (gp : Map GlobalName (ThinPointer BasicProvenance)) : Prop :=
  ∃ (ag : Int) (kg : Nat), List.lookup program.BoxNewUninitT_names.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < U64_MOD

theorem ins_takes (hg : G0At gp) : ∀ (ts : List Tr) (t : Tr), Rk t → t.nodes + Tr.nodesL ts ≤ NODES → InsTakes o program gp fp vp program.Ins_names t ts
  | [], t, _, _ => by
    obtain ⟨ag, kg, g1, g2, g3⟩ := hg
    exact ins_nil program.Ins_body (Ins.ptrs_of_fns program.Ins_body hfn) (lib_is_empty hfn) program.BoxNewUninitT_body
      (BoxNewUninitT.ptrs_of_fns program.BoxNewUninitT_body hfn) rfl g1 g2 g3 program.BoxIntoVecD_body (BoxIntoVecD.ptrs_of_fns program.BoxIntoVecD_body hfn) rfl
      (lib_drop hfn []) t
  | u :: ts, t, hk, hn => by
    by_cases hlt : t.rank < u.rank
    · exact ins_lt program.Ins_body (Ins.ptrs_of_fns program.Ins_body hfn) (lib_is_empty hfn) (lib_remove hfn) (lib_insert hfn) t u ts hn hlt
    · simp only [Tr.nodesL] at hn
      exact ins_ge program.Ins_body (Ins.ptrs_of_fns program.Ins_body hfn) (lib_is_empty hfn) (lib_remove hfn) t u ts (fun_link hfn t u hk (by omega)) hlt
        (ins_takes hg ts (link t u) hk.link (by rw [link_nodes]; omega))

theorem fun_ins (hg : G0At gp) (t : Tr) (ts : List Tr) (hk : Rk t) (hn : t.nodes + Tr.nodesL ts ≤ NODES) :
    Takes2 o program gp fp vp ⟨20⟩ vecTy treeTy vecTy 24 40 24 (treeV t) (forestV ts) (fun bs es => es = [(forestV (insTree t ts), bs)]) :=
  (ins_takes hfn hg ts t hk hn).takes (Ins.ptrs_of_fns program.Ins_body hfn).translation_ins_tree program.Ins_body.translation_ins_tree rfl

theorem mer_takes (hg : G0At gp) (ts us : List Tr) (ht : ∀ t ∈ ts, Rk t) (hu : ∀ t ∈ us, Rk t) (hn : Tr.nodesL ts + Tr.nodesL us ≤ NODES) :
    MerTakes o program gp fp vp program.Mer_names ts us := by
  have hb := program.Mer_body
  have hp := Mer.ptrs_of_fns program.Mer_body hfn
  match ts, us with
  | ts, [] => exact mer_nil hb hp (lib_is_empty hfn) (lib_drop hfn []) ts
  | [], u :: us => exact nil_mer hb hp (lib_is_empty hfn) (lib_drop hfn []) u us
  | t :: ts, u :: us =>
    have e := merge_nodes
    have l := Tr.length_le_nodesL
    simp only [List.mem_cons, forall_eq_or_imp] at ht hu
    simp only [Tr.nodesL] at hn
    have h1 : ∀ x ∈ u :: us, Rk x := by simpa using hu
    have h2 : ∀ x ∈ t :: ts, Rk x := by simpa using ht
    rcases Nat.lt_trichotomy t.rank u.rank with hlt | heq | hgt
    · have e1 := e ts (u :: us); have l1 := l (merge ts (u :: us)); simp only [Tr.nodesL] at e1
      exact mer_lt hb hp (lib_is_empty hfn) (lib_index hfn) (lib_remove hfn) t ts u us (lib_insert hfn) (by omega) hlt
        (mer_takes hg ts (u :: us) ht.2 h1 (by simp only [Tr.nodesL]; omega))
    · have e1 := e ts us
      exact mer_eq hb hp (lib_is_empty hfn) (lib_index hfn) (lib_remove hfn) t ts u us (fun_link hfn t u ht.1 (by omega))
        (fun_ins hfn hg _ _ ht.1.link (by rw [link_nodes]; omega)) heq (mer_takes hg ts us ht.2 hu.2 (by omega))
    · have e1 := e (t :: ts) us; have l1 := l (merge (t :: ts) us); simp only [Tr.nodesL] at e1
      exact mer_gt hb hp (lib_is_empty hfn) (lib_index hfn) (lib_remove hfn) t ts u us (lib_insert hfn) (by omega) hgt
        (mer_takes hg (t :: ts) us h2 hu.2 (by simp only [Tr.nodesL]; omega))
termination_by ts.length + us.length

theorem fun_mer (hg : G0At gp) (ts us : List Tr) (ht : ∀ t ∈ ts, Rk t) (hu : ∀ t ∈ us, Rk t) (hn : Tr.nodesL ts + Tr.nodesL us ≤ NODES) :
    Takes2 o program gp fp vp ⟨8⟩ vecTy vecTy vecTy 24 24 24 (forestV ts) (forestV us) (fun bs es => es = [(forestV (merge ts us), bs)]) :=
  (mer_takes hfn hg ts us ht hu hn).takes (Mer.ptrs_of_fns program.Mer_body hfn).translation_merge program.Mer_body.translation_merge rfl

theorem min_takes : ∀ ts : List Tr, ts ≠ [] → Tr.nodesL ts ≤ NODES → MinTakes o program gp fp vp program.Min_names ts
  | [], h, _ => absurd rfl h
  | [t], _, _ => min_one program.Min_body (Min.ptrs_of_fns program.Min_body hfn) (lib_len hfn) (lib_remove hfn) program.VecNew_body
      (VecNew.ptrs_of_fns program.VecNew_body hfn) rfl (lib_drop hfn []) t
  | t :: u :: ts, _, hn => by
    have hb := program.Min_body
    have hp := Min.ptrs_of_fns program.Min_body hfn
    have h1 : Tr.nodesL (u :: ts) ≤ NODES := by rw [Tr.nodesL] at hn; omega
    have ih := min_takes (u :: ts) (by simp) h1
    have e := getMinRest_nodes (u :: ts) (by simp)
    have l1 := Tr.length_le_nodesL (getMinRest (u :: ts)).2
    have l2 := Tr.length_le_nodesL (u :: ts)
    rw [List.length_cons] at l2
    by_cases hle : t.root ≤ (getMinRest (u :: ts)).1.root
    · exact min_le hb hp (lib_len hfn) (lib_remove hfn) (lib_is_empty hfn) t u ts (lib_clone hfn h1) (lib_drop hfn _) (lib_drop_tree hfn _) (by omega) hle ih
    · exact min_gt hb hp (lib_len hfn) (lib_remove hfn) (lib_is_empty hfn) t u ts (lib_clone hfn h1) (lib_insert hfn) (by omega) (lib_drop hfn _) (by omega) hle ih

theorem fun_min (ts : List Tr) (h : ts ≠ []) (hn : Tr.nodesL ts ≤ NODES) : Takes1 o program gp fp vp ⟨5⟩ pairTy vecTy 64 24 (forestV ts)
    (fun bs es => es = [(pairV (getMinRest ts).1 (getMinRest ts).2, bs)]) :=
  (min_takes hfn ts h hn).takes (Min.ptrs_of_fns program.Min_body hfn).translation_get_min_rest program.Min_body.translation_get_min_rest rfl

/-- **`del_min`** on the forest `ts`, whose trees are binomial. -/
theorem fun_del (hg : G0At gp) (ts : List Tr) (h : ts ≠ []) (hn : Tr.nodesL ts ≤ NODES) (hk : ∀ t ∈ ts, Rk t) (hk' : ∀ t ∈ (getMinRest ts).1.kids, Rk t) :
    Takes1At o program gp fp vp (Del.translation_del_min program.Del_names) 12 24 24 (forestV ts) (fun bs es => es = [(forestV (delMin ts), bs)]) := by
  have e := getMinRest_nodes ts h
  have e2 := (getMinRest ts).1.nodes_kids
  have e3 := itrev_nodes (getMinRest ts).1.kids []
  have l := Tr.length_le_nodesL (getMinRest ts).1.kids
  simp only [Tr.nodesL] at e3
  refine del_takes program.Del_body (Del.ptrs_of_fns program.Del_body hfn) program.VecNew_body (VecNew.ptrs_of_fns program.VecNew_body hfn) rfl ts
    (fun_min hfn ts h hn) (fun_rev hfn _ _ (by simp only [List.length_nil]; omega)) (fun_mer hfn hg _ _ ?_ ?_ (by omega))
  · intro t ht
    rw [itrev_eq, List.append_nil, List.mem_reverse] at ht
    exact hk' t ht
  · exact fun t ht => hk t ((getMinRest_sub ts h).2.subset ht)
end

end MiniRust.VGTest.SB0023
