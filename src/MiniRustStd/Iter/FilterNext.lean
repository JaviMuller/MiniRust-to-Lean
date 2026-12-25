import MiniRustTools.Types.Literals
import MiniRustStd.Iter.FilterFold
import MiniRustStd.Slice.SizeHint

/-!
# `s.iter().copied().filter(p)`: `next` and `size_hint`

`filterTryFold_found`, `filterTryFold_none`: the search from the call of `try_fold`. `filterNext_found`, `filterNext_none`: `next`, as `NextTo`: the next element for which
the predicate says yes, or `None`. `filterSizeHint`: at least 0 and at most the elements that are left.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple
open scoped MiniRust.Library.Rules.Starts

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))

section
variable (ns : FilterTryFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterTryFold.Body prog ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterTryFold.Ptrs fp ns)
    (pre : List Allocation) (k ks : Nat) (a e : Int) (eb : Bytes) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (sl sr : Bytes) (sa : Int)
    (als : Nat) (kks : AllocationKind) (r : Nat) (raddr : Int) (us ws : List Int)
    (hus : ∀ v ∈ us, I64 v ∧ RefPredTo o prog gp fp vp ns.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre false)
    (hA : FilterAt pre k ks eb es ea kx ax (sl.length + 8 * (us.length + ws.length) + sr.length) sa r raddr)
    (ha : a = sa + sl.length) (he : e = a + 8 * ((us.length : Int) + ws.length)) (hal : a % 8 = 0)
    (P0 : List Allocation) (h0 : FilterMem pre P0 k ks a e eb kx ax ab kd sl (i64sBytes (us ++ ws)) sr sa als kks r raddr)
    (x0 x1 x2 x3 : Int) (l0 : LocalAddr x0 8 16) (l1 : LocalAddr x1 8 8) (l2 : LocalAddr x2 1 0) (l3 : LocalAddr x3 8 8) (acc : List Access) (c : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
include hb hp hus hA ha he hal h0 l0 l1 l2 l3

/-- **The search finds the element `v`** behind the elements `us`, for which the predicate says no. -/
theorem filterTryFold_found (v : Int) (vs : List Int) (hws : ws = v :: vs) (hv : I64 v)
    (hc : RefPredTo o prog gp fp vp ns.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre true) :
    Reaches o (CallExit prog gp fp vp (P0.set kx (filterCell ks (a + 8 * us.length + 8) e eb ax ab kd)) r raddr 8 (someI64 v).toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P0 ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩,
          ⟨(ptrBytes kx (ax + 16)).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) 17 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, callFrame3, minirust_depth]) ?_
  refine filterFold_enter o prog gp fp vp ns es ea fl hb hp pre k ks e eb kx ax ab kd sa r raddr _ hA P0 h0.len a h0.cell x0 x1 x2 x3 l0 l1 l2 l3 acc c cf callers nb ub out _ ?_
  intro a6 a9 a18 a20 a23 a25 a27 a4 a5 d9 d18 acc c hL h9 h18
  refine filterFold_pass o prog gp fp vp ns es ea fl hb hp pre k ks e eb kx ax ab kd sr sa als kks r raddr _ hA x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hL cf callers nb ub out ws _ us
    P0 a sl d9 d18 [] acc c hus rfl ha he hal h0 h9 h18 (by simp) ?_
  subst hws
  intro P1 d9 d18 junk acc c hP1 hM h9 h18 hj
  have hl := i64sBytes_length us
  have hP : P1.set kx (filterCell ks (a + 8 * us.length + 8) e eb ax ab kd) = P0.set kx (filterCell ks (a + 8 * us.length + 8) e eb ax ab kd) := by
    rw [hP1]; split
    · rfl
    · rw [List.set_set]
  have h1 := hM.move hA.hkx hA.hkxl hA.hks hA.hrx (a + 8 * us.length + 8)
  rw [hP] at h1
  rw [i64sBytes_cons] at hM h1
  exact filterFold_hit o prog gp fp vp ns es ea fl hb hp pre P1 _ k ks (a + 8 * us.length) e eb kx ax ab kd (sl ++ i64sBytes us) (i64sBytes vs) sr sa als kks r raddr vs.length v hv
    (by have := hA; rwa [List.length_append, hl, show sl.length + 8 * us.length + 8 * (vs.length + 1) = sl.length + 8 * (us.length + (vs.length + 1)) by omega])
    (i64sBytes_length vs) (by rw [ha, List.length_append, hl]; push_cast; omega) (by rw [he, List.length_cons]; push_cast; omega) (by omega) hM h1 hP
    x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hL d9 d18 h9 h18 junk hj acc c cf callers nb ub out hc

/-- **The search finds nothing**: the predicate says no for all the elements. -/
theorem filterTryFold_none (hws : ws = []) (he0 : 0 < e) (he1 : e < U64_MOD) :
    Reaches o (CallExit prog gp fp vp (P0.set kx (filterCell ks e e eb ax ab kd)) r raddr 8 noneI64.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P0 ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩,
          ⟨(ptrBytes kx (ax + 16)).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) 17 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, callFrame3, minirust_depth]) ?_
  refine filterFold_enter o prog gp fp vp ns es ea fl hb hp pre k ks e eb kx ax ab kd sa r raddr _ hA P0 h0.len a h0.cell x0 x1 x2 x3 l0 l1 l2 l3 acc c cf callers nb ub out _ ?_
  intro a6 a9 a18 a20 a23 a25 a27 a4 a5 d9 d18 acc c hL h9 h18
  refine filterFold_pass o prog gp fp vp ns es ea fl hb hp pre k ks e eb kx ax ab kd sr sa als kks r raddr _ hA x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hL cf callers nb ub out ws _ us
    P0 a sl d9 d18 [] acc c hus rfl ha he hal h0 h9 h18 (by simp) ?_
  subst hws
  intro P1 d9 d18 junk acc c hP1 hM h9 h18 hj
  have hae : a + 8 * (us.length : Int) = e := by rw [he]; simp
  rw [hae] at hM hP1
  have hP : P1 = P0.set kx (filterCell ks e e eb ax ab kd) := by
    rw [hP1]; split
    · next h =>
      subst h
      have hc := h0.cell
      rw [show a = e by simpa using hae] at hc
      exact (List.set_of_getElem?_eq hc).symm
    · rfl
  rw [← hP]
  exact filterFold_end o prog gp fp vp ns es ea fl hb hp pre k ks e eb kx ax ab kd sr sa als kks r raddr _ hA P1 _ he0 he1 hM x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hL d9 d18 h9 h18
    junk hj acc c cf callers nb ub out
end

section
variable (ns : FilterNext.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterNext.Body prog ns fl es ea (16 + es) 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterNext.Ptrs fp ns)
    (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : 16 + es ≤ I64_MAX)
    (pre : List Allocation) (ks : Nat) (a e : Int) (eb : Bytes) (heb : eb.length = es) (sl sr : Bytes) (sa : Int) (als : Nat) (kks : AllocationKind) (us ws : List Int)
    (hus : ∀ v ∈ us, I64 v ∧ RefPredTo o prog gp fp vp ns.FilterTryFold.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre false)
    (hS : pre[ks]? = some ⟨(sl ++ (i64sBytes (us ++ ws) ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (hsa : LocalAddr sa 1 (sl.length + 8 * (us.length + ws.length) + sr.length)) (htot : sl.length + 8 * (us.length + ws.length) + sr.length ≤ I64_MAX)
    (ha : a = sa + sl.length) (he : e = a + 8 * ((us.length : Int) + ws.length)) (hal : a % 8 = 0)
include hb hp hea hesa hes heb hus hS hsa htot ha he hal

/-- **`next` returns the element `v`**, the first one for which the predicate says yes; the iterator is behind it. -/
theorem filterNext_found (v : Int) (vs : List Int) (hws : ws = v :: vs) (hv : I64 v)
    (hc : RefPredTo o prog gp fp vp ns.FilterTryFold.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre true) :
    NextTo o prog gp fp vp ns.Filter_next (16 + es) 8 optI64V (ptrBytes ks a ++ (ptrBytes ks e ++ eb)) pre (someI64 v)
      (ptrBytes ks (a + 8 * us.length + 8) ++ (ptrBytes ks e ++ eb)) := by
  minirust_open hb hp
  refine ⟨by simp [ptrBytes], ⟨_, by constructor <;> assumption⟩, FilterNext.Filter_next ns fl es ea (16 + es) 8 (.Int ⟨.Signed, 8⟩) 8, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd hk hrl0 hslot hr h0 h1 hkl hkr hX hae hax
  have hple : pre.length ≤ (pre ++ L).length := by simp only [List.length_append]; omega
  have hSt : Starts pre (pre ++ L) := (Starts.refl pre).append (Nat.le_refl _) L
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  replace hS := (hSt ks hksl).trans hS
  generalize pre ++ L = A at *
  subst hk
  have hkel : ke < A.length := (List.getElem?_eq_some_iff.mp hX).1
  have hlib : (ptrBytes ks a ++ (ptrBytes ks e ++ eb)).length = 16 + es := by simp only [List.length_append, ptrBytes, u64Bytes, List.length_map, List.length_cons, List.length_nil, heb]; omega
  rw [hlib] at hax
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  obtain ⟨hsa0, hsa1, hsa2⟩ := id hsa
  have hr : LocalAddr raddr 8 16 := hr
  have h0 : LocalAddr x0 8 16 := h0
  have HT := fun (M : List Allocation) (k' r' : Nat) (raddr' y0 y1 y2 y3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (g1 : (A ++ M).length = k') (g2 : A.length ≤ r') (g3 : RetSlot (A ++ M) r' raddr' 16 8) (g4 : LocalAddr raddr' 8 16)
      (g5 : LocalAddr y0 8 16) (g6 : LocalAddr y1 8 8) (g7 : LocalAddr y2 1 0) (g8 : LocalAddr y3 8 8) =>
    filterTryFold_found o prog gp fp vp ns.FilterTryFold es ea fl h_FilterTryFold p_FilterTryFold pre k' ks a e eb ke ae ab kd sl sr sa als kks r' raddr' us ws hus
      ⟨hksl, hkl, by rw [← g1, List.length_append]; omega, by omega, by omega, heb, hae, hax, hea, hesa, hes, hsa, htot, g4⟩ ha he hal (A ++ M)
      ⟨hSt.append hple M, g1, by rw [List.getElem?_append_left hkel]; exact hX, by rw [List.getElem?_append_left (by omega)]; exact hS, g3⟩ y0 y1 y2 y3 g5 g6 g7 g8 acc c cf callers nb ub out v vs hws hv hc
  simp only [List.set_append_left _ _ hkel] at HT
  clear hus hS hSt
  have hBl : (A.set ke (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd)).length = A.length := List.length_set
  have hBr : RetSlot (A.set ke (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd)) r raddr 16 8 := by unfold RetSlot at hslot ⊢; rw [List.getElem?_set_ne hkr]; exact hslot
  have hBx : (A.set ke (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd))[ke]? = some (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd) := List.getElem?_set_self hkel
  change Reaches o (CallExit prog gp fp vp (A.set ke (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd)) r raddr 8 _ cf callers nb out) _ _
  generalize A.set ke (filterCell ks (a + 8 * us.length + 8) e eb ae ab kd) = B at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hBr.elim16
  obtain ⟨g0', g1', g2', g3', g4', g5', g6', g7', g8', g9', g10', g11', g12', g13', g14', g15', hrlA, hRA, hRA'⟩ := hslot.elim16
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have hxe : (ae + 16) % ea = 0 := by
    rcases hea with rfl | rfl | rfl | rfl <;> omega
  subst heb
  simp only [filterCell, ptrBytes, List.cons_append, List.nil_append, List.append_assoc] at hX hBx
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [FilterTryFold.Iter_try_fold]
  minirust_call2 HT entering 4
  clear HT
  simp only [soloMachine, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc, ← hBl] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
  on_goal 2 =>
    (try simp only [soloMachine, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
  on_goal 1 => minirust_junk_parts

/-- **`next` returns `None`**: the predicate says no for all the elements left. -/
theorem filterNext_none (hws : ws = []) :
    NextTo o prog gp fp vp ns.Filter_next (16 + es) 8 optI64V (ptrBytes ks a ++ (ptrBytes ks e ++ eb)) pre noneI64
      (ptrBytes ks e ++ (ptrBytes ks e ++ eb)) := by
  minirust_open hb hp
  refine ⟨by simp [ptrBytes], ⟨_, by constructor <;> assumption⟩, FilterNext.Filter_next ns fl es ea (16 + es) 8 (.Int ⟨.Signed, 8⟩) 8, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out ke ae ab kd hk hrl0 hslot hr h0 h1 hkl hkr hX hae hax
  have hple : pre.length ≤ (pre ++ L).length := by simp only [List.length_append]; omega
  have hSt : Starts pre (pre ++ L) := (Starts.refl pre).append (Nat.le_refl _) L
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  replace hS := (hSt ks hksl).trans hS
  generalize pre ++ L = A at *
  subst hk
  have hkel : ke < A.length := (List.getElem?_eq_some_iff.mp hX).1
  have hlib : (ptrBytes ks a ++ (ptrBytes ks e ++ eb)).length = 16 + es := by simp only [List.length_append, ptrBytes, u64Bytes, List.length_map, List.length_cons, List.length_nil, heb]; omega
  rw [hlib] at hax
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  obtain ⟨hsa0, hsa1, hsa2⟩ := id hsa
  have hr : LocalAddr raddr 8 16 := hr
  have h0 : LocalAddr x0 8 16 := h0
  have he0 : 0 < e := by omega
  have he1 : e < U64_MOD := by omega
  have HT := fun (M : List Allocation) (k' r' : Nat) (raddr' y0 y1 y2 y3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (g1 : (A ++ M).length = k') (g2 : A.length ≤ r') (g3 : RetSlot (A ++ M) r' raddr' 16 8) (g4 : LocalAddr raddr' 8 16)
      (g5 : LocalAddr y0 8 16) (g6 : LocalAddr y1 8 8) (g7 : LocalAddr y2 1 0) (g8 : LocalAddr y3 8 8) =>
    filterTryFold_none o prog gp fp vp ns.FilterTryFold es ea fl h_FilterTryFold p_FilterTryFold pre k' ks a e eb ke ae ab kd sl sr sa als kks r' raddr' us ws hus
      ⟨hksl, hkl, by rw [← g1, List.length_append]; omega, by omega, by omega, heb, hae, hax, hea, hesa, hes, hsa, htot, g4⟩ ha he hal (A ++ M)
      ⟨hSt.append hple M, g1, by rw [List.getElem?_append_left hkel]; exact hX, by rw [List.getElem?_append_left (by omega)]; exact hS, g3⟩ y0 y1 y2 y3 g5 g6 g7 g8 acc c cf callers nb ub out hws he0 he1
  simp only [List.set_append_left _ _ hkel] at HT
  clear hus hS hSt
  have hBl : (A.set ke (filterCell ks (e) e eb ae ab kd)).length = A.length := List.length_set
  have hBr : RetSlot (A.set ke (filterCell ks (e) e eb ae ab kd)) r raddr 16 8 := by unfold RetSlot at hslot ⊢; rw [List.getElem?_set_ne hkr]; exact hslot
  have hBx : (A.set ke (filterCell ks (e) e eb ae ab kd))[ke]? = some (filterCell ks (e) e eb ae ab kd) := List.getElem?_set_self hkel
  change Reaches o (CallExit prog gp fp vp (A.set ke (filterCell ks (e) e eb ae ab kd)) r raddr 8 _ cf callers nb out) _ _
  generalize A.set ke (filterCell ks (e) e eb ae ab kd) = B at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hBr.elim16
  obtain ⟨g0', g1', g2', g3', g4', g5', g6', g7', g8', g9', g10', g11', g12', g13', g14', g15', hrlA, hRA, hRA'⟩ := hslot.elim16
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have hxe : (ae + 16) % ea = 0 := by
    rcases hea with rfl | rfl | rfl | rfl <;> omega
  subst heb
  simp only [filterCell, ptrBytes, List.cons_append, List.nil_append, List.append_assoc] at hX hBx
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [FilterTryFold.Iter_try_fold]
  minirust_call2 HT entering 4
  clear HT
  simp only [soloMachine, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc, ← hBl] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
  on_goal 2 =>
    (try simp only [soloMachine, someI64, noneI64, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
  on_goal 1 => minirust_junk_parts
end

/-- **`size_hint`** of the filter with `n` elements left: at least 0, at most `n`. -/
theorem filterSizeHint (ns : FilterSizeHint.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterSizeHint.Body prog ns fl es ea (16 + es) 8) (hp : FilterSizeHint.Ptrs fp ns)
    (hes : 16 + es ≤ I64_MAX) (pre : List Allocation) (n ks : Nat) (a : Int) (eb : Bytes) (heb : eb.length = es) (hq : SliceRef 8 8 pre n (some (ks, a))) :
    RefCallIn o prog gp fp vp ns.Filter_size_hint (16 + es) 8 hintV (ptrBytes ks a ++ (ptrBytes ks (a + 8 * n) ++ eb)) pre (hintRange 0 n) := by
  have hS := sliceSizeHint o prog gp fp vp ns.SliceSizeHint 8 8 hb.SliceSizeHint hp.SliceSizeHint (by omega) (by omega) (.inr (.inr (.inr rfl))) n (some (ks, a)) pre hq
  obtain ⟨⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HS⟩ := hS
  simp only [FnIn, FnAt, Map.get?] at hpf hnf
  refine ⟨hp.Filter_size_hint, FilterSizeHint.Filter_size_hint ns fl es ea (16 + es) 8, _, _, _, rfl, hb.Filter_size_hint, ?_⟩
  have hCf := hb.Copied_size_hint
  obtain ⟨pc, hCp⟩ := hp.Copied_size_hint
  simp only [FnIn, FnAt, Map.get?] at hCf hCp
  clear hb hp
  intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
  have hrk := hrl.2
  obtain ⟨hX, hdl, hax⟩ := hX
  have hl16 : (ptrBytes ks a ++ ptrBytes ks (a + 8 * n)).length = 16 := by simp [ptrBytes, u64Bytes]
  have hlib : (ptrBytes ks a ++ (ptrBytes ks (a + 8 * n) ++ eb)).length = 16 + es := by rw [← List.append_assoc, List.length_append, hl16, heb]
  rw [hlib] at hax
  replace HS := HS L kx ax ab kd dl (eb ++ dr) hkl
    ⟨by rw [hX]; simp only [vecPtr, vecPtrAt, Nat.cast_ofNat, List.append_assoc], hdl, by
      obtain ⟨q1, q2, q3⟩ := hax
      refine ⟨by omega, q2, ?_⟩
      simp only [vecPtr, vecPtrAt, List.length_append] at hl16 ⊢
      simp only [Nat.cast_ofNat] at hl16 ⊢
      omega⟩
  have hrl' := hrl.1
  replace hX := getElem?_append_of_some (l₂ := L2) hX
  replace HS := HS.append L2
  have hple : pre.length ≤ (pre ++ L ++ L2).length := by simp only [List.length_append]; omega
  have hnb : 8 * n ≤ I64_MAX := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := hq
    exact h
  have hn64 : n < U64_MOD := by omega
  clear hq
  generalize pre ++ L ++ L2 = A at *
  subst hk
  dsimp only [hintV] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl2, hR, hR'⟩ := RetSlot.elim24 hslot
  have hkxl : kx < A.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  subst heb
  replace HS := fun L k r raddr x0 x1 acc cf callers nb ub c out g1 (g2 : pre.length ≤ r) (g2' : kx ≠ r) => HS L k r raddr x0 x1 acc cf callers nb ub c out g1 ⟨g2, g2'⟩
  simp only [ptrBytes, List.cons_append, List.nil_append, List.append_assoc] at hX
  simp only [ptrBytes, List.cons_append, List.nil_append] at HS
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 HS entering 2
  simp only [soloMachine, hintBytes, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
  on_goal 2 =>
    (try simp only [soloMachine, hintRange, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
  on_goal 1 => minirust_junk_parts

end

end MiniRust.Library
