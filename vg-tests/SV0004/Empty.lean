import SV0004.Stage

/-! SV-0004: `insert_before` on an empty list. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **Into an empty list.** -/
theorem ins_empty {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names}
    {nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT} (lib : Lib prog fp ns nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT)
    (hb : Ins.Body prog ns) (hp : Ins.Ptrs fp ns) (G : RcGlue o prog gp fp vp links 48 ns.ptr_drop_in_place_26 ns.ptr_drop_in_place ns.ptr_drop_in_place_18)
    (hg : ∃ (ag : Int) (kg : Nat), List.lookup nN.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < 18446744073709551616)
    {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (f8 : FnIn prog ns.ptr_drop_in_place (glueFn ls bl st)) (q8 : ∃ p, FnAt fp ns.ptr_drop_in_place p)
    {kx kl : Nat} {ax al v : Int} {pre : List Allocation} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (hX : pre[kx]? = some (cursor kl al none ax)) (bx : LocalAddr ax 8 16)
    (hL : pre[kl]? = some (list none none al)) (bL : LocalAddr al 8 16) (hxl : kx ≠ kl) :
    InsTo o prog gp fp vp ns kx ax v pre (fun kh ah => (pre.set kl (list (some (kh, ah)) (some (kh, ah)) al)).set kx (cursor kl al (some (kh, ah)) ax)) 3 1 none none := by
  refine ⟨by simp, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hpr hr h0 h1 h2
  have hlx := List.lt_length_of_getElem?_some hX
  have hll := List.lt_length_of_getElem?_some hL
  have hrx : r ≠ kx := by omega
  have hrl' : r ≠ kl := by omega
  have e : ∀ x y : Allocation, (pre.set kl x).set kx y ++ L = ((pre ++ L).set kl x).set kx y := fun x y => by
    rw [List.set_append_left _ _ hll, List.set_append_left _ _ (by simpa using hlx)]
  simp only [e] at ⊢
  replace hX := getElem?_append_of_some (l₂ := L) hX
  replace hL := getElem?_append_of_some (l₂ := L) hL
  clear hpr hlx hll e
  generalize pre ++ L = m at *
  subst hk
  have hlx := List.lt_length_of_getElem?_some hX
  have hll := List.lt_length_of_getElem?_some hL
  -- the drops
  have dH := fun (M : List Allocation) (h1 : M[kl]? = some (list none none al)) => drop_none G f8 [] (optPtrBytes none) h1 rfl (box16 bL rfl)
  have dT := fun (M : List Allocation) (kh : Nat) (ah : Int) (h1 : M[kl]? = some (list (some (kh, ah)) none al)) => drop_none G f8 (ptrBytes kh ah) [] h1 (by rw [ptrBytes_length]) (box16 bL rfl)
  have dC := fun (M : List Allocation) (h1 : M[kx]? = some (cursor kl al none ax)) => drop_none G f8 (ptrBytes kl al) [] h1 (by rw [ptrBytes_length]) (box16 bx rfl)
  obtain ⟨bI, pI, eI, bC, pC, eC, bN, pN, eN, bK, pK, eK, bO, pO, eO, bU, pU, eU, bA, pA, eA, bV, pV, eV, bE, pE, eE, bW, pW, eW, bD, pD, eD, bM, pM, eM, bX, pX, eX, bY, pY, eY, bB, pB, eB, bF, pF, eF, bR, pR, eR, bZ, pZ, eZ, bH, pH, eH, bG, pG, eG, bT, pT, eT⟩ := lib
  have fI := bI.Option_is_none; have qI := pI.Option_is_none; rw [eI] at fI qI
  have fC := bC.RefCell_new; have qC := pC.RefCell_new; rw [eC] at fC qC
  have fN := bN.Rc_new; have qN := pN.Rc_new; rw [eN] at fN qN
  have fK := bK.Rc_clone; have qK := pK.Rc_clone; rw [eK] at fK qK
  have sN := node_new o prog gp fp vp nN bN pN hg hv none none (by simp) (by simp)
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have sI := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcIsNone_summary o prog gp fp vp nI bI pI none pre k r raddr x0 x1 acc cf callers bb ub c out kl al .Stack [] (optPtrBytes none)
  have sC := cell_new o prog gp fp vp nC bC pC hv none none (by simp) (by simp)
  obtain ⟨hv0, hv1⟩ := hv
  have sK := fun kh ah s pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcClone_summary o prog gp fp vp nK nodeFs 24 32 48 bK pK kh ah s
    ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (i64Bytes v ++ (lnk none ++ lnk none)))) pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
  node_simp at dH dT dC sI sC sN sK
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at sI
  have hX' := hX
  simp only [cursor, ptrBytes, List.cons_append, List.nil_append] at hX
  have hp0 : RcPtr none := by rintro k a ⟨⟩
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_walk_at [OptRcIsNone.Option_is_none] sI entering 2
  tidy_mem
  minirust_walk_at [RefCellNew.RefCell_new] sC entering 2
  tidy_mem
  node_lit
  minirust_walk_to [RcNew.Rc_new]
  minirust_call_h sN entering 2
  obtain ⟨kh, ah, hkh, ⟨bH, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkh
  clear hfr
  obtain ⟨K, hK⟩ : ∃ K, K = kh := ⟨_, rfl⟩
  subst hkh
  obtain ⟨_, _, _⟩ := id bH
  tidy_mem
  minirust_walk_at [RcClone.Rc_clone] (sK _ ah) entering 2
  tidy_mem
  minirust_walk_at [MiniRust.glueFn] dH entering 2
  tidy_mem
  minirust_walk_at [RcClone.Rc_clone] (sK _ ah) entering 2
  tidy_mem
  minirust_walk_at [MiniRust.glueFn] dT entering 2
  tidy_mem
  minirust_walk_at [MiniRust.glueFn] dC entering 2
  tidy_mem
  minirust_run 60
  simp only [set_eight (optPtrBytes_length _)] at ⊢
  have hu : ((m.set kl (list (some (K, ah)) (some (K, ah)) al)).set kx (cursor kl al (some (K, ah)) ax))[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hrx), List.getElem?_set_ne (Ne.symm hrl')]; exact hR
  first | refine Leads.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩ | refine Reaches.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩
  unfold CallExitH
  rw [List.set_eq_self_of_getElem? hu]
  subst hK
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup
    try rfl
end MiniRust.VGTest.SV0004
