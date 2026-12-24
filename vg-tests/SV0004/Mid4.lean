import SV0004.Mid3

/-! SV-0004: `insert_before` between two nodes, part 4 of 13. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Stage 4 of `ins_mid`. -/
noncomputable def mid4 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names}
    {nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT} (lib : Lib prog fp ns nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT)
    (hb : Ins.Body prog ns) (hp : Ins.Ptrs fp ns) (G : RcGlue o prog gp fp vp links 48 ns.ptr_drop_in_place_26 ns.ptr_drop_in_place ns.ptr_drop_in_place_18)
    (hg : ∃ (ag : Int) (kg : Nat), List.lookup nN.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < 18446744073709551616)
    {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (f8 : FnIn prog ns.ptr_drop_in_place (glueFn ls bl st)) (q8 : ∃ p, FnAt fp ns.ptr_drop_in_place p)
    {ls' ls'' : Map LocalName Ty} {bl' bl'' : Map BbName BasicBlock} {st' st'' : Nat} (f26 : FnIn prog ns.ptr_drop_in_place_26 (glueFn ls' bl' st')) (q26 : ∃ p, FnAt fp ns.ptr_drop_in_place_26 p)
    (f18 : FnIn prog ns.ptr_drop_in_place_18 (glueFn ls'' bl'' st'')) (q18 : ∃ p, FnAt fp ns.ptr_drop_in_place_18 p)
    {kx kl kc kp kz : Nat} {ax al ac ap az v d e : Int} {t w s q : Nat} {nx pv tl : Option (Nat × Int)} {pre : List Allocation} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (hX : pre[kx]? = some (cursor kl al (some (kc, ac)) ax)) (bx : LocalAddr ax 8 16)
    (hL : pre[kl]? = some (list (some (kz, az)) tl al)) (bL : LocalAddr al 8 16) (hxl : kx ≠ kl)
    (hC : pre[kc]? = some (node (t + 1) w 0 d nx (some (kp, ap)) ac)) (bc : BoxAddr ac 48) (ht : 1 ≤ t) (ht' : t < 1000) (hw : 1 ≤ w) (hw' : w < 1000)
    (hP : pre[kp]? = some (node s q 0 e (some (kc, ac)) pv ap)) (bp : BoxAddr ap 48) (hs : 1 ≤ s) (hs' : s < 1000) (hq : 2 ≤ q) (hq' : q < 1000)
    (hcp : kc ≠ kp) (hz : BoxAddr az 48) (haz : ac ≠ az) :
    Stage ((mid3 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).1) := by
  stage =>
    stage_intro mid3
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
    try simp only [soloMachine, ptrBytes] at ⊢
    tidy_mem
    walk_call [RcDowngrade.Rc_downgrade] (sW _ ah _ _) entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sW
    walk_call [RcDeref.Rc_deref] sD2 entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sD2
    walk_call [RefCellBorrowMut.RefCell_borrow_mut] sM entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sM
    walk_call [RefMutDeref.RefMut_deref_mut] sX entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sX
    walk_call [MiniRust.glueFn] dW entering 2
    tidy_mem
    norm_sets
    norm_links
    clear dW

end MiniRust.VGTest.SV0004
