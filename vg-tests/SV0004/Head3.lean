import SV0004.Head2

/-! SV-0004: `insert_before` before the first node, part 3 of 4. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Stage 3 of `ins_head`. -/
noncomputable def head3 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names}
    {nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT} (lib : Lib prog fp ns nI nC nN nK nO nU nA nV nE nW nD nM nX nY nB nF nR nZ nH nG nT)
    (hb : Ins.Body prog ns) (hp : Ins.Ptrs fp ns) (G : RcGlue o prog gp fp vp links 48 ns.ptr_drop_in_place_26 ns.ptr_drop_in_place ns.ptr_drop_in_place_18)
    (hg : ∃ (ag : Int) (kg : Nat), List.lookup nN.BoxNewRcInner.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < 18446744073709551616)
    {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (f8 : FnIn prog ns.ptr_drop_in_place (glueFn ls bl st)) (q8 : ∃ p, FnAt fp ns.ptr_drop_in_place p)
    {ls' ls'' : Map LocalName Ty} {bl' bl'' : Map BbName BasicBlock} {st' st'' : Nat} (f26 : FnIn prog ns.ptr_drop_in_place_26 (glueFn ls' bl' st')) (q26 : ∃ p, FnAt fp ns.ptr_drop_in_place_26 p)
    (f18 : FnIn prog ns.ptr_drop_in_place_18 (glueFn ls'' bl'' st'')) (q18 : ∃ p, FnAt fp ns.ptr_drop_in_place_18 p)
    {kx kl kc : Nat} {ax al ac v d : Int} {t w : Nat} {nx tl : Option (Nat × Int)} {pre : List Allocation} (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808)
    (hX : pre[kx]? = some (cursor kl al (some (kc, ac)) ax)) (bx : LocalAddr ax 8 16)
    (hL : pre[kl]? = some (list (some (kc, ac)) tl al)) (bL : LocalAddr al 8 16) (hxl : kx ≠ kl)
    (hC : pre[kc]? = some (node (t + 1) w 0 d nx none ac)) (bc : BoxAddr ac 48) (ht : 1 ≤ t) (ht' : t < 1000) (hw : 1 ≤ w) (hw' : w < 1000) :
    Stage ((head2 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw').1) := by
  stage =>
    stage_intro head2
    walk_call [RefMutDrop.ptr_drop_in_place] (sY _ ah) entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sY
    walk_call [RcClone.Rc_clone] (sK2 _ ah) entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sK2
    walk_call [MiniRust.glueFn] dS entering 2
    tidy_mem
    norm_sets
    norm_links
    clear dS
    walk_call [MiniRust.glueFn] dX entering 2
    tidy_mem
    norm_sets
    norm_links
    clear dX
    walk_call [MiniRust.glueFn] dR entering 2
    tidy_mem
    norm_sets
    norm_links
    clear dR

end MiniRust.VGTest.SV0004
