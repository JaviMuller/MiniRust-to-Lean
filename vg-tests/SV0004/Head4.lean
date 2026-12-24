import SV0004.Head3

/-! SV-0004: `insert_before` before the first node, part 4 of 4. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem head4 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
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
    (head3 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw').1 := by
  stage_intro head3
  quiet =>
  minirust_run 60
  tidy_mem
  norm_sets
  norm_links
  try simp only [set_eight (optPtrBytes_length _), set_eight (lnk_length _)] at ⊢
  have hu : (((m.set kc (node t w 0 d nx (some (K, ah)) ac)).set kl (list (some (K, ah)) tl al)).set kx (cursor kl al (some (K, ah)) ax))[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hrx), List.getElem?_set_ne (Ne.symm hrl'), List.getElem?_set_ne (Ne.symm hrc)]; exact hR
  first | refine Leads.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩ | refine Reaches.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩
  unfold CallExitH
  rw [List.set_eq_self_of_getElem? hu]
  subst hK
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup
    try rfl

/-- **Before the first node** `(kc, ac)`. -/
theorem ins_head {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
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
    InsTo o prog gp fp vp ns kx ax v pre (fun kh ah => ((pre.set kc (node t w 0 d nx (some (kh, ah)) ac)).set kl (list (some (kh, ah)) tl al)).set kx
      (cursor kl al (some (kh, ah)) ax)) 2 2 (some (kc, ac)) none :=
  (head1 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw').2 ((head2 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw').2 ((head3 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw').2 (head4 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw')))

end MiniRust.VGTest.SV0004
