import SV0004.Mid12

/-! SV-0004: `insert_before` between two nodes, part 13 of 13. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mid13 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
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
    (mid12 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).1 := by
  stage_intro mid12
  quiet =>
  minirust_run 60
  tidy_mem
  norm_sets
  try simp only [set_eight (optPtrBytes_length _), set_eight (lnk_length _)] at ⊢
  have hu : (((m.set kp (node s (q + 1) 0 e (some (K, ah)) pv ap)).set kc (node t w 0 d nx (some (K, ah)) ac)).set kx (cursor kl al (some (K, ah)) ax))[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hrx), List.getElem?_set_ne (Ne.symm hrc), List.getElem?_set_ne (Ne.symm hrp)]; exact hR
  first | refine Leads.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩ | refine Reaches.here (M := BasicMemory) ⟨K, ah, by omega, bH, ?_⟩
  unfold CallExitH
  rw [List.set_eq_self_of_getElem? hu]
  subst hK
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · minirust_junk_split
  · minirust_lookup
    try rfl

/-- **Between the nodes** `(kp, ap)` and `(kc, ac)`; `(kz, az)`: the first node of the list. -/
theorem ins_mid {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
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
    InsTo o prog gp fp vp ns kx ax v pre (fun kh ah => ((pre.set kp (node s q 0 e (some (kh, ah)) pv ap)).set kc (node t w 0 d nx (some (kh, ah)) ac)).set kx
      (cursor kl al (some (kh, ah)) ax)) 2 2 (some (kc, ac)) (some (kp, ap)) :=
  (mid1 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid2 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid3 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid4 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid5 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid6 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid7 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid8 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid9 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid10 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid11 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 ((mid12 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz).2 (mid13 lib hb hp G hg f8 q8 f26 q26 f18 q18 hv hX bx hL bL hxl hC bc ht ht' hw hw' hP bp hs hs' hq hq' hcp hz haz))))))))))))

end MiniRust.VGTest.SV0004
