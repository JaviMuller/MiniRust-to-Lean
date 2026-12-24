import SV0004.Stage

/-! SV-0004: `insert_before` between two nodes, part 1 of 13. -/

namespace MiniRust.VGTest.SV0004
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Stage 1 of `ins_mid`. -/
noncomputable def mid1 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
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
    Stage (InsTo o prog gp fp vp ns kx ax v pre (fun kh ah => ((pre.set kp (node s q 0 e (some (kh, ah)) pv ap)).set kc (node t w 0 d nx (some (kh, ah)) ac)).set kx
      (cursor kl al (some (kh, ah)) ax)) 2 2 (some (kc, ac)) (some (kp, ap))) := by
  stage =>
    refine ⟨by simp, ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hpr hr h0 h1 h2
    have hcx : kc ≠ kx := by rintro rfl; rw [hX] at hC; simp at hC
    have hcl : kc ≠ kl := by rintro rfl; rw [hL] at hC; simp at hC
    have hpx : kp ≠ kx := by rintro rfl; rw [hX] at hP; simp at hP
    have hpl : kp ≠ kl := by rintro rfl; rw [hL] at hP; simp at hP
    have hlx := List.lt_length_of_getElem?_some hX
    have hll := List.lt_length_of_getElem?_some hL
    have hlc := List.lt_length_of_getElem?_some hC
    have hlp := List.lt_length_of_getElem?_some hP
    have hrx : r ≠ kx := by omega
    have hrl' : r ≠ kl := by omega
    have hrc : r ≠ kc := by omega
    have hrp : r ≠ kp := by omega
    have he : ∀ x y z : Allocation, ((pre.set kp z).set kc x).set kx y ++ L = (((pre ++ L).set kp z).set kc x).set kx y := fun x y z => by
      rw [List.set_append_left _ _ hlp, List.set_append_left _ _ (by simpa using hlc), List.set_append_left _ _ (by simpa using hlx)]
    simp only [he] at ⊢
    replace hX := getElem?_append_of_some (l₂ := L) hX
    replace hL := getElem?_append_of_some (l₂ := L) hL
    replace hC := getElem?_append_of_some (l₂ := L) hC
    replace hP := getElem?_append_of_some (l₂ := L) hP
    clear hpr hlx hll hlc hlp he
    generalize pre ++ L = m at *
    subst hk
    have hlx := List.lt_length_of_getElem?_some hX
    have hll := List.lt_length_of_getElem?_some hL
    have hlc := List.lt_length_of_getElem?_some hC
    have hlp := List.lt_length_of_getElem?_some hP
    -- the order of the writes
    have w1 : ∀ (l : List Allocation) (x y : Allocation), (l.set kc y).set kp x = (l.set kp x).set kc y := fun l x y => List.set_comm _ _ hcp
    have w2 : ∀ (l : List Allocation) (x y : Allocation), (l.set kx y).set kc x = (l.set kc x).set kx y := fun l x y => List.set_comm _ _ hcx.symm
    have w3 : ∀ (l : List Allocation) (x y : Allocation), (l.set kx y).set kp x = (l.set kp x).set kx y := fun l x y => List.set_comm _ _ hpx.symm
    -- the drops
    have ln : ∀ (f : Int) (p : Option (Nat × Int)), (((u64Bytes w).toList ++ (i64Bytes f ++ (i64Bytes d ++ (lnk nx ++ lnk p)))) : Bytes).length = 40 := by
      intro f p; simp [u64Bytes_size, i64Bytes_length, lnk_length]
    have lq : ∀ (n : Int) (f : Int) (p : Option (Nat × Int)), (((u64Bytes n).toList ++ (i64Bytes f ++ (i64Bytes e ++ (lnk p ++ lnk pv)))) : Bytes).length = 40 := by
      intro n f p; simp [u64Bytes_size, i64Bytes_length, lnk_length]
    have dW := fun (M : List Allocation) (h1 : M[kc]? = some (node (t + 3) w (-1) d nx (some (kp, ap)) ac)) (h2 : M[kp]? = some (node s (q + 3) 0 e (some (kc, ac)) pv ap)) =>
      drop_weakSome G f18 (kz := kc) (az := ac) (kd := .Heap) ((u64Bytes ((t + 3 : Nat) : Int)).toList ++ ((u64Bytes w).toList ++ (i64Bytes (-1) ++ (i64Bytes d ++ lnk nx)))) []
        (i64Bytes 0 ++ (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv))) s (q + 2)
        (h1.trans (by simp only [node, nodeB, List.append_assoc, List.append_nil, lnk, optPtrBytes_some])) (by simp [u64Bytes_size, i64Bytes_length, lnk_length]) (by simpa [u64Bytes_size, i64Bytes_length, lnk_length] using bc)
        hcp h2 (by simp [i64Bytes_length, lnk_length]) bp (by omega) (by omega) (by omega)
    have dX := fun (M : List Allocation) (kh : Nat) (ah : Int) (h1 : M[kx]? = some (cursor kl al (some (kc, ac)) ax)) (h2 : M[kc]? = some (node (t + 3) w 0 d nx (some (kh, ah)) ac)) =>
      drop_some G f8 (kd := .Stack) (ptrBytes kl al) [] _ (t + 2) (h1.trans (by simp only [cursor, optPtrBytes_some, List.append_nil])) (by rw [ptrBytes_length]) (box16 bx rfl) hcx h2 (ln 0 (some (kh, ah))) bc (by omega) (by omega)
    have dN := fun (M : List Allocation) (kh : Nat) (ah : Int) (h1 : M[kp]? = some (node (s + 1) (q + 2) (-1) e (some (kc, ac)) pv ap)) (h2 : M[kc]? = some (node (t + 2) w 0 d nx (some (kh, ah)) ac)) =>
      drop_some G f8 (kz := kp) (az := ap) (kd := .Heap) ((u64Bytes ((s + 1 : Nat) : Int)).toList ++ ((u64Bytes ((q + 2 : Nat) : Int)).toList ++ (i64Bytes (-1) ++ i64Bytes e))) (lnk pv) _ (t + 1)
        (h1.trans (by simp only [node, nodeB, List.append_assoc, lnk, optPtrBytes_some])) (by simp [u64Bytes_size, i64Bytes_length]) (by simpa [u64Bytes_size, i64Bytes_length, lnk_length] using bp) hcp h2 (ln 0 (some (kh, ah))) bc (by omega) (by omega)
    have dP := fun (M : List Allocation) (kz : Nat) (az : Int) (kh : Nat) (ah : Int) (h1 : M[kz]? = some ⟨(ptrBytes kp ap).toArray, az, 8, .Stack, true, ()⟩) (bz : LocalAddr az 8 8) (hne : kp ≠ kz)
        (h2 : M[kp]? = some (node (s + 1) (q + 2) 0 e (some (kh, ah)) pv ap)) =>
      drop_rc G f26 (kd := .Stack) (az := az) [] [] _ s (h1.trans (by simp only [List.nil_append, List.append_nil])) rfl (by obtain ⟨b1, b2, b3⟩ := bz; exact ⟨b1, b2, by simp only [List.length_nil]; omega⟩) hne h2 (lq _ 0 (some (kh, ah))) bp hs (by omega)
    have dR := fun (M : List Allocation) (kz : Nat) (az : Int) (kh : Nat) (ah : Int) (h1 : M[kz]? = some ⟨(ptrBytes kc ac).toArray, az, 8, .Stack, true, ()⟩) (bz : LocalAddr az 8 8) (hne : kc ≠ kz)
        (h2 : M[kc]? = some (node (t + 1) w 0 d nx (some (kh, ah)) ac)) =>
      drop_rc G f26 (kd := .Stack) (az := az) [] [] _ t (h1.trans (by simp only [List.nil_append, List.append_nil])) rfl (by obtain ⟨b1, b2, b3⟩ := bz; exact ⟨b1, b2, by simp only [List.length_nil]; omega⟩) hne h2 (ln 0 (some (kh, ah))) bc ht (by omega)
    obtain ⟨bI, pI, eI, bC, pC, eC, bN, pN, eN, bK, pK, eK, bO, pO, eO, bU, pU, eU, bA, pA, eA, bV, pV, eV, bE, pE, eE, bW, pW, eW, bD, pD, eD, bM, pM, eM, bX, pX, eX, bY, pY, eY, bB, pB, eB, bF, pF, eF, bR, pR, eR, bZ, pZ, eZ, bH, pH, eH, bG, pG, eG, bT, pT, eT⟩ := lib
    have fI := bI.Option_is_none; have qI := pI.Option_is_none; rw [eI] at fI qI
    have fC := bC.RefCell_new; have qC := pC.RefCell_new; rw [eC] at fC qC
    have fN := bN.Rc_new; have qN := pN.Rc_new; rw [eN] at fN qN
    have fK := bK.Rc_clone; have qK := pK.Rc_clone; rw [eK] at fK qK
    have fO := bO.Option_clone; have qO := pO.Option_clone; rw [eO] at fO qO
    have fU := bU.Option_unwrap; have qU := pU.Option_unwrap; rw [eU] at fU qU
    have fA := bA.Option_as_ref; have qA := pA.Option_as_ref; rw [eA] at fA qA
    have fV := bV.Option_unwrap; have qV := pV.Option_unwrap; rw [eV] at fV qV
    have fE := bE.Rc_ptr_eq; have qE := pE.Rc_ptr_eq; rw [eE] at fE qE
    have fW := bW.Rc_downgrade; have qW := pW.Rc_downgrade; rw [eW] at fW qW
    have fD := bD.Rc_deref; have qD := pD.Rc_deref; rw [eD] at fD qD
    have fM := bM.RefCell_borrow_mut; have qM := pM.RefCell_borrow_mut; rw [eM] at fM qM
    have fX := bX.RefMut_deref_mut; have qX := pX.RefMut_deref_mut; rw [eX] at fX qX
    have fY := bY.ptr_drop_in_place; have qY := pY.ptr_drop_in_place; rw [eY] at fY qY
    have fB := bB.RefCell_borrow; have qB := pB.RefCell_borrow; rw [eB] at fB qB
    have fF := bF.Ref_deref; have qF := pF.Ref_deref; rw [eF] at fF qF
    have fR := bR.ptr_drop_in_place; have qR := pR.ptr_drop_in_place; rw [eR] at fR qR
    have fZ := bZ.Option_clone; have qZ := pZ.Option_clone; rw [eZ] at fZ qZ
    have fH := bH.Option_unwrap; have qH := pH.Option_unwrap; rw [eH] at fH qH
    have fG := bG.Weak_upgrade; have qG := pG.Weak_upgrade; rw [eG] at fG qG
    have fT := bT.ptr_drop_in_place; have qT := pT.ptr_drop_in_place; rw [eT] at fT qT
    have hbc : ∀ q ∈ (some (kc, ac) : Option (Nat × Int)), BoxAddr q.2 48 := by rintro q ⟨⟩; exact bc
    have hbp : ∀ q ∈ (some (kp, ap) : Option (Nat × Int)), BoxAddr q.2 48 := by rintro q ⟨⟩; exact bp
    have sN := node_new o prog gp fp vp nN bN pN hg hv (some (kc, ac)) (some (kp, ap)) hbc hbp
    minirust_open hb hp
    obtain ⟨hrl, hR⟩ := hslot.elim0
    have sI := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcIsNone_summary o prog gp fp vp nI bI pI (some (kz, az)) pre k r raddr x0 x1 acc cf callers bb ub c out kl al .Stack [] (optPtrBytes tl)
    have sO := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcCloneSome_summary o prog gp fp vp nO nodeFs 24 32 48 bO pO kc ac (t + 1)
      ((u64Bytes w).toList ++ (i64Bytes 0 ++ (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))))) pre k r raddr x0 x1 acc cf callers bb ub c out kx ax .Stack (ptrBytes kl al) []
    have sU := optRcUnwrap_summary o prog gp fp vp nU bU pU kc ac
    have sA := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcAsRef_summary o prog gp fp vp nA bA pA (some (kz, az)) pre k r raddr x0 x1 acc cf callers bb ub c out kl al .Stack [] (optPtrBytes tl)
    have sV := fun pre k r raddr x0 x1 acc cf callers bb ub c out => optRcUnwrapRef_summary o prog gp fp vp nV bV pV kl al pre k r raddr x0 x1 acc cf callers bb ub c out (ptrBytes kz az ++ optPtrBytes tl) al 8 .Stack
    have sE := fun pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 ax1 => rcPtrEq_summary o prog gp fp vp nE bE pE kc kz ac az pre k r raddr x0 x1 x2 acc cf callers bb ub c out k1 kl ax1 al .Stack .Stack [] [] [] (optPtrBytes tl)
    -- the predecessor read through `current.borrow()`
    have sD1 := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD nodeFs 24 32 48 bD pD kc ac (nodeB (t + 2) w 0 d nx (some (kp, ap))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
    have sB := refCellBorrow_summary o prog gp fp vp nB nodeFs 24 32 bB pB kc ac 0 ((u64Bytes ((t + 2 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))) .Heap
    have sF := refDeref_summary o prog gp fp vp nF nodeFs 24 bF pF kc ac 1 ((u64Bytes ((t + 2 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))) .Heap
    have sZ1 := optWeakCloneLive_summary o prog gp fp vp nZ nodeFs 24 32 48 bZ pZ kp ap s (q + 1) (i64Bytes 0 ++ (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv))) .Heap
      kc ac .Heap ((u64Bytes ((t + 2 : Nat) : Int)).toList ++ ((u64Bytes w).toList ++ (i64Bytes 1 ++ (i64Bytes d ++ lnk nx)))) []
    have sR := refDropZ_summary o prog gp fp vp nR bR pR kc ac 0 ((u64Bytes ((t + 2 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))) .Heap
    -- the new node
    have sK1 := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcClone_summary o prog gp fp vp nK nodeFs 24 32 48 bK pK kc ac (t + 2)
      ((u64Bytes w).toList ++ (i64Bytes 0 ++ (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))))) pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
    have sZ2 := fun kz az => optWeakCloneLive_summary o prog gp fp vp nZ nodeFs 24 32 48 bZ pZ kp ap s (q + 2) (i64Bytes 0 ++ (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv))) .Heap
      kz az .Stack [] []
    have sC := cell_new o prog gp fp vp nC bC pC hv (some (kc, ac)) (some (kp, ap)) hbc hbp
    have sW := fun kh ah kz az => rcDowngrade_summary o prog gp fp vp nW nodeFs 24 32 48 bW pW kh ah 1 1 (i64Bytes 0 ++ (i64Bytes v ++ (lnk (some (kc, ac)) ++ lnk (some (kp, ap))))) .Heap kz az .Stack [] []
    -- `current.borrow_mut().prev = …`
    have sD2 := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD nodeFs 24 32 48 bD pD kc ac (nodeB (t + 3) w 0 d nx (some (kp, ap))) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
    have sM := refCellBorrowMut_summary o prog gp fp vp nM nodeFs 24 32 bM pM kc ac ((u64Bytes ((t + 3 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))) .Heap
    have sX := refMutDeref_summary o prog gp fp vp nX nodeFs 24 bX pX kc ac (-1) ((u64Bytes ((t + 3 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kp, ap)))) .Heap
    have sY := fun kh ah => refMutDropZ_summary o prog gp fp vp nY bY pY kc ac ((u64Bytes ((t + 3 : Nat) : Int)).toList ++ (u64Bytes w).toList) (i64Bytes d ++ (lnk nx ++ lnk (some (kh, ah)))) .Heap
    -- `self.current = …`
    have sK2 := fun kh ah pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcClone_summary o prog gp fp vp nK nodeFs 24 32 48 bK pK kh ah 1
      ((u64Bytes (2 : Nat)).toList ++ (i64Bytes 0 ++ (i64Bytes v ++ (lnk (some (kc, ac)) ++ lnk (some (kp, ap)))))) pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
    -- `prev.unwrap().upgrade().unwrap().borrow_mut().next = …`
    have sH := optWeakUnwrap_summary o prog gp fp vp nH bH pH kp ap
    have sG := fun kz az => weakUpgradeSome_summary o prog gp fp vp nG nodeFs 24 32 48 bG pG kp ap s ((u64Bytes ((q + 2 : Nat) : Int)).toList ++ (i64Bytes 0 ++ (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv)))) .Heap kz az .Stack [] []
    have sU2 := optRcUnwrap_summary o prog gp fp vp nU bU pU kp ap
    have sD3 := fun pre k r raddr x0 x1 acc cf callers bb ub c out kz az => rcDeref_summary o prog gp fp vp nD nodeFs 24 32 48 bD pD kp ap (nodeB (s + 1) (q + 2) 0 e (some (kc, ac)) pv) .Heap pre k r raddr x0 x1 acc cf callers bb ub c out kz az .Stack [] []
    have sM3 := refCellBorrowMut_summary o prog gp fp vp nM nodeFs 24 32 bM pM kp ap ((u64Bytes ((s + 1 : Nat) : Int)).toList ++ (u64Bytes ((q + 2 : Nat) : Int)).toList) (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv)) .Heap
    have sX3 := refMutDeref_summary o prog gp fp vp nX nodeFs 24 bX pX kp ap (-1) ((u64Bytes ((s + 1 : Nat) : Int)).toList ++ (u64Bytes ((q + 2 : Nat) : Int)).toList) (i64Bytes e ++ (lnk (some (kc, ac)) ++ lnk pv)) .Heap
    have sY3 := fun kh ah => refMutDropZ_summary o prog gp fp vp nY bY pY kp ap ((u64Bytes ((s + 1 : Nat) : Int)).toList ++ (u64Bytes ((q + 2 : Nat) : Int)).toList) (i64Bytes e ++ (lnk (some (kh, ah)) ++ lnk pv)) .Heap
    have sT := fun kh ah kz az => weakDropOwnedDec_summary o prog gp fp vp nT nodeFs 24 32 48 bT pT kp ap s q (i64Bytes 0 ++ (i64Bytes e ++ (lnk (some (kh, ah)) ++ lnk pv))) .Heap kz az .Stack [] []
    obtain ⟨hv0, hv1⟩ := hv
    node_simp at dW dX dN dP dR sI sO sU sA sV sE sD1 sB sF sZ1 sR sK1 sZ2 sC sN sW sD2 sM sX sY sK2 sH sG sU2 sD3 sM3 sX3 sY3 sT
    simp only [node, nodeB, counted] at hC hP dW dX dN dP dR
    cast_simp at hC hP dW dX dN dP dR sO sD1 sB sF sZ1 sR sK1 sZ2 sD2 sM sX sY sK2 sG sD3 sM3 sX3 sY3 sT
    simp only [Option.isSome_some, ite_true] at sI
    simp only [haz, ite_false] at sE
    have hX' := hX
    have hL' := hL
    simp only [cursor, optPtrBytes_some, ptrBytes, List.cons_append, List.nil_append] at hX
    have hp0 : RcPtr (some (kz, az)) := by
      rintro k a ⟨⟩; obtain ⟨b1, b2, b3⟩ := hz; omega
    minirust_facts
    simp only [callFrame2, soloMachine, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
    walk_call [OptRcIsNone.Option_is_none] sI entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sI
    walk_call [OptRcClone.Option_clone] sO entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sO
    walk_call [OptRcUnwrap.Option_unwrap] sU entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sU
    walk_call [OptRcAsRef.Option_as_ref] sA entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sA
    walk_call [OptRcUnwrapRef.Option_unwrap] sV entering 2
    tidy_mem
    norm_sets
    norm_links
    clear sV
    walk_call [RcPtrEq.Rc_ptr_eq] sE entering 3
    tidy_mem
    norm_sets
    norm_links
    clear sE

end MiniRust.VGTest.SV0004
