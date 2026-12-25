import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: two children, `i` above the weight. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

/-- **`split`**: `i > weight`, with a left child, from block 1 to block 43. -/
abbrev spl_gt1_G : Prop :=
  ∀ {o : Oracle}
    {prog : Program}
    {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)}
    {ns : Spl.Names}
    (hb : Spl.Body prog ns)
    (hp : Spl.Ptrs fp ns)
    {nI : OptBoxIsNone.Names}
    {nW : OptBoxUnwrap.Names}
    {nB : BoxDrop.Names}
    {nV : VecNew.Names}
    {nN : VecLen.Names}
    {nL : Leaf.Names}
    {nK : Cat.Names}
    {nU : Sub.Names}
    (lib : SplLib o prog gp fp vp ns nI nW nB nV nN nL nK nU)
    {i : Nat}
    {c : List Nat}
    {pre : List Allocation}
    {v : List Int}
    {cap n w : Int}
    {pv : Option (Nat × Int)}
    (hw0 : 0 ≤ w)
    (hw1 : w < OBJECT_BYTES_SUP)
    {lt rt : T}
    (hOr : Ok rt)
    {j : Nat}
    (hj : (i : Int) = w + j)
    (hj0 : 0 < j)
    (hi4 : (i : Int) < OBJECT_BYTES_SUP)
    (hjl : j ≤ rt.str.length)
    (IH : Splits o prog gp fp vp (Spl.Rope_split ns) rt)
    (hOl : Ok lt)
    (hOc : Ok (lt.cat (rt.split j).1))
    {kl : Nat}
    {al : Int}
    {dl : Bytes}
    (hkl : pre[kl]? = some ⟨dl.toArray, al, 8, .Heap, true, ()⟩)
    (hal : BoxAddr al 48)
    (hdl : dl.length = 48)
    {vol vdl : Val BasicMemory}
    (tOl : TypedH pre (optBoxTy 48 8) vol (ptrBytes kl al))
    (tdl : TypedH pre ropeTy vdl dl)
    {kr : Nat}
    {ar : Int}
    {dr : Bytes}
    (hkr : pre[kr]? = some ⟨dr.toArray, ar, 8, .Heap, true, ()⟩)
    (har : BoxAddr ar 48)
    (hdr : dr.length = 48)
    {vor vdr : Val BasicMemory}
    (tOr : TypedH pre (optBoxTy 48 8) vor (ptrBytes kr ar))
    (tdr : TypedH pre ropeTy vdr dr)
    {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)}
    {nb : BbName}
    {ub : Option BbName}
    {r : Nat}
    {raddr : Int}
    {out : String}
    {M : Machine BasicMemory}
    (hM : At1 prog gp fp vp ns c pre ((cellR kl al dl, []) :: (ropeR lt, dl) :: (cellR kr ar dr, []) :: (ropeR rt, dr) :: [(vecR v, vecHdr cap (vecPtr 1 pv) n)]) (nodeB cap pv n (some (kl, al)) (some (kr, ar)) w) i false cf callers nb ub r raddr out M),
    Reaches o (At43 prog gp fp vp ns c pre (lt.cat (rt.split j).1) (rt.split j).2 cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_gt1_1 : Stage spl_gt1_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI nW nB nV nN nL nK nU lib i c pre v cap n w pv hw0 hw1 lt rt hOr j hj hj0 hi4 hjl IH hOl hOc kl al dl hkl hal hdl vol vdl tOl tdl kr ar dr hkr har hdr vor vdr tOr tdr cf callers nb ub r raddr out M hM
    obtain ⟨⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩, a3, a4, Q, J0, acc, ch, hA, h3, h4, hQ, hJ0, own, rfl⟩ := hM
    have f1 := hA.h1; have f2 := hA.h2; have f36 := hA.h36; have f58 := hA.h58; have f62 := hA.h62; have f79 := hA.h79; have f86 := hA.h86; have f87 := hA.h87; have f88 := hA.h88; have f89 := hA.h89; have f90 := hA.h90; have f91 := hA.h91; have f92 := hA.h92; have f93 := hA.h93; have f94 := hA.h94; have f95 := hA.h95; have f96 := hA.h96; have f97 := hA.h97; have f161 := hA.h161; have f114 := hA.h114; have f110 := hA.h110; have f111 := hA.h111; have f162 := hA.h162; have f119 := hA.h119; have f115 := hA.h115; have f116 := hA.h116
    dsimp only at f1 f2 f36 f58 f62 f79 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97 f161 f114 f110 f111 f162 f119 f115 f116
    obtain ⟨-, -, -, bW, pW, eW, bB, pB, eB, bV, pV, eV, bN, pN, eN, bL, pL, eL, eN', bK, pK, eK, hK, bU, pU, eU, hU, -⟩ := lib
    have fW := bW.Option_unwrap; have qW := pW.Option_unwrap; rw [eW] at fW qW
    have fB := bB.Box_drop; have qB := pB.Box_drop; rw [eB] at fB qB
    have fK := bK.Rope_concat; have qK := pK.Rope_concat; rw [eK] at fK qK
    have sS := IH j hjl
    obtain ⟨o1, o2⟩ := hOr.split hjl
    have sK := hK _ _ hOl o1
    have hi0 : (0 : Int) ≤ i := by omega
    generalize (i : Int) = I at *
    have hgt : w < I := by omega
    have hj1 : (0 : Int) ≤ j := by omega
    clear IH
    have sW := optBoxUnwrap_summary o prog gp fp vp nW 48 bW pW (by decide) kr ar
    have sBl := fun pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' => boxDrop_summary o prog gp fp vp nB 48 ropeTy bB pB rfl (by decide) (by decide) kl al dl hdl pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' 8 .Stack [] []
    have sBr := fun pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' => boxDrop_summary o prog gp fp vp nB 48 ropeTy bB pB rfl (by decide) (by decide) kr ar dr hdr pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' 8 .Stack [] []
    clear bW pW eW bB pB eB bV pV eV bN pN eN bL pL eL bK pK eK bU pU eU eN' hK hU
    have kll := (List.getElem?_eq_some_iff.mp hkl).1
    have hkl' : ∀ h : kl < pre.length, pre[kl] = ⟨dl.toArray, al, 8, .Heap, true, ()⟩ := fun h => (List.getElem?_eq_some_iff.mp hkl).2
    have krl := (List.getElem?_eq_some_iff.mp hkr).1
    have hkr' : ∀ h : kr < pre.length, pre[kr] = ⟨dr.toArray, ar, 8, .Heap, true, ()⟩ := fun h => (List.getElem?_eq_some_iff.mp hkr).2
    have hNl : pre.length = pre.length := rfl
    minirust_open hb hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 hQ
    obtain ⟨dl0, dl1, dl2, dl3, dl4, dl5, dl6, dl7, dl8, dl9, dl10, dl11, dl12, dl13, dl14, dl15, dl16, dl17, dl18, dl19, dl20, dl21, dl22, dl23, dl24, dl25, dl26, dl27, dl28, dl29, dl30, dl31, dl32, dl33, dl34, dl35, dl36, dl37, dl38, dl39, dl40, dl41, dl42, dl43, dl44, dl45, dl46, dl47, rfl⟩ := bytes48 hdl
    obtain ⟨dr0, dr1, dr2, dr3, dr4, dr5, dr6, dr7, dr8, dr9, dr10, dr11, dr12, dr13, dr14, dr15, dr16, dr17, dr18, dr19, dr20, dr21, dr22, dr23, dr24, dr25, dr26, dr27, dr28, dr29, dr30, dr31, dr32, dr33, dr34, dr35, dr36, dr37, dr38, dr39, dr40, dr41, dr42, dr43, dr44, dr45, dr46, dr47, rfl⟩ := bytes48 hdr
    clear hQ
    have hpl : optPtrBytes (some (kl, al)) = ptrBytes kl al := rfl
    have hpr : optPtrBytes (some (kr, ar)) = ptrBytes kr ar := rfl
    minirust_facts
    simp only [ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.cast_zero, Int.add_zero, Nat.zero_mod] at sW sBl sBr
    simp only [splitFrame, u64Bytes, List.toList_toArray] at sS
    simp only [splMem, splFr, soloMachine, nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc] at own tOl tOr ⊢
    replace own := Own.front own (es := [_, _, _])
    try simp only [List.cons_append, List.nil_append] at own
    minirust_steps_to [OptBoxUnwrap.Option_unwrap]
    minirust_call' sW entering 2
    check_ok
    try norm_goal
    simp only [soloMachine, ptrBytes]
    minirust_steps_to_rec [Spl.Rope_split]


noncomputable def spl_gt1_2 : Stage spl_gt1_1.1 := by
  stage =>
    stage_intro spl_gt1_1
    own_call2 own hNl 3
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := [_]) own
    minirust_call_h (sS _ _ _ q1 q2 q3) entering 3
    check_ok
    obtain ⟨_, _, M, acc2, c2, ⟨u1, u2, rfl, rfl⟩, hL, rfl⟩ := hexit
    obtain ⟨X', J2, rfl, ⟨_, hS⟩, nJ2, own'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 own hkr hkr' tdr hkl hkl' tdl sS
    norm_exit at hS
    segs2 hS caller hP
    try rw [hNl]
    replace hNl := by first | exact hP.1.trans hNl | exact hP.1
    rw [← hNl]
    clear hP
    have own := own'
    clear own'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try simp only [List.cons_append, List.nil_append] at own
    have lu1 := Own.len48 own ((rt.split j).1) u1 (by own_has)
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, rfl⟩ := bytes48 lu1
    try simp only [List.cons_append, List.nil_append] at own ⊢
    have lu2 := Own.len48 own ((rt.split j).2) u2 (by own_has)
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, z36, z37, z38, z39, z40, z41, z42, z43, z44, z45, z46, z47, rfl⟩ := bytes48 lu2
    try simp only [List.cons_append, List.nil_append] at own ⊢
    obtain ⟨hkl, hkl'⟩ := Own.cellAt own (k := kl) (by own_has) (by omega)
    obtain ⟨hkr, hkr'⟩ := Own.cellAt own (k := kr) (by own_has) (by omega)
    obtain ⟨v1, t1⟩ := Own.typed own ((rt.split j).1) _ o1 (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own ((rt.split j).2) _ o2 (by own_has)
    have t12 := pair_typedH' t1 t2 (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12
    minirust_steps_to [BoxDrop.Box_drop]


noncomputable def spl_gt1_3 : Stage spl_gt1_2.1 := by
  stage =>
    stage_intro spl_gt1_2
    replace own := Own.front own (es := [_, _, _, _])
    try simp only [List.cons_append, List.nil_append] at own
    try clear t12
    try clear t1
    try clear t2
    try clear t3
    own_call2 own hNl 2
    obtain ⟨-, -, hX⟩ := Own.freed own
    have hkn : kr < _ := krl
    minirust_call' sBr entering 2
    check_ok
    replace own := hX _ (by assumption)
    clear hX hkr hkr' hkl hkl'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try rw [hNl]
    name_set2 kr hNl own
    rw [← hNl]
    obtain ⟨hkl, hkl'⟩ := Own.cellAt own (k := kl) (by own_has) (by omega)
    obtain ⟨v1, t1⟩ := Own.typed own ((rt.split j).1) _ o1 (by own_has)
    obtain ⟨v2, t2⟩ := Own.typed own ((rt.split j).2) _ o2 (by own_has)
    obtain ⟨v3, t3⟩ := Own.typed own (lt) _ hOl (by own_has)


noncomputable def spl_gt1_4 : Stage spl_gt1_3.1 := by
  stage =>
    stage_intro spl_gt1_3
    replace own := Own.front own (es := [_, _, _])
    try simp only [List.cons_append, List.nil_append] at own
    minirust_steps_to [Cat.Rope_concat]

end MiniRust.VGTest.SB0002
