import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: two children, `i` is the weight. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

/-- **`split`**: `i = weight`, both children, from block 1 to block 43. -/
abbrev spl_eq1_G : Prop :=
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
    (hOl : Ok lt)
    (hOr : Ok rt)
    (hiw : (i : Int) = w)
    (hiz : (i : Int) ≠ 0)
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
    Reaches o (At43 prog gp fp vp ns c pre lt rt cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_eq1_1 : Stage spl_eq1_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI nW nB nV nN nL nK nU lib i c pre v cap n w pv hw0 hw1 lt rt hOl hOr hiw hiz kl al dl hkl hal hdl vol vdl tOl tdl kr ar dr hkr har hdr vor vdr tOr tdr cf callers nb ub r raddr out M hM
    obtain ⟨⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩, a3, a4, Q, J0, acc, ch, hA, h3, h4, hQ, hJ0, own, rfl⟩ := hM
    have f1 := hA.h1; have f2 := hA.h2; have f36 := hA.h36; have f58 := hA.h58; have f62 := hA.h62; have f79 := hA.h79; have f86 := hA.h86; have f87 := hA.h87; have f88 := hA.h88; have f89 := hA.h89; have f90 := hA.h90; have f91 := hA.h91; have f92 := hA.h92; have f93 := hA.h93; have f94 := hA.h94; have f95 := hA.h95; have f96 := hA.h96; have f97 := hA.h97; have f164 := hA.h164; have f165 := hA.h165; have f124 := hA.h124; have f120 := hA.h120; have f121 := hA.h121; have f129 := hA.h129; have f125 := hA.h125; have f126 := hA.h126
    dsimp only at f1 f2 f36 f58 f62 f79 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97 f164 f165 f124 f120 f121 f129 f125 f126
    obtain ⟨-, -, -, bW, pW, eW, bB, pB, eB, bV, pV, eV, bN, pN, eN, bL, pL, eL, eN', bK, pK, eK, hK, bU, pU, eU, hU, -⟩ := lib
    have fW := bW.Option_unwrap; have qW := pW.Option_unwrap; rw [eW] at fW qW
    have fB := bB.Box_drop; have qB := pB.Box_drop; rw [eB] at fB qB
    have hi0 : (0 : Int) ≤ i := by omega
    generalize (i : Int) = I at *
    have sW := optBoxUnwrap_summary o prog gp fp vp nW 48 bW pW (by decide) kl al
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
    simp only [splMem, splFr, soloMachine, nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc] at own tOl tOr ⊢
    minirust_steps_to [OptBoxUnwrap.Option_unwrap]
    minirust_call' sW entering 2
    check_ok
    try norm_goal
    simp only [soloMachine, ptrBytes]
    have t12 := pair_typedH' tdl tdr (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12
    minirust_steps_to [BoxDrop.Box_drop]


noncomputable def spl_eq1_2 : Stage spl_eq1_1.1 := by
  stage =>
    stage_intro spl_eq1_1
    replace own := Own.front own (es := [_, _])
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
    minirust_steps_to [BoxDrop.Box_drop]


noncomputable def spl_eq1_3 : Stage spl_eq1_2.1 := by
  stage =>
    stage_intro spl_eq1_2
    try clear t12
    try clear t1
    try clear t2
    try clear t3
    own_call2 own hNl 2
    obtain ⟨-, -, hX⟩ := Own.freed own
    have hkn : kl < _ := kll
    minirust_call' sBl entering 2
    check_ok
    replace own := hX _ (by assumption)
    clear hX hkl hkl'
    norm_exit at own
    try norm_goal
    try simp only [soloMachine]
    try rw [hNl]
    name_set2 kl hNl own
    rw [← hNl]


theorem spl_eq1_4e : spl_eq1_3.1 := by
  stage_intro spl_eq1_3
  minirust_steps_to_block 43 2
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  replace own := Own.front own (es := [_, _])
  try simp only [List.cons_append, List.nil_append] at own
  own_mem2 own hNl
  apply At43.intro (t1 := lt) (t2 := rt) (v := v) (f86 := true) (f87 := true) (f89 := false) (f90 := false) (f92 := false) (pv := pv) (cap := cap) (n := n) (w := w) (pl := some (kl, al)) (pr := some (kr, ar)) (B := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) (hA := hA) (hAl := by first | exact hNl | rfl) (o1 := hOl) (o2 := hOr)
  case h =>
    simp only [splMemB, splFr, soloMachine]
    rfl
  case own =>
    refine Own.cong own rfl ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, vecHdr, hpv, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, u64Bytes]
    try rfl
  case h1 => simp only [nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat]
  case h0 => rfl
  case e86 => rfl
  case e87 => rfl
  case e89 => rfl
  case e90 => rfl
  case e92 => rfl
  case hF => exact .left1 _ _ _ _ har
  case hB => constructor <;> rfl
  case hJ => no_stack

/-- The theorem. -/
theorem spl_eq1 : spl_eq1_G := by
  stages spl_eq1_1 spl_eq1_2 spl_eq1_3 end spl_eq1_4e

end MiniRust.VGTest.SB0002
