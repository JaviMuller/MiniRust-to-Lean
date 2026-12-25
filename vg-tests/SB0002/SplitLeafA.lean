import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: a leaf. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

/-- **`split`**: a leaf, from block 3 to block 43. -/
abbrev spl_leaf_G : Prop :=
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
    (hn : n = v.length)
    (hvl : v.length < TWO_POW_31)
    (hil : i ≤ v.length)
    {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)}
    {nb : BbName}
    {ub : Option BbName}
    {r : Nat}
    {raddr : Int}
    {out : String}
    {M : Machine BasicMemory}
    (hM : At3 prog gp fp vp ns c pre ([(vecR v, vecHdr cap (vecPtr 1 pv) n)]) (nodeB cap pv n (none) (none) n) i true cf callers nb ub r raddr out M),
    Reaches o (At43 prog gp fp vp ns c pre (T.leaf (v.take i)) (T.leaf (v.drop i)) cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_leaf_1 : Stage spl_leaf_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI nW nB nV nN nL nK nU lib i c pre v cap n w pv hw0 hw1 hn hvl hil cf callers nb ub r raddr out M hM
    obtain ⟨⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩, a3, a4, a5, a6, Q, R, I0, J0, acc, ch, hA, h3, h5, h6, hQ, hR, hI0, hJ0, own, rfl⟩ := hM
    have f1 := hA.h1; have f2 := hA.h2; have f36 := hA.h36; have f58 := hA.h58; have f62 := hA.h62; have f79 := hA.h79; have f86 := hA.h86; have f87 := hA.h87; have f88 := hA.h88; have f89 := hA.h89; have f90 := hA.h90; have f91 := hA.h91; have f92 := hA.h92; have f93 := hA.h93; have f94 := hA.h94; have f95 := hA.h95; have f96 := hA.h96; have f97 := hA.h97
    dsimp only at f1 f2 f36 f58 f62 f79 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97
    obtain ⟨-, -, -, bW, pW, eW, bB, pB, eB, bV, pV, eV, bN, pN, eN, bL, pL, eL, eN', bK, pK, eK, hK, bU, pU, eU, hU, -⟩ := lib
    have fN := bN.Vec_len; have qN := pN.Vec_len; rw [eN] at fN qN
    have fL := bL.Rope_make_leaf; have qL := pL.Rope_make_leaf; rw [eL] at fL qL
    have fU := bU.translation_vec_subrange; have qU := pU.translation_vec_subrange; rw [eU] at fU qU
    have hv1 : (v.drop 0).take (i - 0) = v.take i := by simp
    have hv2 : (v.drop i).take (v.length - i) = v.drop i := List.take_of_length_le (by rw [List.length_drop])
    have sU1 := fun P ids hh kx => hU v P ids (vecHdr cap (vecPtr 1 pv) n) ([.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] ++ (u64Bytes n).toList) kx x1 .Stack 0 i hh hvl (by omega) hil
    have sU2 := fun P ids hh kx => hU v P ids (vecHdr cap (vecPtr 1 pv) n) ([.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] ++ (u64Bytes n).toList) kx x1 .Stack i v.length hh hvl hil (Nat.le_refl _)
    rw [← hn] at sU2
    have sN := fun pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' => vecLen_summary o prog gp fp vp nN _ bN pN 1 pre' k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx' ax' .Stack [] ([.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] ++ (u64Bytes n).toList) pv cap n
    have hn0 : 0 ≤ n := by omega
    have hn1 : n ≤ I64_MAX := by omega
    have hi4 : (i : Int) < OBJECT_BYTES_SUP := by omega
    clear hn
    have hi0 : (0 : Int) ≤ i := by omega
    generalize (i : Int) = I at *
    clear bW pW eW bB pB eB bV pV eV eN eL bK pK eK bU pU eU hK hU
    have hNl : pre.length = pre.length := rfl
    minirust_open hb hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 hQ
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl⟩ := cells8 hR
    clear hQ hR
    simp only [u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, vecHdr, hpv, ptrBytes, List.append_nil, List.length_append, List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat, Nat.cast_ofNat, Int.add_zero] at sU1 sU2 sN
    have hpl : optPtrBytes (none) = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
    have hpr : optPtrBytes (none) = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
    minirust_facts
    simp only [splMem, splFr, soloMachine, nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc] at own ⊢
    minirust_steps_to [Sub.translation_vec_subrange]


noncomputable def spl_leaf_2 : Stage spl_leaf_1.1 := by
  stage =>
    stage_intro spl_leaf_1
    own_call2 own hNl 4
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := []) own
    obtain rfl : _ = [] := q1
    obtain ⟨_, hvR⟩ := Own.has own (e := (vecR v, _)) (by own_has)
    minirust_call_h (sU1 _ _ hvR ) entering 4
    check_ok
    obtain ⟨_, _, M, acc2, c2, rfl, hL, rfl⟩ := hexit
    obtain ⟨X', J2, rfl, ⟨_, hS⟩, nJ2, own'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
    clear hL q2 q3 q4 own hvR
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
    rw [hv1] at own
    obtain ⟨cap1, pv1, hu1, ho1⟩ := Own.hdr own (v.take i) _ (by own_has)
    subst hu1
    generalize hm1 : ((v.take i).length : Int) = n1 at own ho1 ⊢
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, hpv1⟩ := vecPtr_eight pv1
    have sM1 := leaf_summary o prog gp fp vp nL nN bL pL bN pN eN' ho1
    obtain ⟨cc1, cd1, -, -, ce1, cf1⟩ := ho1
    simp only [nodeB, optPtrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, vecHdr, hpv, ptrBytes, List.append_nil, List.length_append, List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat, Nat.cast_ofNat, Int.add_zero, hpv1] at own sM1 ⊢
    obtain ⟨vw1, tw1⟩ := Own.vecTyped own (v.take i) _ (by own_has)
    minirust_steps_to [VecLen.Vec_len]


noncomputable def spl_leaf_3 : Stage spl_leaf_2.1 := by
  stage =>
    stage_intro spl_leaf_2
    minirust_call' sN entering 2
    check_ok
    try norm_goal
    simp only [soloMachine]
    minirust_steps_to [Sub.translation_vec_subrange]

end MiniRust.VGTest.SB0002
