import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: no left child, `i` is 0. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at ?h ?_; (case h => assumption); heap_in; done))
attribute [local minirust_simps] take_all

/-- **`split`**: `i = weight = 0`, from block 3 to block 43. -/
abbrev spl_whole_G : Prop :=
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
    {t : T}
    (hOt : Ok t)
    (hiw : (i : Int) = 0)
    {kr : Nat}
    {ar : Int}
    {vT : Val BasicMemory}
    (tT : TypedH pre ropeTy vT (nodeB cap pv n none (some (kr, ar)) 0))
    {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)}
    {nb : BbName}
    {ub : Option BbName}
    {r : Nat}
    {raddr : Int}
    {out : String}
    {M : Machine BasicMemory}
    (hM : At3 prog gp fp vp ns c pre ([(ropeR t, nodeB cap pv n none (some (kr, ar)) 0)]) (nodeB cap pv n (none) (some (kr, ar)) 0) i false cf callers nb ub r raddr out M),
    Reaches o (At43 prog gp fp vp ns c pre (T.leaf []) t cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_whole_1 : Stage spl_whole_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI nW nB nV nN nL nK nU lib i c pre v cap n w pv hw0 hw1 t hOt hiw kr ar vT tT cf callers nb ub r raddr out M hM
    obtain ⟨⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩, a3, a4, a5, a6, Q, R, I0, J0, acc, ch, hA, h3, h5, h6, hQ, hR, hI0, hJ0, own, rfl⟩ := hM
    have f1 := hA.h1; have f2 := hA.h2; have f36 := hA.h36; have f58 := hA.h58; have f62 := hA.h62; have f79 := hA.h79; have f86 := hA.h86; have f87 := hA.h87; have f88 := hA.h88; have f89 := hA.h89; have f90 := hA.h90; have f91 := hA.h91; have f92 := hA.h92; have f93 := hA.h93; have f94 := hA.h94; have f95 := hA.h95; have f96 := hA.h96; have f97 := hA.h97
    dsimp only at f1 f2 f36 f58 f62 f79 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97
    obtain ⟨-, -, -, bW, pW, eW, bB, pB, eB, bV, pV, eV, bN, pN, eN, bL, pL, eL, eN', bK, pK, eK, hK, bU, pU, eU, hU, -⟩ := lib
    have fV := bV.Vec_new; have qV := pV.Vec_new; rw [eV] at fV qV
    have fL := bL.Rope_make_leaf; have qL := pL.Rope_make_leaf; rw [eL] at fL qL
    have sM := leaf_summary o prog gp fp vp nL nN bL pL bN pN eN' (cap := 0) (n := 0) (pv := none) (by constructor <;> simp [vecAddr])
    simp only [nodeB, vecHdr, vecPtr, optPtrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at sM
    have hi0 : (0 : Int) ≤ i := by omega
    generalize (i : Int) = I at *
    have sV := vecNew_summary o prog gp fp vp nV 1 bV pV (by simp [ElemAlign])
    clear bW pW eW bB pB eB bV pV eV bN pN eN bL pL eL bK pK eK bU pU eU eN' hK hU
    have hNl : pre.length = pre.length := rfl
    minirust_open hb hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 hQ
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, rfl⟩ := cells8 hR
    clear hQ hR
    have hpl : optPtrBytes (none) = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
    have hpr : optPtrBytes (some (kr, ar)) = ptrBytes kr ar := rfl
    minirust_facts
    simp only [vecHdr, vecPtr, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at sV
    simp only [splMem, splFr, soloMachine, nodeB, vecHdr, hpv, hpr, hpl, ptrBytes, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at own tT ⊢
    minirust_steps_to [VecNew.Vec_new]


noncomputable def spl_whole_2 : Stage spl_whole_1.1 := by
  stage =>
    stage_intro spl_whole_1
    minirust_call' sV entering 1
    check_ok
    try norm_goal
    simp only [soloMachine]
    minirust_steps_to [Leaf.Rope_make_leaf]


noncomputable def spl_whole_3 : Stage spl_whole_2.1 := by
  stage =>
    stage_intro spl_whole_2
    minirust_call' sM entering 2
    check_ok
    try norm_goal
    simp only [soloMachine]
    replace own := Own.leaf (Own.noVec (cap := 0) own rfl)
    simp only [vecHdr, vecPtr, optPtrBytes, List.length_nil, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, Nat.cast_zero, Nat.cast_one, Int.toNat_zero, Int.toNat_one, Nat.zero_mod, Nat.zero_div, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at own
    have oe : Ok (T.leaf []) := ok_leaf (by simp)
    obtain ⟨ve, te⟩ := Own.typed own (T.leaf []) _ oe (by own_has)
    obtain ⟨vT, tT⟩ := Own.typed own (t) _ hOt (by own_has)
    have t12 := pair_typedH' te tT (by rfl) (by rfl)
    try simp only [List.cons_append, List.nil_append] at t12


theorem spl_whole_4e : spl_whole_3.1 := by
  stage_intro spl_whole_3
  minirust_steps_to_block 43 2
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  own_mem2 own hNl
  apply At43.intro (t1 := (T.leaf [])) (t2 := t) (v := []) (f86 := false) (f87 := false) (f89 := false) (f90 := false) (f92 := false) (pv := pv) (cap := cap) (n := n) (w := 0) (pl := none) (pr := some (kr, ar)) (B := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩) (hA := hA) (hAl := by first | exact hNl | rfl) (o1 := oe) (o2 := hOt)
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
  case hF => exact .whole _ _ _ _
  case hB => constructor <;> rfl
  case hJ => no_stack

/-- The theorem. -/
theorem spl_whole : spl_whole_G := by
  stages spl_whole_1 spl_whole_2 spl_whole_3 end spl_whole_4e

end MiniRust.VGTest.SB0002
