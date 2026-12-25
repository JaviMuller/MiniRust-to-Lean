import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: the second `is_none`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem At3.intro {c : List Nat} {pre : List Allocation} {es : List (RepV × Bytes)} {b b' : Bytes} {i : Int} {z : Bool}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {ub : Option BbName} {r : Nat} {raddr : Int} {out : String} {M : Machine BasicMemory}
    {a : SplA} {a3 a4 a5 a6 : Int} {Q R : Bytes} {I J : List Allocation} {acc : List Access} {ch : Nat}
    (h : M = soloMachine prog gp fp vp (splMem pre b' i a (⟨#[.Init 1 none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, false, ()⟩ :: (I ++
      ⟨#[.Init (if z then 1 else 0) none], a5, 1, .Stack, true, ()⟩ :: ⟨R.toArray, a6, 8, .Stack, true, ()⟩ :: J))) acc
      (splFr ns 3 pre.length a [(⟨3⟩, ⟨a3, some (⟨pre.length + 87⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨pre.length + (I.length + 89)⟩, ())⟩),
        (⟨6⟩, ⟨a6, some (⟨pre.length + (I.length + 90)⟩, ())⟩)] nb ub r raddr :: cf :: callers) out ch)
    (own : Own c pre (splMem pre b' i a (⟨#[.Init 1 none], a3, 1, .Stack, true, ()⟩ :: ⟨Q.toArray, a4, 8, .Stack, false, ()⟩ :: (I ++
      ⟨#[.Init (if z then 1 else 0) none], a5, 1, .Stack, true, ()⟩ :: ⟨R.toArray, a6, 8, .Stack, true, ()⟩ :: J))) es) (hb : b' = b)
    (hA : a.Ok) (h3 : LocalAddr a3 1 1) (h5 : LocalAddr a5 1 1) (h6 : LocalAddr a6 8 8) (hQ : Q.length = 8) (hR : R.length = 8)
    (hI : ∀ a ∈ I, a.live = false ∧ a.kind = .Stack) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) :
    At3 prog gp fp vp ns c pre es b i z cf callers nb ub r raddr out M := by
  subst hb; exact ⟨a, a3, a4, a5, a6, Q, R, I, J, acc, ch, hA, h3, h5, h6, hQ, hR, hI, hJ, own, h⟩

/-- **`split` without a left child**, from block 1 to block 3. -/
abbrev spl_to3_G : Prop :=
  ∀ {o : Oracle}
    {prog : Program}
    {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)}
    {ns : Spl.Names}
    (hb : Spl.Body prog ns)
    (hp : Spl.Ptrs fp ns)
    {nI : OptBoxIsNone.Names}
    (bI : OptBoxIsNone.Body prog nI 48)
    (pI : OptBoxIsNone.Ptrs fp nI)
    (eI : nI.Option_is_none = ns.Option_is_none)
    {c : List Nat}
    {pre : List Allocation}
    {es : List (RepV × Bytes)}
    {i cap n w : Int}
    {pv pr : Option (Nat × Int)}
    (hr : BoxTarget 48 pre pr)
    {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)}
    {nb : BbName}
    {ub : Option BbName}
    {r : Nat}
    {raddr : Int}
    {out : String}
    {M : Machine BasicMemory}
    (hM : At1 prog gp fp vp ns c pre es (nodeB cap pv n none pr w) i true cf callers nb ub r raddr out M),
    Reaches o (At3 prog gp fp vp ns c pre es (nodeB cap pv n none pr w) i pr.isNone cf callers nb ub r raddr out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M

noncomputable def spl_to3_1 : Stage spl_to3_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI bI pI eI c pre es i cap n w pv pr hr cf callers nb ub r raddr out M hM
    obtain ⟨⟨x0, x1, x2, v36, v58, v62, v79, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165⟩, a3, a4, Q, J0, acc, ch, hA, h3, h4, hQ, hJ0, own, rfl⟩ := hM
    have f1 := hA.h1; have f2 := hA.h2; have f36 := hA.h36; have f58 := hA.h58; have f62 := hA.h62; have f79 := hA.h79; have f86 := hA.h86; have f87 := hA.h87; have f88 := hA.h88; have f89 := hA.h89; have f90 := hA.h90; have f91 := hA.h91; have f92 := hA.h92; have f93 := hA.h93; have f94 := hA.h94; have f95 := hA.h95; have f96 := hA.h96; have f97 := hA.h97
    dsimp only at f1 f2 f36 f58 f62 f79 f86 f87 f88 f89 f90 f91 f92 f93 f94 f95 f96 f97
    have fI := bI.Option_is_none; have qI := pI.Option_is_none; rw [eI] at fI qI
    minirust_open hb hp
    have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxIsNone_summary o prog gp fp vp nI 48 bI pI (by decide) pr pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 8 .Stack
        (vecHdr cap (vecPtr 1 pv) n ++ optPtrBytes none) (u64Bytes w).toList
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 hQ
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hpr⟩ := optPtr_eight pr
    have hpl : optPtrBytes none = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
    have ez : (if pr.isSome then (0 : UInt8) else 1) = if pr.isNone then 1 else 0 := by cases pr <;> rfl
    have hNl : pre.length = pre.length := rfl
    simp only [vecHdr, hpv, hpl, hpr, ptrBytes, ez, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat] at sL
    minirust_facts
    simp only [splMem, splFr, soloMachine, nodeB, vecHdr, hpv, hpr, hpl, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, ite_true] at own ⊢
    minirust_steps_to [OptBoxIsNone.Option_is_none]


theorem spl_to3_2e : spl_to3_1.1 := by
  stage_intro spl_to3_1
  minirust_call' sL entering 2
  check_ok
  try norm_goal
  simp only [soloMachine]
  refine Reaches.here (M := BasicMemory) ?_
  own_mem2 own hNl
  apply At3.intro (hA := hA) (I := J0) (Q := [_, _, _, _, _, _, _, _]) (R := [_, _, _, _, _, _, _, _]) (b' := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
  case h =>
    simp only [splMem, splFr, soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray]
    rfl
  case own => simp only [splMem, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray]; exact own
  case hb => simp only [nodeB, vecHdr, hpv, hpl, hpr, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc]
  case hQ => rfl
  case hR => rfl
  case hI => assumption
  case hJ => assumption
  case h3 => first | exact h3 | local_facts
  case h5 => local_facts
  case h6 => local_facts

/-- The theorem. -/
theorem spl_to3 : spl_to3_G :=
  spl_to3_1.2 spl_to3_2e

end MiniRust.VGTest.SB0002
