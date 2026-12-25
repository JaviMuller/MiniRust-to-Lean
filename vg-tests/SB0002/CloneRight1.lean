import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Values

/-! SB-0002: `Rope::clone`, the right child. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

/-- **The right child is copied**: a rope. -/
theorem clo_right1 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX) {l r' : T} {v : List Int} {w : Nat} (hO : Ok (.node l r' v w)) (hl : Clones o prog gp fp vp ns r')
    {pre : List Allocation} {b : Bytes} {ids : List Nat} (hT : ropeR (.node l r' v w) pre ids b)
    (r : Nat) (raddr : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩) (hax : BoxAddr ax 48) {M : Machine BasicMemory} (hM : At6 prog gp fp vp ns l pre kx ax cf callers nb ub r raddr out M) (h : r'.isNil = false) :
    Reaches o (At11 prog gp fp vp ns l r' pre kx ax cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
  obtain ⟨bX, pX, eX, ag, kg, lg3, lg4, lg5⟩ := lib
  have fX := bX.Box_new; have qX := pX.Box_new; rw [eX] at fX qX
  minirust_open hb hp
  obtain ⟨cap, pv, pl, pr, il, ir, iv, rfl, ⟨c0, c1, a0, a1, n0, n1⟩, tl, tr, el, er, -, hTl, hTr, -⟩ := rope_bytes hT
  have hw : (w : Int) < OBJECT_BYTES_SUP := by have := hO.weight; have := hO.2; omega
  have hw0 : (0 : Int) ≤ w := by omega
  have hkx := List.lt_length_of_getElem?_some hX
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hpr⟩ := optPtr_eight pl
  simp only [nodeB, vecHdr, hpv, hpr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  clear hT
  obtain ⟨⟨x0, x1, a5, a12, a20, a21, a22, a23, a2, a3, a4⟩, ⟨b5, b12, b20, b21, b22, b23⟩, L, J, acc, c, ⟨h0, h1, h5, h12, h20, h21, h22, h23, h2, h3, h4⟩,
    ⟨l5, l12, l20, l21, l22, l23⟩, nJ, oJ, rfl⟩ := hM
  have lL := Own.optLen oJ
  dsimp only at l5 l12 l20 l21 l22 l23 h0 h1 h5 h12 h20 h21 h22 h23 h2 h3 h4
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := cells8 l5
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, rfl⟩ := cells8 l12
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := cells8 l20
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, rfl⟩ := cells8 l21
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl⟩ := cells8 l22
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, rfl⟩ := cells8 l23
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 lL
  rcases pr with _ | ⟨kl, al⟩
  · rw [h] at er; cases er
  · obtain ⟨b', ids', g1, -, g2⟩ := optR_some hTr tr.1
    have gb := tr.1
    have hbl := ropeR_length g2
    have hOl := hO.right
    generalize (w : Int) = W at *
    have hIH := fun L k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' => hl (pre ++ L) b' ids' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl al .Heap (ropeR_append g2 L)
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, rfl⟩ := bytes48 hbl
    simp only [optPtrBytes_some, ptrBytes, List.cons_append, List.nil_append] at hX
    minirust_facts
    simp only [cloMem, cloFr, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at oJ ⊢
    minirust_walk_to_block 8 8
    minirust_steps_to_rec [Clo.Rope_clone]
    minirust_call_h (hIH _) entering 2
    check_ok
    obtain ⟨bs, _, M, acc1, c1, rfl, hL, rfl⟩ := hexit
    have o1 := Own.after (((Own.step oJ (Y := _) (fun i hi => ?hk1) ?hs1))) ?hr1 (x := ?x1) ?hx1 ?hx2 rfl hL
    case hs1 => (same_heap)
    case hk1 => ((try unfold cloMem); rw [List.getElem?_append_left hi, List.getElem?_append_left hi])
    case hr1 => omega
    case hx1 => minirust_lookup; rfl
    case hx2 => rfl
    obtain ⟨J1, rfl, nJ1, p1, -, hH⟩ := hL.fresh
    clear hL
    obtain ⟨_, _, rfl, -, r1, rfl, rfl⟩ := hH
    norm_exit at o1 r1
    norm_goal
    simp only [soloMachine]
    have hb1 := ropeR_length r1
    obtain ⟨vl, tl1⟩ := ropeR_typed r1 hOl
    clear r1
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, z36, z37, z38, z39, z40, z41, z42, z43, z44, z45, z46, z47, rfl⟩ := bytes48 hb1
    have sX := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      boxNew_summary o prog gp fp vp nX ropeTy 48 bX pX rfl (by decide) (by decide) ag kg lg3 lg4 lg5 vl _ hb1 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
    minirust_steps_to [BoxNew.Box_new]
    minirust_call_h sX entering 2
    check_ok
    obtain ⟨kh, ah, hkn, ⟨bh, -⟩, J2, acc2, c2, hcj, hpost, rfl⟩ := hexit
    have o2 := Own.box' (o1.step (Y := _) (fun i hi => ?hk2) ?hs2) ?hr2 (x := ?x2) ?hx3 ?hx4 rfl h ?hkk hkn bh ?hkl hcj hpost
    case hkk => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
    case hkl => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
    case hs2 => same_heap
    case hk2 => rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
    case hr2 => omega
    case hx3 => minirust_lookup; rfl
    case hx4 => rfl
    split_new hcj hpost hkn
    norm_exit at o2
    norm_goal
    pos_canon hkn ah
    subst hkn
    obtain ⟨_, _, _⟩ := id bh
    simp only [soloMachine, ptrBytes]
    hide_own o2
    minirust_walk_to_block 11 0
    show_own o2
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨⟨x0, x1, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6, ?h7, ?h8, ?h9⟩, ⟨?b1, ?b2, ?b3, ?b4, ?b5, ?b6⟩, ?w1, ?w2, ?w3, ?w4, J, ?w5, ?w6, ?w7, ?_, ?_, ?_, ?_, nJ, ?_, ?_, ?eq⟩
    case eq =>
      unfold cloMem cloFr
      simp only [soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
      with_reducible rfl
    · constructor <;> (first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> assumption))
    · constructor <;> rfl
    · refine ⟨?_, ?_, ?_⟩ <;> assumption
    · refine ⟨?_, ?_, ?_⟩ <;> assumption
    · no_stack
    · refine o2.step (fun i hi => ?_) ?_
      · (try unfold cloMem); rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
      · same_heap

end MiniRust.VGTest.SB0002
