import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Values

/-! SB-0002: `Rope::clone`, no right child. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

/-- **The right child is copied**: there is none. -/
theorem clo_right0 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX) {l r' : T} {v : List Int} {w : Nat} (hO : Ok (.node l r' v w))
    {pre : List Allocation} {b : Bytes} {ids : List Nat} (hT : ropeR (.node l r' v w) pre ids b)
    (r : Nat) (raddr : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩) (hax : BoxAddr ax 48) {M : Machine BasicMemory} (hM : At6 prog gp fp vp ns l pre kx ax cf callers nb ub r raddr out M) (h : r'.isNil = true) :
    Reaches o (At11 prog gp fp vp ns l r' pre kx ax cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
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
  · clear lib
    generalize (w : Int) = W at *
    simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX
    minirust_facts
    simp only [cloMem, cloFr, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at oJ ⊢
    minirust_walk_to_block 11 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨⟨x0, x1, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, _, optPtrBytes none, _, _, J, [], _, _, ?_, ?_, ?_, ?_, nJ, NoStack.nil, ?_, rfl⟩
    · constructor <;> (first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> assumption))
    · constructor <;> rfl
    · refine ⟨?_, ?_, ?_⟩ <;> assumption
    · refine ⟨?_, ?_, ?_⟩ <;> assumption
    · refine (Own.step oJ (fun i hi => ?_) ?_).of_holds fun S hS => ⟨S, .refl _, ?_⟩
      · unfold cloMem; rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
      · same_heap
      · obtain rfl := T.isNil_iff.mp h
        exact holds_nil' hS
  · rw [h] at er; cases er

end MiniRust.VGTest.SB0002
