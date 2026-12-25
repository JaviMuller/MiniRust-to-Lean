import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Values

/-! SB-0002: `Rope::clone`, no left child. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

/-- **The left child is copied**: there is none. -/
theorem clo_left0 {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX) {l r' : T} {v : List Int} {w : Nat} (hO : Ok (.node l r' v w))
    {pre : List Allocation} {b : Bytes} {ids : List Nat} (hT : ropeR (.node l r' v w) pre ids b)
    (r : Nat) (raddr : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩) (hax : BoxAddr ax 48) (x0 x1 : Int) (acc : List Access) (c : Nat) (h0 : LocalAddr x0 8 48) (h1 : LocalAddr x1 8 8) (h : l.isNil = true) :
    Reaches o (At6 prog gp fp vp ns l pre kx ax cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 (Clo.Rope_clone ns) 16 pre.length x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  obtain ⟨cap, pv, pl, pr, il, ir, iv, rfl, ⟨c0, c1, a0, a1, n0, n1⟩, tl, tr, el, er, -, hTl, hTr, -⟩ := rope_bytes hT
  have hw : (w : Int) < OBJECT_BYTES_SUP := by have := hO.weight; have := hO.2; omega
  have hw0 : (0 : Int) ≤ w := by omega
  have hkx := List.lt_length_of_getElem?_some hX
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hpr⟩ := optPtr_eight pr
  simp only [nodeB, vecHdr, hpv, hpr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  clear hT
  rcases pl with _ | ⟨kl, al⟩
  · clear lib
    generalize (w : Int) = W at *
    simp only [optPtrBytes_none, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hX
    minirust_facts
    simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_walk_to_block 6 0
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨⟨x0, x1, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, optPtrBytes none, [], _, _, ?_, ?_, NoStack.nil, ?_, rfl⟩
    · constructor <;> (first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> assumption))
    · constructor <;> rfl
    · refine (Own.step (Own.nothing pre) (fun i hi => List.getElem?_append_left hi) ?_).of_holds fun S hS => ⟨S, .refl _, ?_⟩
      · refine SameHeap.trans (Y := pre ++ []) (by rw [List.append_nil]; exact .refl _) ?_
        same_heap
      · obtain rfl := T.isNil_iff.mp h
        exact holds_nil' hS
  · rw [h] at el; cases el

end MiniRust.VGTest.SB0002
