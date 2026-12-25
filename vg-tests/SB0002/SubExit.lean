import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Base
import SB0002.Sub
import SB0002.Values

/-! SB-0002: `vec_subrange`, after the last round. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open scoped MiniRust.Simps.Known
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem l24 {l : Bytes} (h : l.length = 24) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
    l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

/-- **After the last round**: the header of `result` is moved to the return place. `D1` holds the call's dead locals. -/
theorem sub_exit {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (a : SubAddrs) (ha : a.Ok) (kx : Nat) (ax : Int)
    (s e : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ e) (he : e < TWO_POW_63)
    (J1 J2 Tl : List Allocation) (d1 : AllDead J1) (d2 : AllDead J2) (B16 H : Bytes) (l16 : B16.length = 8) (lH : H.length = 24) {wH : Val BasicMemory} (tH : TypedH P vecT wH H) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (c : Nat)
    (hslot : RetSlot P r raddr 24 8) (hr : LocalAddr raddr 8 24) :
    Reaches o (fun M => ∃ (D1 D2 : List Allocation) (acc : List Access) (c : Nat), AllDead D1 ∧ AllDead D2 ∧ D1.length = J1.length + (J2.length + 11) ∧
        M = soloMachine prog gp fp vp (P.set r ⟨H.toArray, raddr, 8, .Stack, true, ()⟩ ++ (D1 ++ (Tl ++ D2))) acc
          ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (subHead prog gp fp vp ns P a kx ax s e e B16 H J1 J2 Tl acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, x2, x3, a11, a16, a17, a4, a5, a6, a10⟩ := a
  obtain ⟨h0, h1, h2, h3, h11, h16, h17, h4, h5, h6, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight' l16
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, rfl⟩ := l24 lH
  clear l16 lH
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  obtain ⟨bV, pV, eV, bI, pI, eI, bR, pR, eR, bX, pX, eX, bP, pP, eP⟩ := lib
  have fR := bR.range_next; have qR := pR.range_next; rw [eR] at fR qR
  minirust_open hb hp
  have sR := rangeNext_none_summary o prog gp fp vp nR bR pR e e (by omega) (by omega) (Int.le_refl _)
  refine reaches_gen fun R hR => ?_
  unfold subHead
  simp only [ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, rangeNextFrame] at sR
  quiet =>
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_walk_at [RangeNext.range_next] sR entering 2
  check_ok
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 60
  refine Reaches.here (M := BasicMemory) ?_
  refine hR _ ?_
  refine ⟨?z0 :: ?z1 :: ?z2 :: ?z3 :: ?z4 :: ?z5 :: ?z6 :: ?z7 :: (J1 ++ ?z8 :: ?z9 :: (J2 ++ [?z10])), ?d2, ?ac, ?ch, ?h1, ?h2, ?h3, ?eq⟩
  case eq =>
    simp only [soloMachine, List.append_assoc, List.cons_append, List.nil_append]
    with_reducible rfl
  case h1 => dead_parts
  case h2 => dead_parts
  case h3 => simp only [List.length_append, List.length_cons, List.length_nil]; omega

end MiniRust.VGTest.SB0002
