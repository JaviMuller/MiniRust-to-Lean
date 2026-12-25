import MiniRustTools.Types.BoxSide
import MiniRustTools.Closures.Closure
import SB0002.SplitBase
import SB0002.SplitTactic
import MiniRustTools.Speed.Stage

/-! SB-0002: from the start to the first `is_none`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known MiniRust.Simps.Sublist
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`split` from its start to the return of the first `is_none`**. -/
abbrev spl_enter_G : Prop :=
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
    (o0 : Own c pre pre es)
    {cap : Int}
    {pv pl pr : Option (Nat × Int)}
    {n w : Int}
    {vT : Val BasicMemory}
    (tT : TypedH pre ropeTy vT (nodeB cap pv n pl pr w))
    (hl : BoxTarget 48 pre pl)
    (i : Int)
    (hi0 : 0 ≤ i)
    (hi1 : i < OBJECT_BYTES_SUP)
    (r : Nat)
    (raddr x0 x1 x2 : Int)
    (acc : List Access)
    (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory))
    (nb : BbName)
    (ub : Option BbName)
    (ch : Nat)
    (out : String)
    (h0 : LocalAddr x0 8 96)
    (h1 : LocalAddr x1 8 48)
    (h2 : LocalAddr x2 8 8),
    Reaches o (At1 prog gp fp vp ns c pre es (nodeB cap pv n pl pr w) i pl.isNone cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 96 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(nodeB cap pv n pl pr w).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Spl.Rope_split ns) 104 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)

noncomputable def spl_enter_1 : Stage spl_enter_G := by
  stage =>
    intro o prog gp fp vp ns hb hp nI bI pI eI c pre es o0 cap pv pl pr n w vT tT hl i hi0 hi1 r raddr x0 x1 x2 acc cf callers nb ub ch out h0 h1 h2
    have fI := bI.Option_is_none; have qI := pI.Option_is_none; rw [eI] at fI qI
    minirust_open hb hp
    have h1' := h1
    have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxIsNone_summary o prog gp fp vp nI 48 bI pI (by decide) pl pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 8 .Stack
        (vecHdr cap (vecPtr 1 pv) n) (optPtrBytes pr ++ (u64Bytes w).toList)
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hpl⟩ := optPtr_eight pl
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hpr⟩ := optPtr_eight pr
    simp only [nodeB, vecHdr, hpv, hpl, hpr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.cast_ofNat] at tT sL
    have ez : (if pl.isSome then (0 : UInt8) else 1) = if pl.isNone then 1 else 0 := by cases pl <;> rfl
    simp only [ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, ez] at sL
    minirust_facts
    simp only [nodeB, vecHdr, hpv, hpl, hpr, callFrame2, soloMachine, u64Bytes, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    iterate 5 (iterate 8 minirust_step; dedup_facts)


noncomputable def spl_enter_2 : Stage spl_enter_1.1 := by
  stage =>
    stage_intro spl_enter_1
    iterate 5 (iterate 8 minirust_step; dedup_facts)


noncomputable def spl_enter_3 : Stage spl_enter_2.1 := by
  stage =>
    stage_intro spl_enter_2
    minirust_steps_to [OptBoxIsNone.Option_is_none]
    dedup_facts


noncomputable def spl_enter_4 : Stage spl_enter_3.1 := by
  stage =>
    stage_intro spl_enter_3
    pack_ok hA


theorem spl_enter_5e : spl_enter_4.1 := by
  stage_intro spl_enter_4
  minirust_call' sL entering 2
  check_ok
  clear sL tT
  try norm_goal
  refine Reaches.here (M := BasicMemory) ?_
  apply At1.intro (hA := hA)
  case h =>
    simp only [splMem, splFr, soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray]
    rfl
  case hb => simp only [nodeB, vecHdr, hpv, hpl, hpr, u64Bytes, List.cons_append, List.nil_append]
  case hJ => assumption
  case hQ => rfl
  case own =>
    refine Own.step o0 (fun i hi => List.getElem?_append_left hi) ?_
    refine SameHeap.trans (Y := pre ++ []) (by rw [List.append_nil]; exact .refl _) ?_
    simp only [splMem]
    same_heap2
  case h3 => local_facts
  case h4 => local_facts

/-- The theorem. -/
theorem spl_enter : spl_enter_G :=
  spl_enter_1.2 (spl_enter_2.2 (spl_enter_3.2 (spl_enter_4.2 spl_enter_5e)))

end MiniRust.VGTest.SB0002
