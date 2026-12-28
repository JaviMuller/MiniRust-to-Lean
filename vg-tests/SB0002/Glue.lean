import MiniRustTools.Speed.ProgramDefs
import MiniRustStd.Drop.BoxGlue
import MiniRustStd.Option.Box
import MiniRustTools.Closures.Closure
import SB0002.Base
import SB0002.Values

/-! SB-0002: the translation, its drop glue, and the statements of `clone`, `split`, `concat` and `delete`. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A fact about the numbers of a layout. -/
local macro "minirust_num" : tactic => `(tactic| first | decide | (dsimp only <;> decide) | (simp only [ElemAlign]; decide))

minirust_program_defs program from "program.json"
minirust_generic_library_in program from "program.json" fn 4 is DropFields3
minirust_generic_library_in program from "program.json" fn 8 is DropOptBox
minirust_generic_library_in program from "program.json" fn 19 is DropBox
minirust_generic_library_in program from "program.json" fn 9 is DropVec
minirust_generic_library_in program from "program.json" fn 43 is DropSliceNop

/-- **The drop glue of the translation**, for a rope of any shape. -/
theorem ropeGlue {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) :
    RopeGlue o program gp fp vp ⟨4⟩ ⟨8⟩ ⟨19⟩ ⟨9⟩ := by
  have hv : ∀ v, DropsV o program gp fp vp ⟨9⟩ 24 (vecR v) := fun v =>
    DropsV.vec program.DropVec_body (DropVec.ptrs_of_fns program.DropVec_body hfn) (by minirust_num) (by minirust_num) (by minirust_num)
      (DropsSliceV.nop program.DropSliceNop_body (DropSliceNop.ptrs_of_fns program.DropSliceNop_body hfn) rfl (by minirust_num)
        (by minirust_num) (by minirust_num) fun _ _ => noIds_int)
  have key : ∀ t : T, DropsV o program gp fp vp ⟨8⟩ 8 (optR t) ∧ DropsV o program gp fp vp ⟨4⟩ 48 (ropeR t) ∧
      (t.isNil = false → DropsV o program gp fp vp ⟨19⟩ 8 (optR t)) := by
    intro t
    induction t with
    | nil =>
      refine ⟨DropsV.optBox_none program.DropOptBox_body (DropOptBox.ptrs_of_fns program.DropOptBox_body hfn), ?_, fun h => by cases h⟩
      intro _ _ _ _ _ _ _ _ _ _ _ h
      exact h.elim
    | node l r v w hl hr =>
      have hn : DropsV o program gp fp vp ⟨4⟩ 48 (ropeR (.node l r v w)) := by
        rw [ropeR]
        refine DropsV.struct (xs := [⟨⟨24, kidTy, optR l⟩, some ⟨8⟩⟩, ⟨⟨32, kidTy, optR r⟩, some ⟨8⟩⟩, ⟨⟨0, vecTy, vecR v⟩, some ⟨9⟩⟩,
            ⟨⟨40, u64Ty, fun _ ids bs => ids = [] ∧ bs = (u64Bytes w).toList⟩, none⟩])
          (glue_fields3 program.DropFields3_body (DropFields3.ptrs_of_fns program.DropFields3_body hfn)
            ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩ ⟨by decide, by decide, _, rfl⟩
            (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num) (by minirust_num)) ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨(optR_good l).local_, hl.1, by minirust_num, by minirust_num⟩, ⟨(optR_good r).local_, hr.1, by minirust_num, by minirust_num⟩,
          ⟨(vecR_good v).local_, hv v, by minirust_num, by minirust_num⟩, ⟨(weight_good w).local_, fun _ _ _ h => h.1⟩⟩
      have hb : DropsV o program gp fp vp ⟨19⟩ 8 (optR (.node l r v w)) := by
        rw [ropeR] at hn
        rw [optR]
        exact DropsV.box program.DropBox_body (DropBox.ptrs_of_fns program.DropBox_body hfn) rfl (by minirust_num) (by minirust_num) hn
      refine ⟨?_, hn, fun _ => hb⟩
      rw [optR] at hb ⊢
      exact DropsV.optBox_some program.DropOptBox_body (DropOptBox.ptrs_of_fns program.DropOptBox_body hfn) (by minirust_num) hb
  exact ⟨hv, fun t => (key t).1, fun t => (key t).2.1, fun t => (key t).2.2⟩



/-- `Rope::delete` as the entry function uses it. -/
def DelSummary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Del.Names) (nl : Nat) : Prop :=
  ∀ (t : T) (i n : Nat), t.Wf → t.str.length < TWO_POW_31 → i + n ≤ t.str.length →
    ∀ (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (b : Bytes) (ids : List Nat),
      pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 48 → ropeR t pre ids b →
    ∀ (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String),
      pre.length = k → kx ≠ r → RetSlot pre r raddr 48 8 → LocalAddr raddr 8 48 → LocalAddr x0 8 48 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      Reaches o (CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(ropeR (t.del i n), bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩])
          acc (callFrame3 (Del.Rope_delete ns) nl k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out ch)

end MiniRust.VGTest.SB0002

/-! The statements of `concat` and `split`, and pairs of ropes. -/
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev pairTy : Ty := .Tuple [(0, ropeTy), (48, ropeTy)] ⟨96, 8, none⟩ none

/-- `(Rope, Rope)` by its two halves. -/
theorem pair_typed {A : List Allocation} {v1 v2 : Val BasicMemory} {b1 b2 : Bytes} (h1 : TypedAt A ropeTy v1 b1) (h2 : TypedAt A ropeTy v2 b2)
    (l1 : b1.length = 48) (l2 : b2.length = 48) : TypedAt A pairTy (.Tuple [v1, v2]) (b1 ++ b2) := by
  have s : ropeTy.sizeN = 48 := rfl
  refine TypedAt.tuple (by simp [l1, l2]; rfl) (FieldsAt.cons h1 rfl ?_ ?_ (FieldsAt.cons h2 rfl ?_ ?_ trivial)) ?_
  · simp [l1, l2]; decide
  · change List.take 48 (List.drop 0 (b1 ++ b2)) = b1
    rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · simp [l1, l2]; decide
  · change List.take 48 (List.drop 48 (b1 ++ b2)) = b2
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  · intro i hi hf
    rw [List.length_append, l1, l2] at hi
    exfalso
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false, s] at hf
    omega

/-- **The statement of `concat`** for the ropes `a` and `b`. -/
def Concats (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Cat.Names) (a b : T) : Prop :=
  ∀ (pre : List Allocation) (c : List Nat) (b1 b2 : Bytes), Holds pre [(ropeR a, b1), (ropeR b, b2)] c → c.Nodup →
    (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 48 8 → LocalAddr raddr 8 48 → LocalAddr x0 8 48 → LocalAddr x1 8 48 → LocalAddr x2 8 48 →
      Reaches o (CallExitO prog gp fp vp c pre r raddr (fun bs es => es = [(ropeR (a.cat b), bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩, ⟨b2.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (Cat.Rope_concat ns) 17 k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)

/-- The frame of a call of `split`. -/
abbrev splitFrame (f : Function) (k : Nat) (x0 x1 x2 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  callFrame2 f 104 k x0 x1 x2 nb ub r raddr

/-- **The statement of `split`** (the function `f`) for the rope `t`. -/
def Splits (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (t : T) : Prop :=
  ∀ (i : Nat), i ≤ t.str.length → ∀ (pre : List Allocation) (c : List Nat) (b : Bytes), Holds pre [(ropeR t, b)] c → c.Nodup →
    (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 96 8 → LocalAddr raddr 8 96 → LocalAddr x0 8 96 → LocalAddr x1 8 48 → LocalAddr x2 8 8 →
      Reaches o (CallExitO prog gp fp vp c pre r raddr
          (fun bs es => ∃ b1 b2, bs = b1 ++ b2 ∧ es = [(ropeR (t.split i).1, b1), (ropeR (t.split i).2, b2)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 96 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨b.toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc (splitFrame f k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)

end MiniRust.VGTest.SB0002

/-! Calls that take owned values, and the values' bytes. -/
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV LocalV GoodV)

/-- **A call that takes the values `es`** and writes its result to the local `r`: what the callee needs, and the memory after it. -/
theorem Own.owned {c : List Nat} {pre X : List Allocation} {es fs : List (RepV × Bytes)} (h : Own c pre X (es ++ fs)) :
    ∃ c', Holds X es c' ∧ c'.Nodup ∧ (∀ i ∈ c', ∀ a, X[i]? = some a → a.kind = .Heap) ∧
      ∀ {r : Nat} {x y : Allocation} {M : List Allocation} {gs : List (RepV × Bytes)}, pre.length ≤ r → X[r]? = some x → x.kind = .Stack → y.kind = .Stack →
        LeftOwn c' (X.set r y) M gs →
        ∃ X' J, M = X' ++ J ∧ (∃ c'', Seg c'' 0 (X.set r y) X') ∧ NoStack J ∧ Own c pre (X' ++ J) (gs ++ fs) := by
  obtain ⟨c', g1, g2, g3, g4⟩ := h.call
  refine ⟨c', g1, g2, g3, fun {r x y M gs} hr hx hxk hy hL => ?_⟩
  have ho := g4 _ _ _ (getElem?_set_lt hr y) (SameHeap.set hx hxk hy) hL
  obtain ⟨p, hl, -⟩ := hL
  have hne : ∀ i ∈ c', r ≠ i := by
    rintro i hi rfl
    have := g3 r hi _ hx; rw [hxk] at this; cases this
  obtain ⟨X', J, rfl, e1, e2⟩ := hl.seg (fun i hi a ha => g3 i hi a (by rwa [List.getElem?_set_ne (hne i hi)] at ha))
    (fun i hi => by rw [List.length_set]; exact g1.lt i hi)
  exact ⟨X', J, rfl, ⟨c', e1⟩, e2, ho⟩

/-- One of the values. -/
theorem Own.has {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) {e : RepV × Bytes} (he : e ∈ es) : ∃ ids, e.1 X ids e.2 := by
  obtain ⟨S, h⟩ := h
  replace h := h.holds
  induction es generalizing S with
  | nil => simp at he
  | cons f es ih =>
    obtain ⟨i, j, -, -, h1, h2⟩ := h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨i, h1⟩
    · exact ih he j h2

/-- The caller's memory in the function's memory. -/
theorem Own.seg {c : List Nat} {pre A B : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre (A ++ B) es) (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap)
    (hl : A.length = pre.length) : Seg c 0 pre A := by
  obtain ⟨S, h⟩ := h
  refine ⟨hl, fun i hi hc => ?_, fun i hc => ?_⟩
  · rw [Nat.zero_add] at hc
    have := h.keep i hi hc
    rwa [List.getElem?_append_left (by omega)] at this
  · rw [Nat.zero_add] at hc
    refine ⟨hh i hc, fun a ha => h.heap i hc a ?_⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha

open Lean Elab Tactic Meta in
/-- `own_call o k`: at a callee's entry with `k` allocations, the values that `o` owns, in the caller's memory. -/
elab "own_call " o:ident ppSpace k:num : tactic => do
  evalTactic (← `(tactic| minirust_split_allocs $k))
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_call: no memory in the goal"
    let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_call: the memory is not a list"
    unless Z.isAppOfArity ``HAppend.hAppend 6 do throwError "own_call: no entry allocations"
    let Zs ← Term.exprToSyntax Z.appFn!.appArg!
    evalTactic (← `(tactic| (
      replace $o := Own.step (Y := $Zs) $o (fun i hi => ?hk) ?hs
      case hs => first | same_heap | (refine SameHeap.trans (Y := _ ++ []) (by rw [List.append_nil]; exact .refl _) ?_; same_heap)
      case hk => first | rfl | exact List.getElem?_append_left hi | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]))))

end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)

theorem Own.typed {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (t : T) (b : Bytes) (hO : Ok t) (he : (ropeR t, b) ∈ es) :
    ∃ v, TypedH X ropeTy v b := by
  obtain ⟨_, h⟩ := h.has he
  exact ropeR_typed h hO
theorem Own.len48 {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) (t : T) (b : Bytes) (he : (ropeR t, b) ∈ es) : b.length = 48 := by
  obtain ⟨_, h⟩ := h.has he
  exact ropeR_length h

theorem pair_typedH {X : List Allocation} {v1 v2 : Val BasicMemory} {b1 b2 : Bytes} (h1 : TypedH X ropeTy v1 b1) (h2 : TypedH X ropeTy v2 b2)
    (l1 : b1.length = 48) (l2 : b2.length = 48) : ∃ v, TypedH X pairTy v (b1 ++ b2) :=
  TypedH.of_at fun Z hZ => ⟨_, pair_typed (h1.at hZ) (h2.at hZ) l1 l2⟩

theorem Ok.split {t : T} {i : Nat} (h : Ok t) (hi : i ≤ t.str.length) : Ok (t.split i).1 ∧ Ok (t.split i).2 := by
  obtain ⟨a1, a2, a3, a4⟩ := h.1.split hi
  have := h.2
  refine ⟨⟨a1, ?_⟩, a2, ?_⟩
  · rw [a3, List.length_take]; omega
  · rw [a4, List.length_drop]; omega

end MiniRust.VGTest.SB0002

/-! Boxes and ropes taken apart. -/
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The owned rope `node l r v w`: its fields. -/
theorem Own.fields {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {l r : T} {v : List Int} {w : Nat} {b : Bytes}
    (h : Own c pre X ((ropeR (.node l r v w), b) :: es)) :
    ∃ (cap : Nat) (pv pl pr : Option (Nat × Int)), b = nodeB cap pv v.length pl pr w ∧ VecOk cap pv v.length ∧
      pl.isNone = l.isNil ∧ pr.isNone = r.isNil ∧ BoxTarget 48 X pl ∧ BoxTarget 48 X pr ∧
      Own c pre X ((optR l, optPtrBytes pl) :: (optR r, optPtrBytes pr) :: (vecR v, vecHdr cap (vecPtr 1 pv) v.length) :: es) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨i, j, rfl, -, h1, h2⟩ := h.holds
  obtain ⟨cap, pv, pl, pr, il, ir, iv, e1, e2, e3, e4, e5, e6, rfl, g1, g2, g3⟩ := rope_bytes h1
  exact ⟨cap, pv, pl, pr, e1, e2, e5, e6, e3, e4, il ++ (ir ++ iv) ++ j, h.len, h.clt, h.keep, h.live, h.nodup, h.src, h.heap, h.heapS,
    il, _, List.append_assoc .., optR_good l, g1, ir, _, List.append_assoc .., optR_good r, g2, iv, j, rfl, vecR_good v, g3, h2⟩

/-- No child: nothing is owned. -/
theorem Own.noChild {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {b : Bytes} (h : Own c pre X ((optR .nil, b) :: es)) : Own c pre X es :=
  h.of_holds fun S hS => ⟨S, .refl _, (holds_nil hS).2⟩

/-- The empty `Vec` owns nothing. -/
theorem Own.noVec {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {cap : Nat} {b : Bytes}
    (h : Own c pre X es) (hb : b = vecHdr 0 (vecPtr 1 none) 0) : Own c pre X ((vecR [], b) :: es) :=
  h.of_holds fun S hS => ⟨S, .refl _, by rw [hb]; exact holds_vecNew hS⟩

/-- A box is its allocation and the rope in it. -/
theorem Own.unbox {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {t : T} {p : Option (Nat × Int)} (ht : t.isNil = false)
    (h : Own c pre X ((optR t, optPtrBytes p) :: es)) :
    ∃ k a d, optPtrBytes p = ptrBytes k a ∧ BoxAddr a 48 ∧ d.length = 48 ∧ X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ ∧
      Own c pre X ((cellR k a d, []) :: (ropeR t, d) :: es) := by
  cases t with
  | nil => cases ht
  | node l r v w =>
    obtain ⟨S, h⟩ := h
    obtain ⟨k, a, d, e1, e2, e3, h'⟩ := holds_box h.holds
    have hk : X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ := by obtain ⟨_, _, -, -, h1, -⟩ := h'; exact h1.2
    exact ⟨k, a, d, e1, e2, e3, hk, S, h.len, h.clt, h.keep, h.live, h.nodup, h.src, h.heap, h.heapS, h'⟩

/-- **`Box::drop`** of an emptied box in the local `kx`: the memory `M` after it, its shape, what is owned, and the call. -/
theorem Own.free {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {nB : BoxDrop.Names} (bB : BoxDrop.Body prog nB 48 ropeTy) (pB : BoxDrop.Ptrs fp nB)
    {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} {k : Nat} {a : Int} {d : Bytes}
    (h : Own c pre X ((cellR k a d, []) :: es)) (hd : d.length = 48) (ha : BoxAddr a 48) {kx : Nat} {ax : Int}
    (hX : X[kx]? = some ⟨(ptrBytes k a).toArray, ax, 8, .Stack, true, ()⟩) (hax : BoxAddr ax 8) :
    ∃ M, (∃ c', Seg c' 0 X M) ∧ (∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (M ++ J) es) ∧
      ∀ (n r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String), X.length = n → RetSlot X r raddr 0 1 → LocalAddr raddr 1 0 →
        LocalAddr x0 1 0 → LocalAddr x1 8 8 → kx ≠ r →
        Reaches o (CallExit prog gp fp vp M r raddr 1 #[] cf callers nb out)
          (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
          (soloMachine prog gp fp vp
            (X ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
            acc (callFrame1 (BoxDrop.Box_drop nB 48 ropeTy) 10 n x0 x1 nb ub r raddr :: cf :: callers) out ch) := by
  have hN : X[k]? = some ⟨d.toArray, a, 8, .Heap, true, ()⟩ := by obtain ⟨S, h⟩ := h; obtain ⟨_, _, -, -, h1, -⟩ := h.holds; exact h1.2
  have hkl := (List.getElem?_eq_some_iff.mp hN).1
  have hxk : kx ≠ k := by rintro rfl; rw [hX] at hN; cases hN
  obtain ⟨c', ⟨rfl, -⟩, -, -, g4, g5⟩ := h.dropped
  have e : killAll X [k] = X.set k ⟨d.toArray, a, 8, .Heap, false, ()⟩ := by
    apply List.ext_getElem?; intro i
    rw [killAll_getElem?]
    by_cases hi : k = i
    · subst hi; rw [List.getElem?_set_self hkl, hN]; simp
    · rw [List.getElem?_set_ne hi]; simp [Ne.symm hi]
  rw [e] at g4 g5
  refine ⟨_, ⟨_, g4⟩, g5, fun n r raddr x0 x1 acc cf callers nb ub ch out hn hs hr h0 h1 hne => ?_⟩
  have := boxDrop_summary o prog gp fp vp nB 48 ropeTy bB pB rfl (by decide) (by decide) k a d hd X n r raddr x0 x1 acc cf callers nb ub ch out
    kx ax 8 .Stack [] [] hn hs hr h0 h1 (by simpa using hX) rfl (by simpa using hax) hne hxk hN ha
  simpa using this

end MiniRust.VGTest.SB0002
