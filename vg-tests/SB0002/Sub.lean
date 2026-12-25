import MiniRustTools.Types.BoxSide
import MiniRustTools.Calls.HeapSplit
import MiniRustTools.Types.Append
import SB0002.Base
import MiniRustTools.Speed.Stage
import SB0002.Values

/-! SB-0002: `vec_subrange`, a round with room in the buffer. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
-- the linter visits a proof term without its sharing: it does not end on a proof of this size
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

abbrev rangeFs : List (Nat × Ty) := [(0, Ty.Int { signed := .Unsigned, size := 8 }), (8, Ty.Int { signed := .Unsigned, size := 8 })]

/-- The library's functions that `vec_subrange` calls. -/
structure SubLib (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (ns : Sub.Names)
    (nV : VecNew.Names) (nI : IterIntoIter.Names) (nR : RangeNext.Names) (nX : VecIndex.Names) (nP : VecPush.Names) : Prop where
  bV : VecNew.Body prog nV 1
  pV : VecNew.Ptrs fp nV
  eV : nV.Vec_new = ns.Vec_new
  bI : IterIntoIter.Body prog nI rangeFs 16 8
  pI : IterIntoIter.Ptrs fp nI
  eI : nI.Range_into_iter = ns.Range_into_iter
  bR : RangeNext.Body prog nR
  pR : RangeNext.Ptrs fp nR
  eR : nR.range_next = ns.range_next
  bX : VecIndex.Body prog nX (.Int ⟨.Unsigned, 1⟩) 1 1
  pX : VecIndex.Ptrs fp nX
  eX : nX.Vec_index = ns.Vec_index
  bP : VecPush.Body prog nP (.Int ⟨.Unsigned, 1⟩) 1 1 1 1
  pP : VecPush.Ptrs fp nP
  eP : nP.Vec_push = ns.Vec_push

/-! ## The loop -/

/-- The addresses of the locals that live as long as the loop. -/
structure SubAddrs where
  (x0 x1 x2 x3 a11 a16 a17 a4 a5 a6 a10 : Int)
structure SubAddrs.Ok (a : SubAddrs) : Prop where
  h0 : LocalAddr a.x0 8 24
  h1 : LocalAddr a.x1 8 8
  h2 : LocalAddr a.x2 8 8
  h3 : LocalAddr a.x3 8 8
  h11 : LocalAddr a.a11 1 0
  h16 : LocalAddr a.a16 8 8
  h17 : LocalAddr a.a17 1 0
  h4 : LocalAddr a.a4 8 24
  h5 : LocalAddr a.a5 1 0
  h6 : LocalAddr a.a6 8 16
  h10 : LocalAddr a.a10 8 16

/-- No allocation of `J` is live. -/
def AllDead (J : List Allocation) : Prop := ∀ a ∈ J, a.live = false

theorem AllDead.nil : AllDead [] := by intro a h; cases h
theorem AllDead.cons {x : Allocation} {J : List Allocation} (hx : x.live = false) (h : AllDead J) : AllDead (x :: J) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hx
  · exact h a ha
theorem AllDead.app {I J : List Allocation} (h : AllDead I) (h' : AllDead J) : AllDead (I ++ J) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact h' a ha
theorem AllDead.of_junk {J : List Allocation} (h : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : AllDead J := fun a ha => (h a ha).1

/-- `AllDead` of a list of known shape. -/
macro "dead_parts" : tactic => `(tactic| repeat' with_reducible (first
  | exact AllDead.nil
  | assumption
  | (refine AllDead.app ?_ ?_)
  | (refine AllDead.cons rfl ?_)
  | (refine AllDead.of_junk ?_; assumption)))

theorem split_here {α : Type} (x : α) (l : List α) : x :: l = [] ++ x :: l := rfl
theorem split_cons {α : Type} {x y : α} {l m n : List α} (h : l = m ++ y :: n) : x :: l = (x :: m) ++ y :: n := by rw [h]; rfl
theorem split_app {α : Type} {y : α} {k l m n : List α} (h : l = m ++ y :: n) : k ++ l = (k ++ m) ++ y :: n := by rw [h, List.append_assoc]

/-- The machine at the loop's head, with the range `i..e` left; `H` is the header of `result`, its buffer is in `Tl`. -/
def subHead (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Sub.Names) (P : List Allocation) (a : SubAddrs) (kx : Nat) (ax s e i : Int)
    (B16 H : Bytes) (J1 J2 Tl : List Allocation) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (c : Nat) : Machine BasicMemory :=
  soloMachine prog gp fp vp
    (P ++ ⟨Array.replicate 24 .Uninit, a.x0, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ax).toArray, a.x1, 8, .Stack, true, ()⟩ ::
      ⟨u64Bytes s, a.x2, 8, .Stack, true, ()⟩ :: ⟨u64Bytes e, a.x3, 8, .Stack, true, ()⟩ :: ⟨#[], a.a11, 1, .Stack, true, ()⟩ ::
      ⟨B16.toArray, a.a16, 8, .Stack, true, ()⟩ :: ⟨#[], a.a17, 1, .Stack, true, ()⟩ :: ⟨H.toArray, a.a4, 8, .Stack, true, ()⟩ ::
      (J1 ++ ⟨#[], a.a5, 1, .Stack, true, ()⟩ :: ⟨u64Bytes s ++ u64Bytes e, a.a6, 8, .Stack, true, ()⟩ ::
        (J2 ++ ⟨u64Bytes i ++ u64Bytes e, a.a10, 8, .Stack, true, ()⟩ :: Tl)))
    acc
    ({ func := Sub.translation_vec_subrange ns
       locals := [(⟨0⟩, ⟨a.x0, some (⟨P.length⟩, ())⟩), (⟨1⟩, ⟨a.x1, some (⟨P.length + 1⟩, ())⟩), (⟨2⟩, ⟨a.x2, some (⟨P.length + 2⟩, ())⟩),
         (⟨3⟩, ⟨a.x3, some (⟨P.length + 3⟩, ())⟩), (⟨11⟩, ⟨a.a11, some (⟨P.length + 4⟩, ())⟩), (⟨16⟩, ⟨a.a16, some (⟨P.length + 5⟩, ())⟩),
         (⟨17⟩, ⟨a.a17, some (⟨P.length + 6⟩, ())⟩), (⟨4⟩, ⟨a.a4, some (⟨P.length + 7⟩, ())⟩), (⟨5⟩, ⟨a.a5, some (⟨P.length + (J1.length + 8)⟩, ())⟩),
         (⟨6⟩, ⟨a.a6, some (⟨P.length + (J1.length + 9)⟩, ())⟩), (⟨10⟩, ⟨a.a10, some (⟨P.length + (J1.length + (J2.length + 2) + 8)⟩, ())⟩)]
       stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
       next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c

/-- The index of the buffer behind the dead allocations `I` of the tail. -/
abbrev bufIx (P J1 J2 I : List Allocation) : Nat := P.length + (J1.length + (J2.length + (I.length + 1) + 2) + 8)

/-- A machine at the loop's head, from its list of allocations: which part of it is the buffer, and that the header's pointer is its position. -/
theorem sub_close {prog gp fp vp ns P a kx ax s e i B16 J1 J2 acc cf callers nb ub r raddr out c} {M : Machine BasicMemory} {T I I' : List Allocation} {N : Allocation}
    {k : Nat} {an : Int} {cq ln} (e1 : M = subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr cq (ptrBytes k an) ln) J1 J2 T acc cf callers nb ub r raddr out c)
    (e2 : T = I ++ N :: I') (e3 : k = bufIx P J1 J2 I) :
    M = subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr cq (ptrBytes (bufIx P J1 J2 I) an) ln) J1 J2 (I ++ N :: I') acc cf callers nb ub r raddr out c := by
  subst e2 e3; exact e1

/-- `subHead` with a buffer: `m` elements in a buffer `d` of capacity `cap`. -/
def SubSome (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Sub.Names) (P : List Allocation) (a : SubAddrs) (kx : Nat) (ax s e i : Int)
    (J1 J2 : List Allocation) (cap m : Nat) (d : Bytes) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (B16 : Bytes) (ad : Int) (I I' : List Allocation) (acc : List Access) (c : Nat), B16.length = 8 ∧ LocalAddr ad 1 d.length ∧ AllDead I ∧ AllDead I' ∧
    M = subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr cap (ptrBytes (bufIx P J1 J2 I) ad) m) J1 J2
      (I ++ ⟨d.toArray, ad, 1, .Heap, true, ()⟩ :: I') acc cf callers nb ub r raddr out c

theorem eight' {l : Bytes} (h : l.length = 8) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, l = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

/-- The source buffer, and the result's, at a call. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine VecBuf.append ?_ _; assumption))
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      (try unfold bufIx)
      refine ⟨by omega, by omega, ?_, by assumption, by omega⟩
      minirust_lookup
      (try rfl)
      done))
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      exact TypedAt.int _ (it := ⟨.Unsigned, 1⟩) (encodeInt_u8 (by assumption) (by assumption)) (by decide)))





/-- A statement about the machines reached, by any property `R` that it implies. -/
theorem reaches_gen {o : Oracle} {Q : Machine BasicMemory → Prop} {F : Outcome → Machine BasicMemory → Prop} {m : Machine BasicMemory}
    (h : ∀ R : Machine BasicMemory → Prop, (∀ M, Q M → R M) → Reaches o R F m) : Reaches o Q F m := h Q fun _ h => h

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Sub.Names} {nV nI nR nX nP} (lib : SubLib prog fp ns nV nI nR nX nP)
    (hb : Sub.Body prog ns) (hp : Sub.Ptrs fp ns) (P : List Allocation) (a : SubAddrs) (ha : a.Ok) (kx : Nat) (ax : Int) (kd : AllocationKind) (dr : Bytes)
    (cS n kb : Nat) (ab : Int) (D : Bytes) (hX : P[kx]? = some ⟨(vecHdr cS (vecPtr 1 (some (kb, ab))) n ++ dr).toArray, ax, 8, kd, true, ()⟩)
    (hax : BoxAddr ax (24 + dr.length)) (hB : VecBuf 1 1 P cS (some (kb, ab)) D) (hnc : n ≤ cS)
    (s e i x : Int) (h0i : 0 ≤ i) (hie : i < e) (hen : e ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ e) (hx0 : 0 ≤ x) (hx1 : x < 256) (hL : (D.drop i.toNat).take 1 = u8B x)
    (J1 J2 : List Allocation) (d1 : AllDead J1) (d2 : AllDead J2) (B16 : Bytes) (l16 : B16.length = 8) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (c : Nat)

include lib hb hp ha hX hax hB hnc h0i hie hen hs0 hs1 hx0 hx1 hL d1 d2 l16

/-- **One round, with room in the buffer.** -/
theorem sub_push (cap m : Nat) (d : Bytes) (ad : Int) (I I' : List Allocation) (d3 : AllDead I) (d4 : AllDead I') (hmc : m < cap) (c1 : 1 * cap ≤ I64_MAX)
    (c3 : LocalAddr ad 1 d.length) (c4 : d.length = 1 * cap) :
    Reaches o (SubSome prog gp fp vp ns P a kx ax s e (i + 1) J1 J2 cap (m + 1) (d.take m ++ (u8B x ++ d.drop (m + 1))) cf callers nb ub r raddr out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (subHead prog gp fp vp ns P a kx ax s e i B16 (vecHdr cap (ptrBytes (bufIx P J1 J2 I) ad) m) J1 J2
        (I ++ ⟨d.toArray, ad, 1, .Heap, true, ()⟩ :: I') acc cf callers nb ub r raddr out c) := by
  obtain ⟨x0, x1, x2, x3, a11, a16, a17, a4, a5, a6, a10⟩ := a
  obtain ⟨h0, h1, h2, h3, h11, h16, h17, h4, h5, h6, h10⟩ := ha
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := eight' l16
  clear l16
  obtain ⟨bV, pV, eV, bI, pI, eI, bR, pR, eR, bX, pX, eX, bP, pP, eP⟩ := lib
  have fR := bR.range_next; have qR := pR.range_next; rw [eR] at fR qR
  have fX := bX.Vec_index; have qX := pX.Vec_index; rw [eX] at fX qX
  have fP := bP.Vec_push; have qP := pP.Vec_push; rw [eP] at fP qP
  minirust_open hb hp
  have hkx := List.lt_length_of_getElem?_some hX
  have c0 : 0 < cap := by omega
  have hcS : (cS : Int) ≤ I64_MAX := by have := hB.le; omega
  obtain ⟨-, -, hkb, hbA, hbD⟩ := id hB
  have hkbl := List.lt_length_of_getElem?_some hkb
  have hDi : i + 1 ≤ ((D.length : Nat) : Int) := by omega
  have hsz : ((d.take m ++ (u8B x ++ d.drop (m + 1))) : Bytes).length = d.length := by simp; omega
  have hT := fun A => TypedAt.int A (it := ⟨.Unsigned, 1⟩) (encodeInt_u8 hx0 hx1) (by decide)
  have sR := rangeNext_some_summary o prog gp fp vp nR bR pR i e h0i (by omega) hie
  have sX := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp nX (.Int ⟨.Unsigned, 1⟩) 1 1 bX pX rfl (by decide) (by decide) (.inl rfl)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx ax kd [] dr kb ab cS n i D
  have sP := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecPush_summary o prog gp fp vp nP (.Int ⟨.Unsigned, 1⟩) 1 1 bP pP rfl (by decide) (by decide) (.inl rfl) (.Int x) (u8B x) rfl (by decide)
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' (P.length + 7) a4 .Stack [] [] (bufIx P J1 J2 I) ad cap m d
  have hbox : BoxAddr a4 24 := h4
  refine reaches_gen fun R hR => ?_
  quiet =>
  unfold subHead
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.append_toArray, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Nat.cast_one, Int.one_mul, Nat.one_mul, Int.add_zero,
    List.toList_toArray, List.cons_append, Nat.cast_ofNat, rangeNextFrame] at sR sX sP hX
  minirust_facts
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_walk_at [RangeNext.range_next] sR entering 2
  check_ok
  minirust_walk_at [VecIndex.Vec_index] sX entering 3
  check_ok
  minirust_walk_at [VecPush.Vec_push] sP entering 3
  check_ok
  minirust_walk_to_block 3 0
  refine Reaches.here (M := BasicMemory) ?_
  refine hR _ ?_
  clear hR
  unfold SubSome subHead
  simp only [soloMachine, vecHdr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast]
  refine ⟨?zb, ad, I, I' ++ ?zj, ?zac, ?zch, ?zlb, ?zln, d3, ?zdd, ?zeq⟩
  case zeq => with_reducible rfl
  case zlb => rfl
  case zln =>
    refine ⟨c3.1, c3.2.1, ?_⟩
    have h2 := c3.2.2
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  case zdd => dead_parts

end

end MiniRust.VGTest.SB0002
