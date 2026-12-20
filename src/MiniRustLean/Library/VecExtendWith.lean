import MiniRustLean.Library.FromElem
import MiniRustLean.Proof.Compose
import MiniRustLean.Library.RangeNext

/-!
# `Vec::<i64>::extend_with`'s loop, in every program

`vec.extend_with(n, value)` (bundle `ExtendWith`, fn 74 of `rust/lib.json`, declared in
`Library/FromElem.lean`) reserves room for `n` elements, then writes `n - 1` clones of `value` in a
loop `for _ in 1..n` (pointer `ptr` in local 7, the length kept in a `SetLenOnDrop` in local 12,
the range in local 19), then the value itself, and stores the length back.

This module proves the loop. Its state at the head (block 7, statement 0) after `j` writes is
`EWInv`: the caller's and the frame's allocations `E` with five slots replaced (`ewUpd`: the buffer
`kb`, locals 7, 12, 19 and 25), followed by dead allocations. `extendWith_loop_step` is one
iteration (`Range::next` returns `Some`, `rangeNext_some`), `extendWith_loop_exit` the last call
(`None`, `rangeNext_none`) up to block 11, statement 4 (`EWEnd`), and `extendWith_loop` the whole
loop (`Reaches.cycleEx`, variant `n - j`).
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist

attribute [local minirust_simps] i64Data_length List.length_replicate

/-- `Range::next`'s side conditions: the range's slot through the loop's `set`s. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp (disch := first | omega | (simp only [List.length_set, List.length_append]; omega)) only
        [List.getElem?_append_left, List.getElem?_set_self, List.getElem?_set_ne]
      try rfl))

/-- `extend_with`'s frame at its loop head (block 7, statement 0): locals 0 to 3 (the return place,
`self`, `n`, `value`) and 20, 25, 26, 42 at `k` to `k + 7`; locals 7 (`ptr`), 12 (the
`SetLenOnDrop`), 15, 16 and 19 (the range) at `i7` to `i19`. -/
def extendWithLoopFrame (ns : ExtendWith.Names) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := ExtendWith.Vec_extend_with ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨20⟩, ⟨a20, some (⟨k + 4⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + 5⟩, ())⟩),
      (⟨26⟩, ⟨a26, some (⟨k + 6⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨k + 7⟩, ())⟩),
      (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨12⟩, ⟨a12, some (⟨i12⟩, ())⟩),
      (⟨15⟩, ⟨a15, some (⟨i15⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨i16⟩, ())⟩),
      (⟨19⟩, ⟨a19, some (⟨i19⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨7⟩
    next_stmt := 0
    extra := () }

/-- The five slots the loop changes, in the order the executor writes them. -/
def ewUpd (E : List Allocation) (kb i7 i12 i19 k5 : Nat) (B P S R D : Allocation) :
    List Allocation :=
  ((((E.set kb B).set i7 P).set i12 S).set i19 R).set k5 D

/-- One iteration's ten writes collapse to five. -/
theorem ewUpd_step (E : List Allocation) (kb i7 i12 i19 k5 : Nat)
    (h1 : kb ≠ i7) (h2 : kb ≠ i12) (h3 : kb ≠ i19) (h4 : kb ≠ k5) (h5 : i7 ≠ i12) (h6 : i7 ≠ i19)
    (h7 : i7 ≠ k5) (h8 : i12 ≠ i19) (h9 : i12 ≠ k5) (h10 : i19 ≠ k5)
    (B P S R D R' D' B' P' S' : Allocation) :
    (((((ewUpd E kb i7 i12 i19 k5 B P S R D).set i19 R').set k5 D').set kb B').set i7 P').set i12 S'
      = ewUpd E kb i7 i12 i19 k5 B' P' S' R' D' := by
  apply List.ext_getElem?
  intro i
  simp only [ewUpd, List.getElem?_set]
  by_cases a1 : kb = i <;> by_cases a2 : i7 = i <;> by_cases a3 : i12 = i <;>
    by_cases a4 : i19 = i <;> by_cases a5 : k5 = i <;> simp_all

/-- The loop state at its head (block 7, statement 0) after `j` writes. -/
def EWInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendWith.Names)
    (len n v : Int) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (dl : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)) (j : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (T : List Allocation) (acc : List Access) (c : Nat) (B P S R D : Allocation),
    B = ⟨(db.take (8 * len).toNat ++ i64Data (List.replicate j v) ++
      db.drop (8 * (len + j)).toNat).toArray, ab, 8, .Heap, true, ()⟩ ∧
    P = ⟨(ptrBytes kb (ab + 8 * (len + j))).toArray, a7, 8, .Stack, true, ()⟩ ∧
    S = ⟨(ptrBytes kx (ax + dl.length + 16)).toArray ++ u64Bytes (len + j), a12, 8, .Stack, true, ()⟩ ∧
    R = ⟨u64Bytes (j + 1) ++ u64Bytes n, a19, 8, .Stack, true, ()⟩ ∧
    (∃ d0 d1 d2 d3 d4 d5 d6 d7 : AbstractByte BasicProvenance,
      D = ⟨#[d0, d1, d2, d3, d4, d5, d6, d7], a25, 8, .Stack, true, ()⟩) ∧
    (j : Int) < n ∧ (∀ a ∈ T, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog gp fp vp (ewUpd E kb i7 i12 i19 (k + 5) B P S R D ++ T)
      acc (extendWithLoopFrame ns k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16
        a19 nb ub r raddr :: cf :: callers) out c

/-- The ten writes of an iteration, as the executor leaves them, are `ewUpd` of the last five. -/
theorem ewUpd_step' (E : List Allocation) (kb i7 i12 i19 k5 : Nat)
    (h1 : kb ≠ i7) (h2 : kb ≠ i12) (h3 : kb ≠ i19) (h4 : kb ≠ k5) (h5 : i7 ≠ i12) (h6 : i7 ≠ i19)
    (h7 : i7 ≠ k5) (h8 : i12 ≠ i19) (h9 : i12 ≠ k5) (h10 : i19 ≠ k5)
    (B P S R D R' D' B' P' S' : Allocation) :
    (((((((((E.set kb B).set i7 P).set i12 S).set i19 R).set k5 D).set i19 R').set k5 D').set kb
      B').set i7 P').set i12 S' = ewUpd E kb i7 i12 i19 k5 B' P' S' R' D' :=
  ewUpd_step E kb i7 i12 i19 k5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 B P S R D R' D' B' P' S'

/-- Eight one-byte writes at the start of a list. -/
theorem set8_eq {α : Type _} (X : List α) (y0 y1 y2 y3 y4 y5 y6 y7 : α) (h : 8 ≤ X.length) :
    ((((((((X.set 0 y0).set 1 y1).set 2 y2).set 3 y3).set 4 y4).set 5 y5).set 6 y6).set 7 y7) =
      [y0, y1, y2, y3, y4, y5, y6, y7] ++ X.drop 8 := by
  match X, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

/-- The bytes of two `i64` lists, one after the other. -/
theorem i64Data_append (xs ys : List Int) : i64Data (xs ++ ys) = i64Data xs ++ i64Data ys := by
  simp [i64Data, List.flatMap_append, List.map_append]

/-- The loop's exit at block 11, statement 4 (after `Range::next` returned `None`, `j = n - 1`,
the iteration's temporaries dead): the five slots as in `EWInv`, the discriminant rewritten. -/
def EWEnd (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendWith.Names)
    (len n v : Int) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (dl : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance)) (j : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (T : List Allocation) (acc : List Access) (c : Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 : AbstractByte BasicProvenance),
    (∀ a ∈ T, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog gp fp vp
      (ewUpd E kb i7 i12 i19 (k + 5)
        ⟨(db.take (8 * len).toNat ++ i64Data (List.replicate j v) ++
          db.drop (8 * (len + j)).toNat).toArray, ab, 8, .Heap, true, ()⟩
        ⟨(ptrBytes kb (ab + 8 * (len + j))).toArray, a7, 8, .Stack, true, ()⟩
        ⟨(ptrBytes kx (ax + dl.length + 16)).toArray ++ u64Bytes (len + j), a12, 8, .Stack, true, ()⟩
        ⟨u64Bytes (j + 1) ++ u64Bytes n, a19, 8, .Stack, true, ()⟩
        ⟨#[d0, d1, d2, d3, d4, d5, d6, d7], a25, 8, .Stack, true, ()⟩ ++ T)
      acc ({ extendWithLoopFrame ns k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15
        a16 a19 nb ub r raddr with next_block := ⟨11⟩, next_stmt := 4 } :: cf :: callers) out c

-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- One iteration of the loop (`j + 1 < n`): `Range::next` returns `Some`, a clone of `value` is
written at `ptr`, `ptr` and the length advance; back at the head after `j + 1` writes. -/
theorem extendWith_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (hb : ExtendWith.Body prog ns) (hp : ExtendWith.Ptrs fp ns)
    (len cap n v : Int) (hl : 0 ≤ len) (hn : 1 < n) (hlc : len + n ≤ cap)
    (hc : cap ≤ 1152921504606846975)
    (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (dl : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance))
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨(i64Bytes v).toArray, x3, 8, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 8 8) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : BoxAddr ab db.length)
    (hdb : db.length = 8 * cap)
    (hd1 : k + 3 ≠ kb) (hd2 : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (j : Nat) (hj : (j : Int) + 1 < n) (m : Machine BasicMemory)
    (hm : EWInv prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19
      a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db j m) :
    Reaches o (fun m' => ∃ j', EWInv prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42
        i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db j' m' ∧
        n.toNat - j' < n.toNat - j)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨T, acc, c, B, P, S, R, D, rfl, rfl, rfl, rfl, ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩, -, hT,
    rfl⟩ := hm
  minirust_open hb hp
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hV
  minirust_facts
  simp only [soloMachine, extendWithLoopFrame, ewUpd, ptrBytes] at ⊢
  have hlen : ∀ (B P S R D : Allocation),
      (ewUpd E kb i7 i12 i19 (k + 5) B P S R D).length = E.length := by simp [ewUpd]
  minirust_steps_to [RangeNext.range_next]
  minirust_call' (rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext (↑j + 1) n (by omega) (by omega)
    (by omega)) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to_block 7 0
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨j + 1, ?_, by omega⟩
  iterate 8 apply Exists.intro
  refine ⟨?eB, ?eP, ?eS, ?eR, ?eD, by omega, ?hT, ?eq⟩
  case eq =>
    rw [ewUpd_step' E kb i7 i12 i19 (k + 5) hd5 hd6 hd7 (Ne.symm he1) hd8 hd9 (Ne.symm he2) hd10
      (Ne.symm he3) (Ne.symm he4)]
    rfl
  case eD => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  case eP =>
    rw [show ab + 8 * (len + ((j + 1 : Nat) : Int)) = ab + 8 * (len + ↑j) + 8 by push_cast; omega]
    rfl
  case eS =>
    rw [show len + ((j + 1 : Nat) : Int) = len + ↑j + 1 by push_cast; omega]
    rfl
  case eR =>
    rw [show ((j + 1 : Nat) : Int) + 1 = ↑j + 1 + 1 by push_cast; omega]
    rfl
  case hT =>
    minirust_junk_parts
  case eB =>
    have hidx0 : (8 * (len + ↑j)).toNat - (8 * len).toNat - 8 * j = 0 := by omega
    have hidx : ∀ i, (8 * (len + ↑j)).toNat + i - (8 * len).toNat - 8 * j = i := by
      intro i; omega
    simp only [hidx0, hidx]
    rw [set8_eq _ _ _ _ _ _ _ _ _ (by simp only [List.length_drop]; omega), List.drop_drop,
      List.replicate_succ', i64Data_append]
    have hY : (8 * (len + ((j + 1 : Nat) : Int))).toNat = (8 * (len + ↑j)).toNat + 8 := by
      push_cast; omega
    rw [hY]
    simp only [List.append_assoc]
    rfl

-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- The loop's last call (`j + 1 = n`): `Range::next` returns `None`; the loop exits to block 11. -/
theorem extendWith_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (hb : ExtendWith.Body prog ns) (hp : ExtendWith.Ptrs fp ns)
    (len cap n v : Int) (hl : 0 ≤ len) (hn : 0 < n) (hlc : len + n ≤ cap)
    (hc : cap ≤ 1152921504606846975)
    (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (dl : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance))
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨(i64Bytes v).toArray, x3, 8, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 8 8) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : BoxAddr ab db.length)
    (hdb : db.length = 8 * cap)
    (hd1 : k + 3 ≠ kb) (hd2 : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (j : Nat) (hj : (j : Int) + 1 = n) (m : Machine BasicMemory)
    (hm : EWInv prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19
      a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db j m) :
    Reaches o (EWEnd prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19
        a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db j)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨T, acc, c, B, P, S, R, D, rfl, rfl, rfl, rfl, ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩, -, hT,
    rfl⟩ := hm
  subst hj
  minirust_open hb hp
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hV
  minirust_facts
  simp only [soloMachine, extendWithLoopFrame, ewUpd, ptrBytes] at ⊢
  have hlen : ∀ (B P S R D : Allocation),
      (ewUpd E kb i7 i12 i19 (k + 5) B P S R D).length = E.length := by simp [ewUpd]
  minirust_steps_to [RangeNext.range_next]
  minirust_call' (rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext (↑j + 1) (↑j + 1) (by omega) (by omega)
    (by omega) (kd := .Stack)) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append,
    Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_block 11 4
  refine Reaches.here (M := BasicMemory) ?_
  iterate 11 apply Exists.intro
  constructor
  swap
  · simp only [ewUpd, List.append_assoc]; rfl
  · minirust_junk_parts


/-- The whole `extend_with` loop: from its head with no element written to its exit at block 11,
after `n - 1` writes. -/
theorem extendWith_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (hb : ExtendWith.Body prog ns) (hp : ExtendWith.Ptrs fp ns)
    (len cap n v : Int) (hl : 0 ≤ len) (hn : 0 < n) (hlc : len + n ≤ cap)
    (hc : cap ≤ 1152921504606846975)
    (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (ax : Int) (dl : List (AbstractByte BasicProvenance))
    (kb : Nat) (ab : Int) (db : List (AbstractByte BasicProvenance))
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨(i64Bytes v).toArray, x3, 8, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 8 8) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : BoxAddr ab db.length)
    (hdb : db.length = 8 * cap)
    (hd1 : k + 3 ≠ kb) (hd2 : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (m : Machine BasicMemory)
    (hm : EWInv prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19
      a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db 0 m) :
    ReachesF o (callers.length + 2) (fun m' => ∃ j : Nat, (j : Int) + 1 = n ∧
        EWEnd prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19
          a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db j m')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  refine Reaches.cycleEx (EWInv prog gp fp vp ns len n v E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12
      i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx ax dl kb ab db)
      (fun j => n.toNat - j) ?_ (by minirust_inv_depth EWInv) 0 _ hm
  intro j m hm
  by_cases hj : (j : Int) + 1 < n
  · exact (extendWith_loop_step o prog gp fp vp ns hb hp len cap n v hl (by omega) hlc hc E k
      x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr
      out kx ax dl kb ab db hk3 h7 h12 h19 hkb hk5 hV h20 hx3 ha7 ha12 ha19 ha25 hab hdb
      hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 he1 he2 he3 he4 he5 he6 he7 he8 j hj m hm).mono
      (fun _ h => .inl h) (fun _ _ h => h)
  · have hjn : (j : Int) + 1 = n := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hjl, _⟩ := hm; omega
    exact (extendWith_loop_exit o prog gp fp vp ns hb hp len cap n v hl hn hlc hc E k
      x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr
      out kx ax dl kb ab db hk3 h7 h12 h19 hkb hk5 hV h20 hx3 ha7 ha12 ha19 ha25 hab hdb
      hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 he1 he2 he3 he4 he5 he6 he7 he8 j hjn m hm).mono
      (fun _ h => .inr ⟨j, hjn, h⟩) (fun _ _ h => h)

end MiniRust.Library
