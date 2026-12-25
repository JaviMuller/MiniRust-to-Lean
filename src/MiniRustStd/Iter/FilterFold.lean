import MiniRustStd.Iter.FilterFoldStep

/-!
# `s.iter().copied().filter(p)`: the search

`filterFold_enter`: from the call of `try_fold` to the head of its loop. `filterFold_end`: no element is left. `filterFold_found`, `filterFold_none`: the whole search
from the head of the loop, by induction on the elements; `filterTryFold_found`, `filterTryFold_none`: from the call.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple
open scoped MiniRust.Library.Rules.Starts

/-- The bytes of a list of `i64`. -/
def i64sBytes (vs : List Int) : Bytes := vs.flatMap i64Bytes

theorem i64sBytes_cons (v : Int) (vs : List Int) : i64sBytes (v :: vs) = i64Bytes v ++ i64sBytes vs := rfl

theorem i64sBytes_length (vs : List Int) : (i64sBytes vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [i64sBytes_cons, List.length_append, ih, List.length_cons]; simp only [i64Bytes, i64LE, List.length_map, List.length_cons, List.length_nil]; omega

/-- The memory with the filter's iterator moved. -/
theorem FilterMem.move {pre P : List Allocation} {k ks : Nat} {a e : Int} {eb : Bytes} {kx : Nat} {ax : Int} {ab : Nat} {kd : AllocationKind}
    {sl S sr : Bytes} {sa : Int} {als : Nat} {kks : AllocationKind} {r : Nat} {raddr : Int}
    (h : FilterMem pre P k ks a e eb kx ax ab kd sl S sr sa als kks r raddr) (hkx : pre.length ≤ kx) (hkl : kx < k) (hks : ks < pre.length) (hr : kx ≠ r) (a' : Int) :
    FilterMem pre (P.set kx (filterCell ks a' e eb ax ab kd)) k ks a' e eb kx ax ab kd sl S sr sa als kks r raddr where
  starts := fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact h.starts i hi
  len := by rw [List.length_set]; exact h.len
  cell := by rw [List.getElem?_set_self (by rw [h.len]; exact hkl)]
  slice := by rw [List.getElem?_set_ne (by omega)]; exact h.slice
  ret := by have := h.ret; unfold RetSlot at this ⊢; rw [List.getElem?_set_ne hr]; exact this

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FilterTryFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterTryFold.Body prog ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterTryFold.Ptrs fp ns)
    (pre : List Allocation) (k ks : Nat) (e : Int) (eb : Bytes) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (sr : Bytes) (sa : Int)
    (als : Nat) (kks : AllocationKind) (r : Nat) (raddr : Int) (total : Nat) (hA : FilterAt pre k ks eb es ea kx ax total sa r raddr)
include hb hp hA

/-- **No element is left.** -/
theorem filterFold_end (P0 : List Allocation) (sl : Bytes) (he0 : 0 < e) (he1 : e < U64_MOD)
    (h0 : FilterMem pre P0 k ks e e eb kx ax ab kd sl [] sr sa als kks r raddr)
    (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (hL : FilterAddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5)
    (d9 d18 : Array (AbstractByte BasicProvenance)) (h9 : d9.size = 8) (h18 : d18.size = 8)
    (junk : List Allocation) (hj : ∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) (acc : List Access) (c : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) :
    ReachesF o (callers.length + 2) (CallExit prog gp fp vp P0 r raddr 8 noneI64.toArray cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (P0 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
        (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  obtain ⟨hSt0, hk0, hX0, hS0, hr0⟩ := h0
  obtain ⟨hks, hkx, hkxl, hrl0, hrx, heb, hax, hax', hea, hesa, hes, hsa, htot, hraddr⟩ := hA
  have hkx1 : kx < P0.length := by omega
  have HN := fun M k' r' raddr' y0 y1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g7 =>
    sliceIterNext_none_at o prog gp fp vp ns.SliceIterNext (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (.inr (.inr (.inr rfl))) (P0 ++ M) k' r' raddr' y0 y1 acc
      cf callers nb ub c out kx ax ab kd [] eb (some (ks, e)) g1 g2 g3 g4 g5
      (by rw [List.getElem?_append_left hkx1, hX0]; simp only [filterCell, vecPtr, List.nil_append, List.append_assoc]) rfl
      ⟨hax, hax'.2.1, by have := hax'.2.2; simp only [List.length_nil]; omega⟩ g7 he0 he1
  simp only [List.length_nil, Int.natCast_zero, Nat.cast_zero, Int.add_zero] at HN
  obtain ⟨l0, l1, l2, l3, l6, l9, l18, l20, l23, l25, l27, l4, l5⟩ := hL
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray h9
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := Bytes.eightArray h18
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hr0.elim16
  clear hr0 h9 h18 hrl0 hS0 hsa
  have hPl : pre.length ≤ P0.length := hSt0.length
  subst heb
  simp only [filterCell, ptrBytes, List.cons_append, List.nil_append, List.append_assoc] at hX0
  subst hk0
  minirust_facts
  simp only [soloMachine, filterLocals, filterFrame, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to_top [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [soloMachine, u64Bytes, ptrBytes, optPtrBytes_none, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
  on_goal 2 =>
    (try simp only [soloMachine, noneI64, List.replicate_succ, List.replicate_zero, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
    first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
  on_goal 1 => minirust_junk_parts

/-- **From the call of `try_fold`** (`self`: the iterator in `kx`, the closure `Filter::next` passes: a reference to the predicate's environment) to the head of its loop. -/
theorem filterFold_enter (P0 : List Allocation) (hP : P0.length = k) (a : Int) (hcell : P0[kx]? = some (filterCell ks a e eb ax ab kd)) (x0 x1 x2 x3 : Int) (l0 : LocalAddr x0 8 16) (l1 : LocalAddr x1 8 8) (l2 : LocalAddr x2 1 0)
    (l3 : LocalAddr x3 8 8) (acc : List Access) (c : Nat) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (R : Machine BasicMemory → Prop)
    (cont : ∀ (a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (d9 d18 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      FilterAddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 → d9.size = 8 → d18.size = 8 →
      ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (P0 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 []) acc
          (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c)) :
    ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P0 ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩,
          ⟨(ptrBytes kx (ax + 16)).toArray, x3, 8, .Stack, true, ()⟩])
        acc (callFrame3 (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) 17 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  subst hP
  obtain ⟨hks, hkx, hkxl, hrl0, hrx, heb, hax, hax', hea, hesa, hes, hsa, htot, hraddr⟩ := hA
  obtain ⟨q0, q1, q2⟩ := hax'
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have hxe : (ax + 16) % ea = 0 := by
    rcases hea with rfl | rfl | rfl | rfl <;> omega
  subst heb
  simp only [filterCell, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hcell
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, callFrame3, filterLocals, filterFrame, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc] at cont ⊢
  have cont' : Unit → _ := fun _ => cont
  clear cont
  minirust_steps_to_block 1 0
  refine cont' () _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> omega)

variable (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (hL : FilterAddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
include hL

/-- **The search passes the elements `us`**, for which the predicate says no. -/
theorem filterFold_pass (vs : List Int) (R : Machine BasicMemory → Prop) :
    ∀ (us : List Int) (P0 : List Allocation) (a : Int) (sl : Bytes) (d9 d18 : Array (AbstractByte BasicProvenance)) (junk : List Allocation) (acc : List Access) (c : Nat),
      (∀ v ∈ us, I64 v ∧ RefPredTo o prog gp fp vp ns.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre false) →
      total = sl.length + 8 * (us.length + vs.length) + sr.length → a = sa + sl.length → e = a + 8 * ((us.length : Int) + vs.length) → a % 8 = 0 →
      FilterMem pre P0 k ks a e eb kx ax ab kd sl (i64sBytes (us ++ vs)) sr sa als kks r raddr →
      d9.size = 8 → d18.size = 8 → (∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) →
      (∀ (P1 : List Allocation) (d9 d18 : Array (AbstractByte BasicProvenance)) (junk : List Allocation) (acc : List Access) (c : Nat),
        P1 = (if us = [] then P0 else P0.set kx (filterCell ks (a + 8 * us.length) e eb ax ab kd)) →
        FilterMem pre P1 k ks (a + 8 * us.length) e eb kx ax ab kd (sl ++ i64sBytes us) (i64sBytes vs) sr sa als kks r raddr →
        d9.size = 8 → d18.size = 8 → (∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) →
        ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
          (soloMachine prog gp fp vp (P1 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
            (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c)) →
      ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (P0 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
          (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  intro us
  induction us with
  | nil =>
    intro P0 a sl d9 d18 junk acc c _ _ _ _ _ h0 h9 h18 hj cont
    refine cont P0 d9 d18 junk acc c rfl ?_ h9 h18 hj
    simpa [i64sBytes] using h0
  | cons v us ih =>
    intro P0 a sl d9 d18 junk acc c hus ht ha he hal h0 h9 h18 hj cont
    have hl8 : (i64Bytes v).length = 8 := rfl
    have hSl : (i64sBytes (us ++ vs)).length = 8 * (us.length + vs.length) := by rw [i64sBytes_length, List.length_append]
    simp only [List.length_cons] at ht he cont
    subst ht
    rw [List.cons_append, i64sBytes_cons] at h0
    have h1 := h0.move hA.hkx hA.hkxl hA.hks hA.hrx (a + 8)
    refine filterFold_skip o prog gp fp vp ns es ea fl hb hp pre P0 _ k ks a e eb kx ax ab kd sl (i64sBytes (us ++ vs)) sr sa als kks r raddr (us.length + vs.length) v
      (hus v (List.mem_cons_self ..)).1 (by have := hA; rwa [show us.length + 1 + vs.length = us.length + vs.length + 1 by omega] at this) hSl ha (by rw [he]; push_cast; omega) hal h0 h1 rfl
      x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hL d9 d18 h9 h18 junk hj acc c cf callers nb ub out (hus v (List.mem_cons_self ..)).2 R ?_
    intro d9 d18 junk acc c h9 h18 hj
    refine ih _ (a + 8) (sl ++ i64Bytes v) d9 d18 junk acc c (fun w hw => hus w (List.mem_cons_of_mem _ hw)) ?_ ?_ ?_ (by omega) ?_ h9 h18 hj ?_
    · rw [List.length_append, hl8]; omega
    · rw [List.length_append, hl8, ha]; push_cast; omega
    · rw [he]; push_cast; omega
    · exact { h1 with slice := by have := h1.slice; simp only [List.append_assoc] at this ⊢; exact this }
    · intro P1 d9 d18 junk acc c hP1 hM h9 h18 hj
      have e1 : a + 8 + 8 * (us.length : Int) = a + 8 * ((us.length + 1 : Nat) : Int) := by push_cast; omega
      refine cont P1 d9 d18 junk acc c ?_ ?_ h9 h18 hj
      · rw [if_neg (List.cons_ne_nil _ _), hP1, ← e1]
        split
        · next h => subst h; simp
        · rw [List.set_set]
      · rw [← e1, i64sBytes_cons, ← List.append_assoc]; exact hM
end

end MiniRust.Library
