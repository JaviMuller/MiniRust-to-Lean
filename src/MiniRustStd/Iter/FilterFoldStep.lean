import MiniRustStd.Iter.FilterFoldDefs

/-!
# `s.iter().copied().filter(p)`: one round of the search

From the head of `try_fold`'s loop with at least one element left: `next` of the slice iterator, the copy of the element, the predicate on it. `filterFold_skip`:
the predicate says no, back to the head with the iterator one further; `filterFold_hit`: it says yes, `try_fold` returns the element.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple
open scoped MiniRust.Library.Rules.Starts

attribute [local minirust_simps] emod_top_byte'

/-- The bytes of `Some(v)`, with those of the tag as the executor writes them. -/
theorem someI64_cells (v : Int) : someI64 v = .Init 1 none :: .Init 0 none :: .Init 0 none :: .Init 0 none :: .Init 0 none :: .Init 0 none ::
    .Init 0 none :: .Init 0 none :: i64Bytes v := rfl

/-- What both outcomes of a round share: `next` on the filter's slice iterator, in any memory that starts with the search's. -/
theorem filterFold_next (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceIterNext.Names) (hb : SliceIterNext.Body prog ns 8 8 (.Int ⟨.Signed, 8⟩) 8) (hp : SliceIterNext.Ptrs fp ns)
    {pre P0 P1 : List Allocation} {k ks : Nat} {a e : Int} {eb : Bytes} {es ea kx : Nat} {ax : Int} {ab : Nat} {kd : AllocationKind} {sl S sr : Bytes} {sa : Int}
    {als : Nat} {kks : AllocationKind} {r0 : Nat} {raddr0 : Int} {m : Nat}
    (hA : FilterAt pre k ks eb es ea kx ax (sl.length + 8 * (m + 1) + sr.length) sa r0 raddr0) (hS : S.length = 8 * (m + 1))
    (ha : a = sa + sl.length) (he : e = a + 8 * ((m : Int) + 1)) (hal : a % 8 = 0)
    (h0 : FilterMem pre P0 k ks a e eb kx ax ab kd sl S sr sa als kks r0 raddr0) (hset : P0.set kx (filterCell ks (a + 8) e eb ax ab kd) = P1) :
    ∀ (M : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (P0 ++ M).length = k → RetSlot (P0 ++ M) r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → kx ≠ r → ks ≠ r →
      Reaches o (CallExit prog gp fp vp (P1 ++ M) r raddr 8 (ptrBytes ks a).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P0 ++ M ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceIterNext.Iter_next ns 8 8 (.Int ⟨.Signed, 8⟩) 8) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro M k' r raddr x0 x1 acc cf callers nb ub c out g1 g2 g3 g4 g5 g6 g7
  have hkl : kx < P0.length := by rw [h0.len]; exact hA.hkxl
  have hsk : ks ≠ kx := by have := hA.hks; have := hA.hkx; omega
  have hh := hA.hes
  obtain ⟨q0, q1, q2⟩ := hA.hax'
  have hend : a + ((8 : Nat) : Int) * ((m : Int) + 1) = e := he.symm
  have hX : (P0 ++ M)[kx]? = some ⟨([] ++ (ptrBytes ks a ++ ptrBytes ks (a + ((8 : Nat) : Int) * ((m : Int) + 1))) ++ eb).toArray, ax, ab, kd, true, ()⟩ := by
    rw [List.getElem?_append_left hkl, h0.cell, hend, List.nil_append, List.append_assoc]
  have hR : SliceRef 8 8 P0 (m + 1) (some (ks, a)) :=
    ⟨sa, als, kks, sl, S, sr, by rw [h0.slice, List.append_assoc], hS, ha, by simpa using hal, by rw [hS]; exact hA.hsa, by have := hA.htot; omega⟩
  have H := sliceIterNext_some_at o prog gp fp vp ns (.Int ⟨.Signed, 8⟩) 8 8 hb hp rfl (by omega) (by omega) (.inr (.inr (.inr rfl))) (P0 ++ M) k' r raddr x0 x1 acc cf callers
    nb ub c out kx ax ab kd [] eb ks a m g1 g2 g3 g4 g5 hX rfl ⟨hA.hax, q1, by simp only [List.length_nil, hA.heb]; omega⟩ g6 (hR.append M) g7 hsk
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero, List.nil_append, List.append_assoc, hend, List.set_append_left _ _ hkl] at H
  have hset' : P0.set kx ⟨(ptrBytes ks (a + ((8 : Nat) : Int)) ++ (ptrBytes ks e ++ eb)).toArray, ax, ab, kd, true, ()⟩ = P1 := hset
  rw [hset'] at H
  simpa only [List.append_assoc, Nat.cast_ofNat] using H

/-- **The predicate says no**: back to the head of the loop. -/
theorem filterFold_skip (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FilterTryFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterTryFold.Body prog ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterTryFold.Ptrs fp ns)
    (pre P0 P1 : List Allocation) (k ks : Nat) (a e : Int) (eb : Bytes) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (sl S sr : Bytes) (sa : Int)
    (als : Nat) (kks : AllocationKind) (r : Nat) (raddr : Int) (m : Nat) (v : Int) (hv : I64 v)
    (hA : FilterAt pre k ks eb es ea kx ax (sl.length + 8 * (m + 1) + sr.length) sa r raddr) (hS : S.length = 8 * m)
    (ha : a = sa + sl.length) (he : e = a + 8 * ((m : Int) + 1)) (hal : a % 8 = 0)
    (h0 : FilterMem pre P0 k ks a e eb kx ax ab kd sl (i64Bytes v ++ S) sr sa als kks r raddr)
    (h1 : FilterMem pre P1 k ks (a + 8) e eb kx ax ab kd sl (i64Bytes v ++ S) sr sa als kks r raddr)
    (hset : P0.set kx (filterCell ks (a + 8) e eb ax ab kd) = P1)
    (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (hL : FilterAddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5)
    (d9 d18 : Array (AbstractByte BasicProvenance)) (h9 : d9.size = 8) (h18 : d18.size = 8)
    (junk : List Allocation) (hj : ∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) (acc : List Access) (c : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hc : RefPredTo o prog gp fp vp ns.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre false)
    (R : Machine BasicMemory → Prop)
    (cont : ∀ (d9 d18 : Array (AbstractByte BasicProvenance)) (junk : List Allocation) (acc : List Access) (c : Nat), d9.size = 8 → d18.size = 8 →
      (∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) →
      ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (P1 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
          (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c)) :
    ReachesF o (callers.length + 2) R (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (P0 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
        (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  have HN := filterFold_next o prog gp fp vp ns.SliceIterNext h_SliceIterNext p_SliceIterNext hA (by simp [i64Bytes, i64LE, hS]; omega) ha he hal h0 hset
  obtain ⟨⟨pf, hpf⟩, lsf, blf, stf, hnf, HC⟩ := hc.run rfl
  replace HC := HC kx ax ab kd (ptrBytes ks (a + 8) ++ ptrBytes ks e)
  obtain ⟨hSt0, hk0, hX0, hS0, hr0⟩ := h0
  obtain ⟨hSt1, hk1, hX1, hS1, hr1⟩ := h1
  obtain ⟨hks, hkx, hkxl, hrl0, hrx, heb, hax, hax', hea, hesa, hes, hsa, htot, hraddr⟩ := hA
  obtain ⟨l0, l1, l2, l3, l6, l9, l18, l20, l23, l25, l27, l4, l5⟩ := hL
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray h9
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := Bytes.eightArray h18
  obtain ⟨hv1, hv2⟩ := I64.bounds hv
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hr1.elim16
  clear hr0 hset h9 h18
  have hPl : pre.length ≤ P1.length := hSt1.length
  have hsk : ks ≠ kx := by omega
  have hrs : ks ≠ r := by omega
  have hks0 : ks < P0.length := by omega
  have hks1 : ks < P1.length := by omega
  have hkx0 : kx < P0.length := by omega
  have hkx1 : kx < P1.length := by omega
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have hxe : (ax + 16) % ea = 0 := by
    rcases hea with rfl | rfl | rfl | rfl <;> omega
  have hesI : (es : Int) % ea = 0 := by exact_mod_cast hesa
  obtain ⟨hsa0, hsa1, hsa2⟩ := hsa
  have hal' : (sa + sl.length) % 8 = 0 := ha ▸ hal
  have hSI : (S.length : Int) = 8 * m := by exact_mod_cast hS
  subst ha heb
  simp only [FnIn, FnAt, Map.get?] at *
  simp only [filterCell, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hX0 hS0 hX1 hS1 HC
  subst hk0
  minirust_facts
  simp only [soloMachine, filterLocals, filterFrame, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [soloMachine, ptrBytes, ← hk1] at ⊢
  minirust_steps_to_top [MiniRust.fn2]
  minirust_call2 HC entering 3
  simp only [soloMachine, ite_false, Bool.false_eq_true] at ⊢
  minirust_steps_to_top [FilterTryFold.Iter_try_fold]
  minirust_steps_to_block 1 0
  simp only [soloMachine, filterLocals, filterFrame, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at cont ⊢
  simp only [hk1] at ⊢
  with_reducible refine cont _ _ (junk ++ _) _ _ ?_ ?_ ?_
  · rfl
  · rfl
  · clear cont HC HN
    simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_nil_iff, and_true, true_and]
    refine ⟨hj, ?_⟩
    repeat' apply And.intro
    all_goals with_reducible assumption

/-- **The predicate says yes**: `try_fold` returns `Break` of the element. -/
theorem filterFold_hit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FilterTryFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : FilterTryFold.Body prog ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterTryFold.Ptrs fp ns)
    (pre P0 P1 : List Allocation) (k ks : Nat) (a e : Int) (eb : Bytes) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (sl S sr : Bytes) (sa : Int)
    (als : Nat) (kks : AllocationKind) (r : Nat) (raddr : Int) (m : Nat) (v : Int) (hv : I64 v)
    (hA : FilterAt pre k ks eb es ea kx ax (sl.length + 8 * (m + 1) + sr.length) sa r raddr) (hS : S.length = 8 * m)
    (ha : a = sa + sl.length) (he : e = a + 8 * ((m : Int) + 1)) (hal : a % 8 = 0)
    (h0 : FilterMem pre P0 k ks a e eb kx ax ab kd sl (i64Bytes v ++ S) sr sa als kks r raddr)
    (h1 : FilterMem pre P1 k ks (a + 8) e eb kx ax ab kd sl (i64Bytes v ++ S) sr sa als kks r raddr)
    (hset : P0.set kx (filterCell ks (a + 8) e eb ax ab kd) = P1)
    (x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int) (hL : FilterAddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5)
    (d9 d18 : Array (AbstractByte BasicProvenance)) (h9 : d9.size = 8) (h18 : d18.size = 8)
    (junk : List Allocation) (hj : ∀ b ∈ junk, b.live = false ∧ b.kind = .Stack) (acc : List Access) (c : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hc : RefPredTo o prog gp fp vp ns.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre true) :
    ReachesF o (callers.length + 2) (CallExit prog gp fp vp P1 r raddr 8 (someI64 v).toArray cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp (P0 ++ filterLocals kx ax d9 d18 x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 junk) acc
        (filterFrame (FilterTryFold.Iter_try_fold ns es ea fl 8 (.Int ⟨.Signed, 8⟩) 8) k x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  have HN := filterFold_next o prog gp fp vp ns.SliceIterNext h_SliceIterNext p_SliceIterNext hA (by simp [i64Bytes, i64LE, hS]; omega) ha he hal h0 hset
  obtain ⟨⟨pf, hpf⟩, lsf, blf, stf, hnf, HC⟩ := hc.run rfl
  replace HC := HC kx ax ab kd (ptrBytes ks (a + 8) ++ ptrBytes ks e)
  obtain ⟨hSt0, hk0, hX0, hS0, hr0⟩ := h0
  obtain ⟨hSt1, hk1, hX1, hS1, hr1⟩ := h1
  obtain ⟨hks, hkx, hkxl, hrl0, hrx, heb, hax, hax', hea, hesa, hes, hsa, htot, hraddr⟩ := hA
  obtain ⟨l0, l1, l2, l3, l6, l9, l18, l20, l23, l25, l27, l4, l5⟩ := hL
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray h9
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := Bytes.eightArray h18
  obtain ⟨hv1, hv2⟩ := I64.bounds hv
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hr1.elim16
  clear hr0 hset h9 h18
  have hPl : pre.length ≤ P1.length := hSt1.length
  have hsk : ks ≠ kx := by omega
  have hrs : ks ≠ r := by omega
  have hks0 : ks < P0.length := by omega
  have hks1 : ks < P1.length := by omega
  have hkx0 : kx < P0.length := by omega
  have hkx1 : kx < P1.length := by omega
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have hxe : (ax + 16) % ea = 0 := by
    rcases hea with rfl | rfl | rfl | rfl <;> omega
  have hesI : (es : Int) % ea = 0 := by exact_mod_cast hesa
  obtain ⟨hsa0, hsa1, hsa2⟩ := hsa
  have hal' : (sa + sl.length) % 8 = 0 := ha ▸ hal
  have hSI : (S.length : Int) = 8 * m := by exact_mod_cast hS
  subst ha heb
  simp only [FnIn, FnAt, Map.get?] at *
  simp only [filterCell, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hX0 hS0 hX1 hS1 HC
  subst hk0
  minirust_facts
  simp only [soloMachine, filterLocals, filterFrame, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [soloMachine, ptrBytes, ← hk1] at ⊢
  minirust_steps_to_top [MiniRust.fn2]
  minirust_call2 HC entering 3
  simp only [soloMachine, ite_true] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
  on_goal 2 =>
    simp only [someI64_cells]
    simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
    with_reducible rfl
  on_goal 1 =>
    clear HC HN
    simp only [List.forall_mem_cons, List.forall_mem_append, forall_mem_nil_iff, and_true, true_and]
    repeat' apply And.intro
    all_goals with_reducible assumption

end MiniRust.Library
