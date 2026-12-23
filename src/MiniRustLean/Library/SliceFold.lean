import MiniRustLean.Library.SliceFoldLoop

/-!
# `<slice::Iter<T> as Iterator>::fold` with `map_fold`'s closure

Over no elements (`sliceFoldUnit_nil`) and over a slice of `n > 0` elements (`sliceFoldUnit_cons`), from the loop (`sliceFoldUnit_loop`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `sliceFoldUnit_loop` from its start, with the locals as one list `M`: `n0` and `n1` dead temporaries before and behind the accumulator, the index and
the length. -/
theorem sliceFoldUnit_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldUnit.Names) (tot : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : SliceFoldUnit.Body prog ns tot pt sz al fl fs fa sz xt rt rs ral rs) (hp : SliceFoldUnit.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (htot8 : tot % 8 = 0) (htot : tot ≤ 9223372036854775807)
    (n : Nat) (ks : Nat) (a : Int) (eb' : Bytes) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb' mid post)
    (n0 n1 : Nat)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 tot)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 1 0) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 0 1) :
    ∀ (j : Nat) (eb : Bytes) (pre M : List Allocation) (acc : List Access) (c : Nat),
      j + 1 = n → pre.length = k → eb.length = tot →
      M = sliceFoldLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) eb (0 : Nat) n ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1)
        x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 [] →
      ((M.drop 10).take n0).length = n0 → ((M.drop (n0 + 13)).take n1).length = n1 →
      (∀ a ∈ (M.drop 10).take n0, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ (M.drop (n0 + 13)).take n1, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.MapFoldCallUnit.map_fold__closure_0_ tot 8 unitV ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) [] eb' mid (j + 1) 0 [] eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ M) acc
          (sliceFoldFrame (SliceFoldUnit.Iter_fold ns tot pt sz al fl fs fa sz xt rt rs ral rs) k n0 n1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25
            nb ub r raddr :: cf :: callers) out c) := by
  intro j eb pre M acc c hj hk heb hM l0 l1 d0 d1 hrow
  have := sliceFoldUnit_loop o prog gp fp vp ns tot pt sz al fl fs fa xt rt rs ral hb hp hpt hsz hsa hal htot8 htot n ks a eb' mid post hdrop
    ((M.drop 10).take n0) ((M.drop (n0 + 13)).take n1) d0 d1 k r raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 hr hx0 hx1 hx2 hx3 h14 h26 h42 h43 h44 h45
    h15 h16 h17 h25 cf callers nb ub out hslot j 0 eb pre [] acc c (by omega) hk heb (by simp) hrow
  rw [← hM, l0, l1] at this
  exact this

/-- **`<slice::Iter<T> as Iterator>::fold`** over no elements: only the drop of the closure. -/
theorem sliceFoldUnit_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldUnit.Names) (tot : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : SliceFoldUnit.Body prog ns tot pt sz al fl fs fa sz xt rt rs ral rs) (hp : SliceFoldUnit.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (htot8 : tot % 8 = 0) (htot : tot ≤ 9223372036854775807) (h24 : 24 ≤ tot)
    (q : Option (Nat × Int)) (hq : 0 < vecAddr al q ∧ vecAddr al q < 18446744073709551616) (eb : Bytes) (pre post : List Allocation) (heb : eb.length = tot)
    (vE : Val BasicMemory) (hE : TypedAt pre (mapFoldV tot fl fs fa).ty vE eb)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb pre post) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) unitV (mapFoldV tot fl fs fa) unitV (vecPtr al q ++ vecPtr al q) [] eb pre [] post := by
  have hl' := hdrop.1
  minirust_open hb hp
  minirust_forget MapFoldCallUnit
  minirust_forget MapFoldDrop
  refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, SliceFoldUnit.Iter_fold ns tot pt sz al fl fs fa sz xt rt rs ral rs, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) (by omega) hrl
  replace hE := hE.append L
  replace hdrop := hdrop.append L
  clear hrl hl'
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have hl1 := hdrop.1
  obtain ⟨⟨pd, hpd⟩, _, lsd, bld, std, rfl, hnd, hD⟩ := hdrop.call
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  have hn : eb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ep := hal.pow2
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  subst heb
  dsimp only [unitV, iterV, mapFoldV, forEachV, writerV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  obtain ⟨hq1, hq2⟩ := hq
  rcases q with _ | ⟨ks, a⟩
  all_goals
    simp only [vecAddr] at hq1 hq2
    minirust_facts
    simp only [callFrame3, soloMachine, vecPtr, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_zero,
      List.toList_toArray] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hD entering 2
    simp only [soloMachine, ← hl1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts


/-- **`<slice::Iter<T> as Iterator>::fold`** with the accumulator `()` and a closure that has a drop, over a slice of `n > 0` elements: the
calls of the closure on the pointers to the elements, then its drop. -/
theorem sliceFoldUnit_cons (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldUnit.Names) (tot : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : SliceFoldUnit.Body prog ns tot pt sz al fl fs fa sz xt rt rs ral rs) (hp : SliceFoldUnit.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (htot8 : tot % 8 = 0) (htot : tot ≤ 9223372036854775807) (h24 : 24 ≤ tot)
    (n : Nat) (hn : 0 < n) (ks : Nat) (a : Int) (eb eb' : Bytes) (pre mid post : List Allocation) (heb : eb.length = tot)
    (vE : Val BasicMemory) (hE : TypedAt pre (mapFoldV tot fl fs fa).ty vE eb)
    (hrow : FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.MapFoldCallUnit.map_fold__closure_0_ tot 8 unitV ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) [] eb' mid n 0 [] eb pre)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb' mid post) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) unitV (mapFoldV tot fl fs fa) unitV (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) [] eb pre [] post := by
  have hb0 := hb
  have hp0 := hp
  have hl := hrow.length_eq
  have hl' := hdrop.1
  minirust_open hb hp
  minirust_forget MapFoldCallUnit
  minirust_forget MapFoldDrop
  refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, SliceFoldUnit.Iter_fold ns tot pt sz al fl fs fa sz xt rt rs ral rs, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) (by omega) hrl
  replace hE := hE.append L
  replace hrow := hrow.append (fun _ L h => h.append L) L
  replace hdrop := hdrop.append L
  clear hrl hl hl'
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  generalize mid ++ L = mid at *
  subst hk
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS := hrow.1
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, ha, hsl, has, hszn⟩ := hS
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  have hne : eb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨N, hN⟩ : ∃ N : Int, N = ((n + 1 : Nat) : Int) := ⟨_, rfl⟩
  have hSl : (S.length : Int) = sz * N := by rw [hN]; exact_mod_cast hSl0
  have hszn' : (sz : Int) * N < 9223372036854775808 := by rw [hN]; exact_mod_cast Nat.lt_succ_of_le hszn
  have m0 : N ≤ sz * N := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  have hN0 : 0 < N := by omega
  have hszN : (sz : Int) ≤ sz * N := by
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ N by omega) (show (0 : Int) ≤ sz by omega)
    omega
  have hdiv : (sz : Int) * N / sz = N := Int.mul_ediv_cancel_left _ (by omega)
  have hmod : (sz : Int) * N % sz = 0 := Int.mul_emod_right _ _
  have hdivt : ((sz : Int) * N).tdiv sz = N := Int.mul_tdiv_cancel_left _ (by omega)
  have hmodt : ((sz : Int) * N).tmod sz = 0 := Int.mul_tmod_right _ _
  obtain ⟨has0, has1, has2⟩ := has
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  subst heb
  subst ha
  rw [← hN]
  have hNs : Unit → _ := fun _ => hN
  have hrows : Unit → _ := fun _ => hrow
  clear hN hrow hSl0 hszn
  dsimp only [unitV, iterV, mapFoldV, forEachV, writerV] at hr h0 h1 h2 h3 hslot hdec henc hchk habi hret
  minirust_facts
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_zero,
    List.toList_toArray] at ⊢
  minirust_steps_to_block 13 0
  have hN := hNs ()
  subst hN
  have hrow := hrows ()
  refine sliceFoldUnit_start o prog gp fp vp ns _ pt sz al fl fs fa xt rt rs ral hb0 hp0 hpt0 hsz hsa hal htot8 htot (n + 1) ks _ eb' mid post hdrop 20 46
    _ r raddr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf callers nb ub out hslot n eb pre _ _ _ rfl rfl rfl ?hM rfl rfl ?hd0 ?hd1 hrow
  case hM => rfl
  case hd0 =>
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
    minirust_junk_parts
  case hd1 =>
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
    minirust_junk_parts
  all_goals first | (minirust_call_side; done) | simp

end MiniRust.Library
