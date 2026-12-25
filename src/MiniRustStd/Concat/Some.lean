import MiniRustTools.Calls.Walk
import MiniRustStd.Concat.Rest

/-!
# `concat` with at least one element in all

The buffer is allocated once, with the exact capacity.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`concat`** of sequences with `N > 0` elements in all. -/
theorem sliceConcat_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceConcat.Names) (pt ptT : Ty) (es sz al : Nat)
    (hb : SliceConcat.Body prog ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) (hp : SliceConcat.Ptrs fp ns)
    (hpt : pt.layout T = .Sized es 8) (hes : 0 < es) (hesa : es % 8 = 0) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al)
    (pre : List Allocation) (ks0 : Nat) (a0 : Int) (n N : Nat) (hq : SliceRef es 8 pre n (some (ks0, a0)))
    (vi : Val BasicMemory) (hI : TypedAt pre (iterV sliceIterF).ty vi (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)))
    (hsum : Fn1To o prog gp fp vp ns.Map_sum (mapV concatMapF 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) pre (u64Bytes N).toList pre)
    (hN : 0 < N) (hNs : (sz : Int) * N ≤ 9223372036854775800)
    (m : Nat → Nat) (s : Nat → Bytes) (q : Nat → Option (Nat × Int)) (hNm : N = concatLen m n) (hs : ∀ i, i < n → SliceBytes sz al pre (m i) (s i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hext : ∀ (k7 : Nat) (x7 : Int) (kb : Nat) (ab : Int), pre.length ≤ k7 → LocalAddr x7 8 24 → pre.length ≤ kb → kb ≠ k7 → LocalAddr ab al (sz * N) → Fresh pre ab ((sz * N : Nat) : Int) →
      ∀ (L0 : List Allocation) (len j : Nat) (d s : Bytes) (q : Option (Nat × Int)), k7 < (pre ++ L0).length → kb < (pre ++ L0).length →
      d.length = sz * N → len + j ≤ N → SliceBytes sz al pre j s q →
      Fn2To o prog gp fp vp ns.Vec_extend_from_slice ⟨mutRefTy 24 8, 8, 8⟩ (sliceRefV sz al) unitV (ptrBytes k7 x7) (vecPtr al q ++ (u64Bytes j).toList)
        (vecMem al N k7 x7 (some (kb, ab)) (pre ++ L0) len d) [] (vecMem al N k7 x7 (some (kb, ab)) (pre ++ L0) (len + j) (d.take (sz * len) ++ (s ++ d.drop (sz * len + sz * j))))) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 → ks0 ≠ r →
      Reaches o (fun mm => ∃ (kb : Nat) (ab : Int), pre.length ≤ kb ∧ (LocalAddr ab al (sz * N) ∧ Fresh pre ab ((sz * N : Nat) : Int)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr N (vecPtr al (some (kb, ab))) N).toArray [kb]
            (fun allocs => allocs[kb]? = some ⟨(concatBytes s n).toArray, ab, al, .Heap, true, ()⟩) cf callers nb out mm) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks0 a0 ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceConcat.___i64___concat ns pt es ptT sz al 8 es concatMapF 16 sliceIterF [] 0 1 sz al) 15 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hsr
  subst hk
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hMp := iterMap o prog gp fp vp ns.IterMap concatMapF 16 sliceIterF [] 0 1 hb.IterMap hp.IterMap (.inl rfl) (by decide)
    (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) [] (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) ⟨by decide, by decide, .inr ⟨0, by decide, rfl, by simp⟩⟩ (by simp [ptrBytes_length]) rfl
    pre vi (.Tuple []) hI hz
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  have hU0 : Unit → _ := fun _ => And.intro hb0 (And.intro hp0 (And.intro hpt0 (And.intro hNm (And.intro hs (And.intro hbor hext)))))
  clear hb0 hp0 hpt0 hNm hs hbor hext
  minirust_open hb hp
  have hesA : ElemAlign 8 := .inr (.inr (.inr rfl))
  have hIt := sliceIter_summary o prog gp fp vp ns.SliceIter pt es 8 h_SliceIter p_SliceIter hpt hes hesA
  have hIi := sliceIntoIter_summary o prog gp fp vp ns.SliceIntoIter pt es 8 h_SliceIntoIter p_SliceIntoIter hpt hes hesA
  have hWc := vecWithCapacity_summary o prog gp fp vp ns.VecWithCapacity sz al hsz hsz2 hal h_VecWithCapacity p_VecWithCapacity N (by omega) hNs
  obtain ⟨-, ⟨pm, hpm⟩, _, lsm, blm, stm, rfl, hnm, hMp⟩ := hMp
  obtain ⟨-, ⟨ps, hps⟩, _, lss, bls, sts, rfl, hns, hSu⟩ := hsum
  replace hIt := fun pre k r raddr x0 x1 acc cf callers nb ub c out => hIt pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks0, a0)) n n
  replace hIi := fun pre k r raddr x0 x1 acc cf callers nb ub c out => hIi pre k r raddr x0 x1 acc cf callers nb ub c out (some (ks0, a0)) n n
  simp only [vecPtr, vecPtrAt] at hIt hIi
  have hesn : (0 : Int) ≤ es * n := Int.mul_nonneg (by omega) (by omega)
  obtain ⟨sa0, als0, kks0, sl0, S0, sr0, hS0, hSl0, hae0, hsal0, has0, hszn0⟩ := id hq
  obtain ⟨has1, has2, has3⟩ := has0
  have hq1 : 0 < a0 + (es : Int) * n ∧ a0 + (es : Int) * n < 18446744073709551616 := by
    have hSI : (S0.length : Int) = (es : Int) * n := by rw [hSl0]; exact Int.natCast_mul _ _
    simp only [List.length_append, Int.natCast_mul] at *; omega
  have hn64 : (n : Int) ≤ 9223372036854775807 := by
    have h1 : (n : Int) ≤ es * n := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ es by omega) (show (0 : Int) ≤ n by omega)
      omega
    have h2 : ((es * n : Nat) : Int) ≤ 9223372036854775807 := by exact_mod_cast hszn0
    rw [Int.natCast_mul] at h2; omega
  have hne64 : (n : Int) * es ≤ 9223372036854775807 := by
    have h2 : ((es * n : Nat) : Int) ≤ 9223372036854775807 := by exact_mod_cast hszn0
    rw [Int.natCast_mul, Int.mul_comm] at h2; exact h2
  have hSI : (S0.length : Int) = (es : Int) * n := by rw [hSl0]; exact Int.natCast_mul _ _
  have hSJ1 : (S0.length : Int) ≤ (n : Int) * es := by rw [hSI, Int.mul_comm]
  have hSJ2 : (n : Int) * es ≤ S0.length := by rw [hSI, Int.mul_comm]
  clear hSI
  have hne0 : (0 : Int) ≤ (n : Int) * es := Int.mul_nonneg (by omega) (by omega)
  have hN64 : (N : Int) < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
    omega
  obtain rfl : sa0 = a0 - sl0.length := by omega
  clear hae0
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = a0 + (es : Int) * n := ⟨_, rfl⟩
  rw [← ha1] at hq1
  simp only [← ha1] at hMp hSu hIt hIi
  obtain ⟨hq10, hq11⟩ := hq1
  dsimp only [mapV, iterV, Run1, Run2, Behind] at *
  simp only [FnIn, FnAt, Map.get?] at hpm hnm hps hns
  have hfe := Option.some.inj (hnm.symm.trans (show List.lookup ns.IterMap.Range_map prog.functions = some (IterMap.Range_map ns.IterMap concatMapF 16 sliceIterF [] 0 1) by assumption))
  have hst : stm = 3 := by
    have h := congrArg (fun f : Function => f.start) hfe
    simpa [fn2, IterMap.Range_map] using h
  rw [hfe, hst] at hMp
  clear hnm hfe hst
  have hU : Unit → _ := fun _ => And.intro hpt (And.intro hes (And.intro hesa (And.intro hsz (And.intro hsz2 (And.intro hal (And.intro hN (And.intro hNs (And.intro ha1 hI))))))))
  clear hpt hes hesa hsz hsz2 hal hN hNs ha1 hI hz hesA has1
  simp only [ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at hIt hIi hMp hSu hWc
  minirust_facts
  simp only [callFrame1] at ⊢
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceIter.slice_iter]
  minirust_call' hIt entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  minirust_walk_to [IterMap.Range_map]
  minirust_call2 hMp entering 3
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  minirust_walk_to [MiniRust.refFn]
  minirust_call2 hSu entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_tidy
  rename List Allocation => jk
  minirust_walk_to [VecWithCapacity.Vec_with_capacity]
  minirust_call_h hWc entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hsplit := CallJunk.split hcj (by simp) hpost (by simpa using hkn)
  clear hcj hpost hkn
  obtain ⟨j₁, j₂, rfl, hkn, hd₁, hd₂⟩ := hsplit
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hkn
  have hn00 : (0 : Int) ≤ (sz : Int) * N := Int.mul_nonneg (by omega) (by omega)
  have han : an < 18446744073709551616 := by omega
  have hA : LocalAddr an al (sz * N) := ⟨ha0, ha1, by rw [Int.natCast_mul]; exact ha2⟩
  have hU1 : Unit → _ := fun _ => And.intro hkn (And.intro hfr hA)
  clear hkn hfr hA
  have hnoheap₁ := CallExit.junk_noHeap hd₁
  have hnoheap₂ := CallExit.junk_noHeap hd₂
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to [SliceIntoIter.iter_into_iter]
  minirust_call' hIi entering 2
  simp only [soloMachine, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_walk_to_block 6 0
  obtain ⟨hkn, hfr, hA⟩ := hU1 ()
  obtain ⟨hb0, hp0, hpt0, hNm, hs, hbor, hext⟩ := hU0 ()
  obtain ⟨-, hes, hesa, hsz, hsz2, hal, hN, hNs, ha1', hI⟩ := hU ()
  subst ha1'
  have hsN : ((sz : Int) * N).toNat = sz * N := by rw [← Int.natCast_mul, Int.toNat_natCast]
  have R := fun L k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 d1 d18 d2 d10 acc c ho e0 h0 e1 h1 hd1 e13 h13 e18 h18 hd18 e19 h19 e2 h2 hd2 e7 h7 e9 h9 e10 h10 hd10 e12 h12
      (hcl : EachAt pre.length (fun a k => (a.live = false ∧ a.kind = .Stack) ∨ (a.kind = .Heap ∧ ∃ ab, some (kn, an) = some (k, ab)) ∨ k = k0 ∨ k = k1 ∨ k = k13 ∨ k = k18 ∨ k = k19 ∨ k = k2 ∨ k = k7 ∨ k = k9 ∨ k = k10 ∨ k = k12) L) hbf hext' =>
    sliceConcat_rest o prog gp fp vp ns pt ptT es sz al hb0 hp0 hpt0 hes hesa hsz hsz2 hal pre L r raddr hslot hr k0 k1 k13 k18 k19 k2 k7 k9 k10 k12 x0 x1 x13 x18 x19 x2 x7 x9 x10 x12 d1 d18 d2 d10
      (some (kn, an)) N n ks0 a0 hq m s q (List.replicate (sz * N) .Uninit) ho e0 h0 e1 h1 hd1 e13 h13 e18 h18 hd18 e19 h19 e2 h2 hd2 e7 h7 e9 h9 e10 h10 hd10 e12 h12 hcl hbf
      List.length_replicate hNm (by omega) hs hbor hext' acc cf callers nb ub c out
  simp only [concatFrame, soloMachine] at R
  refine ReachesF.mono (ReachesF.floor (R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?d1 ?d18 ?d2 ?d10 _ _ ?ho ?e0 ?h0 ?e1 ?h1 ?hd1 ?e13 ?h13 ?e18 ?h18 ?hd18 ?e19 ?h19 ?e2 ?h2 ?hd2 ?e7 ?h7 ?e9 ?h9 ?e10 ?h10 ?hd10 ?e12 ?h12 ?hcl ?hbf ?hext) ?hd) ?hI (fun _ _ h => h)
  case hd => simp [Entry.depth]
  case e1 => minirust_lookup; rfl
  case e18 => minirust_lookup; rfl
  case e2 => minirust_lookup; rfl
  case e10 => minirust_lookup; rfl
  case hI =>
    intro mm h
    refine ⟨kn, an, by omega, ⟨hA, hfr⟩, ?_⟩
    obtain ⟨junk, ac, ch, h1, h2, h3⟩ := h
    exact ⟨junk, ac, ch, h1, h2 _ _ rfl, h3⟩
  case ho => omega
  case hcl =>
    simp only [EachAt.append_iff, EachAt.cons_iff, EachAt.nil, and_true]
    repeat' apply And.intro
    all_goals first
      | exact EachAt.of_dead (by assumption) (fun _ _ h => .inl h)
      | (simp; done)
      | (refine .inr (.inr ?_); omega)
      | (refine .inr (.inl ⟨by trivial, an, ?_⟩); rw [Option.some.injEq, Prod.mk.injEq]; exact ⟨by omega, rfl⟩)
  case hbf =>
    intro kb ab h
    cases h
    refine ⟨by omega, ?_, by omega, by omega, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩
    rw [hkn]
    minirust_lookup
    try simp [hsN]
  case hext =>
    intro L0 len j d s q g1 g2
    refine hext _ _ kn an (by omega) ?_ (by omega) (by omega) hA hfr L0 len j d s q g1 (g2 _ _ rfl)
    all_goals (unfold LocalAddr; omega)
  case e7 => simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append, Nat.cast_zero]; minirust_lookup; try rfl
  case e12 => simp only [ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, Nat.cast_zero, Int.mul_zero, Int.add_zero]; minirust_lookup; try rfl
  all_goals first
    | rfl
    | assumption
    | (unfold LocalAddr; omega)
    | (minirust_lookup; done)
    | (minirust_lookup; rfl)

end MiniRust.Library
