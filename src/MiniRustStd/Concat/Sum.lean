import MiniRustTools.Types.Literals
import MiniRustTools.Calls.Walk
import MiniRustStd.Concat.Defs
import MiniRustStd.Iter.MapSum
import MiniRustTools.Closures.RefClone

/-!
# `concat`: the sum of the lengths

The capacity that `concat` reserves.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure of `concat`'s sum**: the length of the sequence `*x`, from what `V::borrow` returns on it. -/
theorem concatLen_closure (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConcatLen.Names) (vt pt : Ty) (es sz al : Nat) (hb : ConcatLen.Body prog ns vt es pt sz al) (hp : ConcatLen.Ptrs fp ns) (hvt : vt.layout T = .Sized es 8) (hpt : pt.layout T = .Sized sz al)
    (hsz : 0 < sz) (hal : ElemAlign al)
    (pre : List Allocation) (kx : Nat) (px : Int) (hx : SliceRef es 8 pre 1 (some (kx, px))) (q : Option (Nat × Int)) (n : Nat) (hQ : SliceRef sz al pre n q)
    (hbor : Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes kx px) pre (vecPtr al q ++ (u64Bytes n).toList) pre) :
    ClosureTo o prog gp fp vp ns.concat__closure_0_ 0 1 ⟨sharedRefTy es 8, 8, 8⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ [] (ptrBytes kx px) pre (u64Bytes n).toList [] pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, ConcatLen.concat__closure_0_ ns vt es pt sz al, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (([] : Bytes) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_of_getElem?_eq hE1
  rw [hset]
  replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
  have hrke : ke ≠ r := hrl0.2
  have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
  have hqk : ∀ k a, q = some (k, a) → k < pre.length := fun k a h => by
    subst h; obtain ⟨_, _, _, _, _, _, hS, -⟩ := hQ; exact (List.getElem?_eq_some_iff.mp hS).1
  have hqr : ∀ k a, q = some (k, a) → k ≠ r := fun k a h => by have := hqk k a h; have := hrl0.1; (try simp only [List.length_append] at this); omega
  replace hx := (hx.append L).append L2
  replace hQ := (hQ.append L).append L2
  replace hbor := (hbor.append L).append L2
  clear hset hkel hke hqk hrl0
  generalize pre ++ L ++ L2 = A0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, rfl, hsm, ⟨hsa1, hsa2, hsa3⟩, hszn⟩ := hx
  have hSI : (S.length : Int) = es := by rw [hSl]; simp
  rw [Nat.mul_one] at hszn
  obtain ⟨-, ⟨pb, hpb⟩, _, lsb, blb, stb, rfl, hnb, hBo⟩ := hbor
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hLe := fun pre k r raddr x0 x1 acc cf callers nb ub c out => sliceLen_summary o prog gp fp vp ns.SliceLen pt sz al h_SliceLen p_SliceLen hpt hsz hal pre k r raddr x0 x1 acc cf callers nb ub c out q n n
  dsimp only [sliceRefV, Run1, Behind] at *
  simp only [FnIn, FnAt, Map.get?] at hpb hnb
  have hmk := Ty.meta_kind_of_sized hvt
  simp only [T, x86_64] at hvt
  simp only [List.length_nil, List.nil_append, ptrBytes, List.toList_toArray] at hE1 hE2 hE3 hBo ⊢
  have hQ0 := hQ
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    simp only [vecPtr, vecPtrAt, vecAddr, Nat.cast_zero, u64Bytes_align hal, u64Bytes_zero] at hBo hLe ⊢
    simp only [alignBytes, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at hBo hLe ⊢
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_walk_to [MiniRust.refFn]
    minirust_call2 hBo entering 2
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 hLe entering 2
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts
  · obtain ⟨sa', als', kks', sl', S', sr', hS', hSl', rfl, hsm', ⟨hsa1', hsa2', hsa3'⟩, hszn'⟩ := hQ
    have hSI' : (S'.length : Int) = sz * n := by exact_mod_cast hSl'
    have hSJ : (S'.length : Int) ≤ (n : Int) * sz ∧ (n : Int) * sz ≤ S'.length := by rw [hSI', Int.mul_comm]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    obtain ⟨hSJ1, hSJ2⟩ := hSJ
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := sizeFacts hsz hszn'
    simp only [vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append] at hBo hLe ⊢
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_walk_to [MiniRust.refFn]
    minirust_call2 hBo entering 2
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceLen.slice_len]
    minirust_call2 hLe entering 2
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

/-- **The number of elements that `concat` reserves**: `self.iter().map(|slice| slice.borrow().len()).sum()`, for any element type `V` whose `borrow` runs
as `hbor` states. -/
theorem concatSum (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsS : MapSum.Names) (nsM : MapFold.Names) (nsF : SliceFold.Names) (nsC : MapFoldCall.Names) (nsA : SumCall.Names) (ns : ConcatLen.Names)
    (vt pt : Ty) (es sz al : Nat)
    (hbS : MapSum.Body prog nsS .Unsigned concatMapF 16) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM .Unsigned concatMapF 16 [] sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 []) (hpM : MapFold.Ptrs fp nsM)
    (hbF : SliceFold.Body prog nsF 0 1 vt es 8 (.Int ⟨.Unsigned, 8⟩) [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] es) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 (sharedRefTy es 8) .Unsigned) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA .Unsigned) (hpA : SumCall.Ptrs fp nsA) (hb : ConcatLen.Body prog ns vt es pt sz al) (hp : ConcatLen.Ptrs fp ns)
    (hn1 : nsS.Map_fold = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Iter_fold) (hn3 : nsF.fold_none__closure_0_ = nsC._closure_0____closure_0_)
    (hn4 : nsC.cmp___closure_0_ = nsA.sum__closure_0_) (hn5 : nsC.map_max__closure_0_ = ns.concat__closure_0_)
    (hvt : vt.layout T = .Sized es 8) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % 8 = 0) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al)
    (pre : List Allocation) (ks0 : Nat) (a0 : Int) (n : Nat) (hq : SliceRef es 8 pre n (some (ks0, a0))) (m : Nat → Nat) (q : Nat → Option (Nat × Int))
    (hs : ∀ i, i < n → SliceRef sz al pre (m i) (q i))
    (hbor : ∀ i, i < n → Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy es 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes ks0 (a0 + es * i)) pre (vecPtr al (q i) ++ (u64Bytes (m i)).toList) pre)
    (hN : concatLen m n < 18446744073709551616) :
    Fn1To o prog gp fp vp nsS.Map_sum (mapV concatMapF 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) pre (u64Bytes (concatLen m n)).toList pre := by
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hle : ∀ i, i ≤ n → concatLen m i < 18446744073709551616 := fun i hi => Nat.lt_of_le_of_lt (concatLen_le m hi) hN
  have hm : ∀ i, i < n → m i < 18446744073709551616 := fun i hi => Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (hle (i + 1) hi)
  have h := (sliceMapSum o prog gp fp vp nsS nsM nsF nsC nsA .Unsigned concatMapF [] 16 0 0 1 vt es 8 hbS hpS hbM hpM hbF hpF hbC hpC hbA hpA hn1 hn2 hn3 hn4
    hvt hes hes2 hesa (.inr (.inr (.inr rfl))) (.inl rfl) rfl (by decide) (by decide) pre n (some (ks0, a0)) hq (fun _ => []) (fun i => (m i : Int)) (fun _ _ => rfl)
    (fun i hi => by
      have hx : SliceRef es 8 pre 1 (some (ks0, a0 + es * i)) := by
        obtain ⟨sa, als, kd, sl, S, sr, h1, h2, h3, h4, h5, h6⟩ := hq.drop hesa (Nat.le_of_lt hi)
        have e : es * (n - i) = es + es * (n - i - 1) := by
          obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel, Nat.mul_succ, Nat.add_comm]
        have e2 : (S.take es).length = es := by rw [List.length_take]; omega
        have e3 : (S.drop es).length = S.length - es := List.length_drop
        rw [Int.natCast_mul] at h3 h4
        refine ⟨sa, als, kd, sl, S.take es, S.drop es ++ sr, by rw [h1]; simp only [List.append_assoc]; rw [← List.append_assoc (S.take _), List.take_append_drop], by omega, h3, h4, ?_, by omega⟩
        obtain ⟨g1, g2, g3⟩ := h5
        exact ⟨g1, g2, by rw [List.length_append]; omega⟩
      rw [hn5]
      exact concatLen_closure o prog gp fp vp ns vt pt es sz al hb hp hvt hpt hsz hal pre ks0 (a0 + es * i) hx (q i) (m i) (hs i hi) (hbor i hi))
    (fun i hi => ⟨Int.natCast_nonneg _, by have := hm i hi; omega⟩)
    (fun j hj => by rw [concatLen_sum]; exact ⟨Int.natCast_nonneg _, by have := hle j hj; omega⟩)
    (ptrBytes ks0 a0 ++ ptrBytes ks0 (a0 + es * n)) ⟨by decide, by decide, .inr ⟨0, by decide, rfl, by simp [vecPtr, vecPtrAt]⟩⟩ (.Tuple []) hz).2
  rw [concatLen_sum] at h
  exact h

/-- The sum for no sequence (a dangling slice). -/
theorem concatSum_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsS : MapSum.Names) (nsM : MapFold.Names) (nsF : SliceFold.Names) (nsC : MapFoldCall.Names) (nsA : SumCall.Names) (ns : ConcatLen.Names)
    (vt pt : Ty) (es sz al : Nat)
    (hbS : MapSum.Body prog nsS .Unsigned concatMapF 16) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM .Unsigned concatMapF 16 [] sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 []) (hpM : MapFold.Ptrs fp nsM)
    (hbF : SliceFold.Body prog nsF 0 1 vt es 8 (.Int ⟨.Unsigned, 8⟩) [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] es) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 (sharedRefTy es 8) .Unsigned) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA .Unsigned) (hpA : SumCall.Ptrs fp nsA) (hb : ConcatLen.Body prog ns vt es pt sz al) (hp : ConcatLen.Ptrs fp ns)
    (hn1 : nsS.Map_fold = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Iter_fold) (hn3 : nsF.fold_none__closure_0_ = nsC._closure_0____closure_0_)
    (hn4 : nsC.cmp___closure_0_ = nsA.sum__closure_0_) (hn5 : nsC.map_max__closure_0_ = ns.concat__closure_0_)
    (hvt : vt.layout T = .Sized es 8) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % 8 = 0) (pre : List Allocation) :
    Fn1To o prog gp fp vp nsS.Map_sum (mapV concatMapF 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (vecPtr 8 none ++ vecPtr 8 none) pre (u64Bytes (0 : Nat)).toList pre := by
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have e : vecPtrAt 8 none ((es : Int) * (0 : Nat)) = vecPtr 8 none := by simp [vecPtr, vecPtrAt]
  have h := (sliceMapSum o prog gp fp vp nsS nsM nsF nsC nsA .Unsigned concatMapF [] 16 0 0 1 vt es 8 hbS hpS hbM hpM hbF hpF hbC hpC hbA hpA hn1 hn2 hn3 hn4
    hvt hes hes2 hesa (.inr (.inr (.inr rfl))) (.inl rfl) rfl (by decide) (by decide) pre 0 none rfl (fun _ => []) (fun _ => 0) (fun _ _ => rfl)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun j hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ⟨Int.le_refl _, by decide⟩)
    (vecPtr 8 none ++ vecPtr 8 none) ⟨by decide, by decide, .inr ⟨0, by decide, rfl, by rw [e]; simp [vecPtr]⟩⟩ (.Tuple []) hz).2
  exact h

end MiniRust.Library
