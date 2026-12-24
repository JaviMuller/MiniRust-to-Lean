import MiniRustLean.Library.MapCollect
import MiniRustLean.Library.SliceFold
import MiniRustLean.Library.SliceSizeHint

/-!
# `s.iter().map(f).collect::<Vec<U>>()`

The caller gives one `ClosureTo` per element, on the pointer to it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

theorem vecPtrAt_length (al : Nat) (off : Int) : ∀ q, (vecPtrAt al q off).length = 8
  | none => rfl
  | some _ => rfl

/-- The addresses of a slice. -/
theorem _root_.MiniRust.SliceRef.addr {sz al n : Nat} {A : List Allocation} (hal : ElemAlign al) :
    ∀ {q : Option (Nat × Int)}, SliceRef sz al A n q → 0 < vecAddr al q ∧ vecAddr al q + sz * n < 18446744073709551616
  | none, h => by
    have := hal.pos; have := hal.le
    obtain rfl : n = 0 := h
    simp only [vecAddr]; constructor <;> simp <;> omega
  | some (k, a), ⟨sa, als, kd, sl, S, sr, _, hS, ha, _, ⟨h0, h1, h2⟩, _⟩ => by
    have hS' : (S.length : Int) = sz * n := by exact_mod_cast hS
    simp only [vecAddr]; push_cast at h2; constructor <;> omega

/-- The pointer to an element of a slice. -/
theorem _root_.MiniRust.SliceRef.item {sz al n : Nat} {A : List Allocation} (hsz : 0 < sz) (hsa : sz % al = 0) {q : Option (Nat × Int)} (h : SliceRef sz al A n q)
    {i : Nat} (hi : i < n) : ∃ v, TypedAt A (sharedRefTy sz al) v (vecPtrAt al q (sz * (i : Nat))) := by
  rcases q with _ | ⟨k, a⟩
  · obtain rfl : n = 0 := h
    omega
  · obtain ⟨sa, als, kd, sl, S, sr, hk, hS, rfl, hal, ⟨h0, h1, h2⟩, hle⟩ := h
    have m1 : sz * i + sz ≤ sz * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    have e0 : S = S.take (sz * i) ++ ((S.drop (sz * i)).take sz ++ S.drop (sz * i + sz)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have l1 : (S.take (sz * i)).length = sz * i := by rw [List.length_take]; omega
    have l2 : ((S.drop (sz * i)).take sz).length = sz := by rw [List.length_take, List.length_drop]; omega
    have l3 : (S.drop (sz * i + sz)).length = S.length - (sz * i + sz) := List.length_drop
    have hk' : A[k]? = some ⟨((sl ++ S.take (sz * i)) ++ ((S.drop (sz * i)).take sz ++ (S.drop (sz * i + sz) ++ sr))).toArray, sa, als, kd, true, ()⟩ := by
      rw [hk]; congr 3
      conv => lhs; rw [e0]
      simp only [List.append_assoc]
    have ha : sa + ((sl ++ S.take (sz * i)).length : Nat) = sa + sl.length + sz * (i : Nat) := by
      rw [List.length_append, l1]; push_cast; omega
    have := TypedAt.ref (al := al) hk' l2 hsz (by omega) (by
        rw [ha, Int.add_emod, hal, Int.mul_emod, show (sz : Int) % al = 0 by exact_mod_cast hsa]; simp)
      ⟨h0, h1, by simp only [List.length_append, l1, l2, l3]; push_cast at h2 ⊢; omega⟩ .Immutable
    rw [ha] at this
    exact ⟨_, this⟩

/-- A `slice::Iter<T>` over a slice. -/
theorem _root_.MiniRust.SliceRef.iter {sz al n : Nat} {A : List Allocation} (hal : ElemAlign al) {q : Option (Nat × Int)} (h : SliceRef sz al A n q) :
    ∃ v, TypedAt A (iterV sliceIterF).ty v (vecPtr al q ++ vecPtrAt al q (sz * (n : Nat))) := by
  obtain ⟨h1, h2⟩ := h.addr hal
  have m0 : (0 : Int) ≤ sz * (n : Nat) := Int.mul_nonneg (by omega) (by omega)
  have hp : ∃ p1 p2, encode_ptr (P := BasicProvenance) p1 = .ok (vecPtr al q) ∧ encode_ptr (P := BasicProvenance) p2 = .ok (vecPtrAt al q (sz * (n : Nat))) := by
    rcases q with _ | ⟨k, a⟩
    · simp only [vecAddr] at h1 h2
      exact ⟨_, _, Entry.encode_ptr_none (by omega) (by omega), Entry.encode_ptr_none (by omega) (by omega)⟩
    · simp only [vecAddr] at h1 h2
      exact ⟨_, _, Entry.encode_ptr_bytes (by omega) (by omega), Entry.encode_ptr_bytes (by omega) (by omega)⟩
  obtain ⟨p1, p2, e1, e2⟩ := hp
  have l1 := vecPtr_length al q
  have l2 := vecPtrAt_length al (sz * (n : Nat)) q
  have t1 : TypedAt A (.Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none) (.Tuple [.Ptr ⟨p1, none⟩]) (vecPtr al q) :=
    TypedAt.tuple1 (sz := 8) (al := 8) (TypedAt.raw e1) rfl (by omega) rfl l1
  refine ⟨.Tuple [.Tuple [.Ptr ⟨p1, none⟩], .Ptr ⟨p2, none⟩, .Tuple []], ?_⟩
  refine TypedAt.tuple (hl := by rw [List.length_append, l1, l2]; rfl) (hf := FieldsAt.cons t1 (n := 8) rfl (by simp [l1, l2]) (by
      rw [List.drop_zero, ← l1, List.take_left])
    (FieldsAt.cons (TypedAt.raw e2) (n := 8) rfl (by simp [l1, l2]) (by rw [← l1, List.drop_left, l1, ← l2, List.take_length])
      (FieldsAt.cons (TypedAt.unit A) (n := 0) rfl (by simp [l1, l2]) (by simp) (show FieldsAt A _ [] [] from trivial)))) (hpad := ?_)
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have s1 : (Ty.Tuple [(0, Ty.Ptr (.Raw .None))] ⟨8, 8, none⟩ none).sizeN = 8 := rfl
  have s2 : (Ty.Ptr (.Raw .None)).sizeN = 8 := rfl
  rw [s1, s2] at hf
  simp [l1, l2] at hi; omega

/-- `mapFills` for `s.iter().map(f)`. -/
theorem sliceMapFills (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsF : ForEach.Names) (nsR : SliceFoldUnit.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (pt : Ty) (es ea : Nat) (rt : Ty) (rs ral : Nat)
    (hbF : ForEach.Body prog nsF mf sz sliceIterF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : SliceFoldUnit.Body prog nsR tot pt es ea fl fs fa es (sharedRefTy es ea) rt rs ral rs) (hpR : SliceFoldUnit.Ptrs fp nsR)
    (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Iter_fold)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (hpt : pt.layout T = .Sized es ea) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hea : ElemAlign ea)
    (pre : List Allocation) (n : Nat) (q : Option (Nat × Int)) (hq : SliceRef es ea pre n q)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ n → (env i).length = fs)
    (hres : ∀ i, i < n → (res i).length = rs) (hresT : ∀ i, i < n → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < n → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa ⟨sharedRefTy es ea, 8, 8⟩ ⟨rt, rs, ral⟩ (env i)
      (vecPtrAt ea q (es * (i : Nat))) pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout sliceIterF fl fs fa mf sz (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hsz : rs * n ≤ 9223372036854775807) :
    ForEachFills o prog gp fp vp nsF.Map_for_each (mapV mf sz) mb rs ral n ((List.range n).flatMap res) pre := by
  obtain ⟨vi, hI⟩ := hq.iter hea
  have hIv : ∀ B : List Allocation, B.take pre.length = pre → SliceRef es ea B n q := fun B hB => by
    have := hq.append (B.drop pre.length)
    rwa [show pre ++ B.drop pre.length = B by
      conv => lhs; arg 1; rw [← hB]
      exact List.take_append_drop _ _] at this
  have hc' : ∀ i, i < n → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa ⟨sharedRefTy es ea, 8, 8⟩ ⟨rt, rs, ral⟩ (env i)
      ((fun i : Nat => vecPtrAt ea q (es * (i : Nat))) (0 + i)) pre (res i) (env (i + 1)) pre := fun i hi => by
    simp only [Nat.zero_add]; exact hc i hi
  refine mapFills o prog gp fp vp nsR.MapFoldCallUnit nsR.MapFoldDrop nsF mf sliceIterF fl sz fs fa tot (sharedRefTy es ea) rt rs ral hbR.MapFoldCallUnit hpR.MapFoldCallUnit
    hbR.MapFoldDrop hpR.MapFoldDrop hbF hpF rfl hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 pre n 0 (fun i => vecPtrAt ea q (es * (i : Nat))) res env henv
    ?_ hres hresT hc' hsz _ mb hm (by rw [List.length_append, vecPtr_length, vecPtrAt_length]) _ vf hI hF (fun A => SliceRef es ea A n q) hIv ?_
  · intro i hi
    simp only [Nat.zero_add]
    exact ⟨vecPtrAt_length _ _ _, hq.item hes hesa hi⟩
  · intro A mid post E E' hA hE hT hrow hdrop
    obtain ⟨vE, hT⟩ := hT
    rw [hn4]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨-, rfl, rfl⟩ := hrow
      obtain ⟨a1, a2⟩ := hq.addr hea
      have e : vecPtrAt ea q (es * ((0 : Nat) : Int)) = vecPtr ea q := by rcases q with _ | ⟨k, a⟩ <;> simp [vecPtrAt, vecPtr]
      rw [e]
      exact sliceFoldUnit_nil o prog gp fp vp nsR tot pt es ea fl fs fa (sharedRefTy es ea) rt rs ral hbR hpR hpt hes hesa hea htot8 htot2 (by omega) q
        ⟨a1, by simpa using a2⟩ E A post hE vE hT hdrop
    · rcases q with _ | ⟨ks, a⟩
      · obtain rfl : n = 0 := hq
        omega
      · exact sliceFoldUnit_cons o prog gp fp vp nsR tot pt es ea fl fs fa (sharedRefTy es ea) rt rs ral hbR hpR hpt hes hesa hea htot8 htot2 (by omega) n hn ks a E E'
          A mid post hE vE hT hrow hdrop

/-- **`s.iter().map(f).collect::<Vec<U>>()`** over a slice `q` of `n > 0` elements of `es` bytes: a `Vec` of capacity `n` with the results `res 0`, `res 1`, … of the
calls of `f` on the pointers to the elements. -/
theorem collectSlice_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : ForEach.Names) (nsR : SliceFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : SliceSizeHint.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (pt : Ty) (es ea : Nat) (rt : Ty) (rs ral : Nat)
    (hbC : Collect.Body prog nsC sz mf rs ral) (hpC : Collect.Ptrs fp nsC)
    (hbF : ForEach.Body prog nsF mf sz sliceIterF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : SliceFoldUnit.Body prog nsR tot pt es ea fl fs fa es (sharedRefTy es ea) rt rs ral rs) (hpR : SliceFoldUnit.Ptrs fp nsR)
    (hbH : MapSizeHint.Body prog nsH mf sz) (hpH : MapSizeHint.Ptrs fp nsH) (hbS : SliceSizeHint.Body prog nsS es) (hpS : SliceSizeHint.Ptrs fp nsS)
    (hn1 : nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint) (hn2 : nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint)
    (hn3 : nsH.range_size_hint = nsS.Iter_size_hint) (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Iter_fold)
    (hn5 : nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (hpt : pt.layout T = .Sized es ea) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hea : ElemAlign ea)
    (pre : List Allocation) (n : Nat) (q : Option (Nat × Int)) (hq : SliceRef es ea pre n q)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ n → (env i).length = fs)
    (hres : ∀ i, i < n → (res i).length = rs) (hresT : ∀ i, i < n → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < n → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa ⟨sharedRefTy es ea, 8, 8⟩ ⟨rt, rs, ral⟩ (env i)
      (vecPtrAt ea q (es * (i : Nat))) pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout sliceIterF fl fs fa mf sz (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hn : 0 < n) (hcs : (rs : Int) * (n : Nat) ≤ 9223372036854775800) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % ral = 0 ∧ 0 < an ∧ an + rs * (n : Nat) < 18446744073709551616 ∧ Fresh pre an (rs * (n : Nat))) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr (n : Nat) (vecPtr ral (some (kn, an))) (n : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨((List.range n).flatMap res).toArray, an, ral, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC sz mf rs ral) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hcs' : rs * n ≤ 9223372036854775807 := by
    have : ((rs * n : Nat) : Int) = rs * (n : Nat) := Int.natCast_mul _ _
    omega
  have hn64 : n < 18446744073709551616 := by
    have := Nat.le_mul_of_pos_left n hrs; omega
  have hil : (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))).length = 16 := by rw [List.length_append, vecPtr_length, vecPtrAt_length]
  have hh := mapSizeHint o prog gp fp vp nsH mf sz hbH hpH sliceIterF fl fs fa hfs _ (env 0) mb hm hil (henv 0 (by omega)) n hn64 pre
    (hn3 ▸ sliceSizeHint o prog gp fp vp nsS es ea hbS hpS hes hes2 hea n q pre hq)
  obtain ⟨vi, hI⟩ := hq.iter hea
  have hf := sliceMapFills o prog gp fp vp _ nsR mf fl sz fs fa tot pt es ea rt rs ral hbF hpF
    hbR hpR hn4 hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 hpt hes hes2 hesa hea pre n q hq res env henv hres hresT hc mb hm vf hF hcs'
  have hM := hm.typed hfa.pos hfs hil (henv 0 (by omega)) hI hF
  exact collect_summary o prog gp fp vp nsC sz mf rs ral hbC hpC hrs hrs2 hral hm.1 hm.2.1 hm.pos mb
    (hm.length hil (henv 0 (by omega))) _ pre hM n _ hn hcs (hn1 ▸ hh) (hn2 ▸ hh) (hn5 ▸ hf)

/-- `collectSlice_summary` of an empty slice: the empty `Vec`, without a buffer. -/
theorem collectSlice_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : ForEach.Names) (nsR : SliceFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : SliceSizeHint.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (pt : Ty) (es ea : Nat) (rt : Ty) (rs ral : Nat)
    (hbC : Collect.Body prog nsC sz mf rs ral) (hpC : Collect.Ptrs fp nsC)
    (hbF : ForEach.Body prog nsF mf sz sliceIterF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : SliceFoldUnit.Body prog nsR tot pt es ea fl fs fa es (sharedRefTy es ea) rt rs ral rs) (hpR : SliceFoldUnit.Ptrs fp nsR)
    (hbH : MapSizeHint.Body prog nsH mf sz) (hpH : MapSizeHint.Ptrs fp nsH) (hbS : SliceSizeHint.Body prog nsS es) (hpS : SliceSizeHint.Ptrs fp nsS)
    (hn1 : nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint) (hn2 : nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint)
    (hn3 : nsH.range_size_hint = nsS.Iter_size_hint) (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Iter_fold)
    (hn5 : nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (hpt : pt.layout T = .Sized es ea) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hea : ElemAlign ea)
    (pre : List Allocation) (n : Nat) (q : Option (Nat × Int)) (hq : SliceRef es ea pre n q)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ n → (env i).length = fs)
    (hres : ∀ i, i < n → (res i).length = rs) (hresT : ∀ i, i < n → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < n → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa ⟨sharedRefTy es ea, 8, 8⟩ ⟨rt, rs, ral⟩ (env i)
      (vecPtrAt ea q (es * (i : Nat))) pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout sliceIterF fl fs fa mf sz (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hn : n = 0) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr ral none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC sz mf rs ral) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  subst hn
  have hcs' : rs * 0 ≤ 9223372036854775807 := by omega
  have hn64 : 0 < 18446744073709551616 := by omega
  have hil : (vecPtr ea q ++ vecPtrAt ea q (es * (0 : Nat))).length = 16 := by rw [List.length_append, vecPtr_length, vecPtrAt_length]
  have hh := mapSizeHint o prog gp fp vp nsH mf sz hbH hpH sliceIterF fl fs fa hfs _ (env 0) mb hm hil (henv 0 (by omega)) 0 hn64 pre
    (hn3 ▸ sliceSizeHint o prog gp fp vp nsS es ea hbS hpS hes hes2 hea 0 q pre hq)
  obtain ⟨vi, hI⟩ := hq.iter hea
  have hf := sliceMapFills o prog gp fp vp _ nsR mf fl sz fs fa tot pt es ea rt rs ral hbF hpF
    hbR hpR hn4 hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 hpt hes hes2 hesa hea pre 0 q hq res env henv hres hresT hc mb hm vf hF hcs'
  have hM := hm.typed hfa.pos hfs hil (henv 0 (by omega)) hI hF
  exact collect_zero_summary o prog gp fp vp nsC sz mf rs ral hbC hpC hrs hrs2 hral hm.1 hm.2.1 hm.pos mb
    (hm.length hil (henv 0 (by omega))) _ pre hM _ (hn1 ▸ hh) (hn2 ▸ hh) (hn5 ▸ hf)

end MiniRust.Library
