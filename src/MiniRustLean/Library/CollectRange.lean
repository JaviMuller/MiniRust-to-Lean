import MiniRustLean.Library.MapCollect
import MiniRustLean.Library.RangeFold

/-!
# `(s..e).map(f).collect::<Vec<U>>()`

The caller gives one `ClosureTo` per item.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `Range<usize>`'s fields. -/
abbrev rangeF : List (Nat × Ty) := [(0, .Int ⟨.Unsigned, 8⟩), (8, .Int ⟨.Unsigned, 8⟩)]

/-- A `usize`. -/
theorem TypedAt.usize {pre : List Allocation} {n : Nat} (hn : n < 18446744073709551616) :
    TypedAt pre (.Int ⟨.Unsigned, 8⟩) (.Int n) (u64Bytes n).toList :=
  TypedAt.int pre (Entry.encodeInt_u64 (by omega) (by exact_mod_cast hn)) (by decide)

/-- A `Range<usize>`. -/
theorem TypedAt.range {pre : List Allocation} {s e : Nat} (hs : s < 18446744073709551616) (he : e < 18446744073709551616) :
    TypedAt pre (iterV rangeF).ty (.Tuple [.Int s, .Int e]) ((u64Bytes s).toList ++ (u64Bytes e).toList) := by
  refine TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons (TypedAt.usize hs) (n := 8) rfl (by simp [u64Bytes]) rfl
    (FieldsAt.cons (TypedAt.usize he) (n := 8) rfl (by simp [u64Bytes]) rfl (show FieldsAt pre _ [] [] from trivial))) (hpad := ?_)
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have e2 : (Ty.Int ⟨.Unsigned, 8⟩).sizeN = 8 := rfl
  rw [e2] at hf
  simp [u64Bytes] at hi; omega

/-- `mapFills` for `(s..e).map(f)`. -/
theorem rangeMapFills (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsF : ForEach.Names) (nsR : RangeFoldUnit.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (rt : Ty) (rs ral : Nat)
    (hbF : ForEach.Body prog nsF mf sz rangeF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : RangeFoldUnit.Body prog nsR tot fl fs fa usizeV.ty rt rs ral rs) (hpR : RangeFoldUnit.Ptrs fp nsR)
    (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Range_fold)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (pre : List Allocation) (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ e - s → (env i).length = fs)
    (hres : ∀ i, i < e - s → (res i).length = rs) (hresT : ∀ i, i < e - s → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < e - s → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa usizeV ⟨rt, rs, ral⟩ (env i) (u64Bytes (s + i : Nat)).toList
      pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout rangeF fl fs fa mf sz ((u64Bytes s).toList ++ (u64Bytes e).toList) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hsz : rs * (e - s) ≤ 9223372036854775807) :
    ForEachFills o prog gp fp vp nsF.Map_for_each (mapV mf sz) mb rs ral (e - s) ((List.range (e - s)).flatMap res) pre := by
  have hI := TypedAt.range (pre := pre) hs he
  refine mapFills o prog gp fp vp nsR.MapFoldCallUnit nsR.MapFoldDrop nsF mf rangeF fl sz fs fa tot usizeV.ty rt rs ral hbR.MapFoldCallUnit hpR.MapFoldCallUnit
    hbR.MapFoldDrop hpR.MapFoldDrop hbF hpF rfl hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 pre (e - s) s (fun i => (u64Bytes i).toList) res env henv
    ?_ hres hresT hc hsz _ mb hm (by simp [u64Bytes]) _ vf hI hF (fun _ => True) (fun _ _ => trivial) ?_
  · intro i hi
    exact ⟨by simp [u64Bytes], _, TypedAt.usize (by omega)⟩
  · intro A mid post E E' _ hE hT hrow hdrop
    obtain ⟨vE, hT⟩ := hT
    rw [hn4]
    exact rangeFoldUnit o prog gp fp vp nsR tot fl fs fa usizeV.ty rt rs ral hbR hpR htot8 htot2 (by omega) s e hs he E E' A mid post hE vE hT hrow hdrop

/-- **`(s..e).map(f).collect::<Vec<U>>()`**, `s < e`: a `Vec` of capacity `e - s` with the results `res 0`, `res 1`, … of the calls of `f`. -/
theorem collectRange_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : ForEach.Names) (nsR : RangeFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : RangeSizeHint.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (rt : Ty) (rs ral : Nat)
    (hbC : Collect.Body prog nsC sz mf rs ral) (hpC : Collect.Ptrs fp nsC)
    (hbF : ForEach.Body prog nsF mf sz rangeF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : RangeFoldUnit.Body prog nsR tot fl fs fa usizeV.ty rt rs ral rs) (hpR : RangeFoldUnit.Ptrs fp nsR)
    (hbH : MapSizeHint.Body prog nsH mf sz) (hpH : MapSizeHint.Ptrs fp nsH) (hbS : RangeSizeHint.Body prog nsS) (hpS : RangeSizeHint.Ptrs fp nsS)
    (hn1 : nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint) (hn2 : nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint)
    (hn3 : nsH.range_size_hint = nsS.range_size_hint) (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Range_fold)
    (hn5 : nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (pre : List Allocation) (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ e - s → (env i).length = fs)
    (hres : ∀ i, i < e - s → (res i).length = rs) (hresT : ∀ i, i < e - s → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < e - s → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa usizeV ⟨rt, rs, ral⟩ (env i) (u64Bytes (s + i : Nat)).toList
      pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout rangeF fl fs fa mf sz ((u64Bytes s).toList ++ (u64Bytes e).toList) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hse : s < e) (hcs : (rs : Int) * (e - s : Nat) < 4611686018427387904) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 sz →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % ral = 0 ∧ 0 < an ∧ an + rs * (e - s : Nat) < 18446744073709551616 ∧ Fresh pre an (rs * (e - s : Nat))) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr (e - s : Nat) (vecPtr ral (some (kn, an))) (e - s : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨((List.range (e - s)).flatMap res).toArray, an, ral, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC sz mf rs ral) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hcnt : 0 < e - s := by omega
  have hcs' : rs * (e - s) ≤ 9223372036854775807 := by
    have : ((rs * (e - s) : Nat) : Int) = rs * (e - s : Nat) := Int.natCast_mul _ _
    omega
  have hh := mapSizeHint o prog gp fp vp nsH mf sz hbH hpH rangeF fl fs fa hfs _ (env 0) mb hm (by simp [u64Bytes]) (henv 0 (by omega)) (e - s) (by omega) pre
    (hn3 ▸ rangeSizeHint o prog gp fp vp nsS hbS hpS s e hs he pre)
  have hI := TypedAt.range (pre := pre) hs he
  have hf := rangeMapFills o prog gp fp vp _ nsR mf fl sz fs fa tot rt rs ral hbF hpF
    hbR hpR hn4 hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 pre s e hs he res env henv hres hresT hc mb hm vf hF hcs'
  have hM := hm.typed hfa.pos hfs (by simp [u64Bytes]) (henv 0 (by omega)) hI hF
  exact collect_summary o prog gp fp vp nsC sz mf rs ral hbC hpC hrs hrs2 hral hm.1 hm.2.1 hm.pos mb
    (hm.length (by simp [u64Bytes]) (henv 0 (by omega))) _ pre hM (e - s) _ hcnt hcs (hn1 ▸ hh) (hn2 ▸ hh) (hn5 ▸ hf)

/-- `collectRange_summary` of an empty range: the empty `Vec`, without a buffer. -/
theorem collectRange_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : ForEach.Names) (nsR : RangeFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : RangeSizeHint.Names)
    (mf fl : List (Nat × Ty)) (sz fs fa tot : Nat) (rt : Ty) (rs ral : Nat)
    (hbC : Collect.Body prog nsC sz mf rs ral) (hpC : Collect.Ptrs fp nsC)
    (hbF : ForEach.Body prog nsF mf sz rangeF fl fs fa tot) (hpF : ForEach.Ptrs fp nsF)
    (hbR : RangeFoldUnit.Body prog nsR tot fl fs fa usizeV.ty rt rs ral rs) (hpR : RangeFoldUnit.Ptrs fp nsR)
    (hbH : MapSizeHint.Body prog nsH mf sz) (hpH : MapSizeHint.Ptrs fp nsH) (hbS : RangeSizeHint.Body prog nsS) (hpS : RangeSizeHint.Ptrs fp nsS)
    (hn1 : nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint) (hn2 : nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint)
    (hn3 : nsH.range_size_hint = nsS.range_size_hint) (hn4 : nsF.MapFoldUnit.Range_fold = nsR.Range_fold)
    (hn5 : nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each)
    (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (pre : List Allocation) (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616)
    (res env : Nat → Bytes) (henv : ∀ i, i ≤ e - s → (env i).length = fs)
    (hres : ∀ i, i < e - s → (res i).length = rs) (hresT : ∀ i, i < e - s → ∃ v, TypedAt pre rt v (res i))
    (hc : ∀ i, i < e - s → ClosureTo o prog gp fp vp nsR.MapFoldCallUnit.range_three__closure_0_ fs fa usizeV ⟨rt, rs, ral⟩ (env i) (u64Bytes (s + i : Nat)).toList
      pre (res i) (env (i + 1)) pre)
    (mb : Bytes) (hm : MapLayout rangeF fl fs fa mf sz ((u64Bytes s).toList ++ (u64Bytes e).toList) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0))
    (hse : e ≤ s) :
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
  have hcnt : e - s = 0 := by omega
  have hcs' : rs * (e - s) ≤ 9223372036854775807 := by rw [hcnt]; omega
  have hh := mapSizeHint o prog gp fp vp nsH mf sz hbH hpH rangeF fl fs fa hfs _ (env 0) mb hm (by simp [u64Bytes]) (henv 0 (by omega)) (e - s) (by omega) pre
    (hn3 ▸ rangeSizeHint o prog gp fp vp nsS hbS hpS s e hs he pre)
  have hI := TypedAt.range (pre := pre) hs he
  have hf := rangeMapFills o prog gp fp vp _ nsR mf fl sz fs fa tot rt rs ral hbF hpF
    hbR hpR hn4 hrt hrs hrs2 hral hrsa hfa hfs hfs2 pad htot htot8 htot2 pre s e hs he res env henv hres hresT hc mb hm vf hF hcs'
  have hM := hm.typed hfa.pos hfs (by simp [u64Bytes]) (henv 0 (by omega)) hI hF
  rw [hcnt] at hh hf
  exact collect_zero_summary o prog gp fp vp nsC sz mf rs ral hbC hpC hrs hrs2 hral hm.1 hm.2.1 hm.pos mb
    (hm.length (by simp [u64Bytes]) (henv 0 (by omega))) _ pre hM _ (hn1 ▸ hh) (hn2 ▸ hh) (hn5 ▸ hf)

end MiniRust.Library
