import MiniRustLean.Library.MapFoldVal
import MiniRustLean.Library.SumCall
import MiniRustLean.Library.RangeFoldVal
import MiniRustLean.Library.SliceFoldVal
import MiniRustLean.Library.CollectRange
import MiniRustLean.Library.CollectSlice
import MiniRustLean.Proof.SliceRef
/-!
# `(s..e).map(f).sum()` and `s.iter().map(f).sum()`

For any closure given by one `ClosureTo` per element.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The runs of `mapSum`: the return place is behind `pre`, or anywhere if the memory does not change. -/
theorem mapSum_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapSum.Names) (sg : Signedness) (mf : List (Nat × Ty)) (sz : Nat) (hb : MapSum.Body prog ns sg mf sz) (hp : MapSum.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hsz8 : sz % 8 = 0)
    (ib res : Bytes) (hi : ib.length = sz) (pre post : List Allocation) (vi : Val BasicMemory) (hI : TypedAt pre (mapV mf sz).ty vi ib)
    (h : Fn3To o prog gp fp vp ns.Map_fold (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Tuple [] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib zero8 [] pre res post) (hrl : res.length = 8) (vr : Val BasicMemory)
    (hr : TypedAt post (.Int ⟨sg, 8⟩) vr res)
    (S : Nat → Prop) (hS : ∀ r, S r → Behind pre r ∨ pre = post) :
    Run1 o prog gp fp vp S (MapSum.Map_sum ns sg mf sz) 3 (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib pre res post := by
  have hl := h.1
  minirust_open hb hp
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1
  replace hslot : RetSlot (post ++ L) r raddr 8 8 := by
    rcases hS r hrl0 with h | rfl
    · exact hslot.swap (P' := post) hl h
    · exact hslot
  replace hI := hI.append L
  replace hr := hr.append L
  replace h := h.append L
  replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
  clear hrl0
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := Bytes.eight hrl
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst hi
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hr
  cases sg
  all_goals
    dsimp only [Run3, rangeV, mapV, zero8] at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [callFrame1, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 H entering 4
    simp only [callFrame3, soloMachine, ← hl] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<Map<I, F> as Iterator>::sum`**, of `i64`, `u64` or `usize`: what `fold` returns from `0`. -/
theorem mapSum (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapSum.Names) (sg : Signedness) (mf : List (Nat × Ty)) (sz : Nat) (hb : MapSum.Body prog ns sg mf sz) (hp : MapSum.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hsz8 : sz % 8 = 0)
    (ib res : Bytes) (hi : ib.length = sz) (pre post : List Allocation) (vi : Val BasicMemory) (hI : TypedAt pre (mapV mf sz).ty vi ib)
    (h : Fn3To o prog gp fp vp ns.Map_fold (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Tuple [] ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib zero8 [] pre res post) (hrl : res.length = 8) (vr : Val BasicMemory)
    (hr : TypedAt post (.Int ⟨sg, 8⟩) vr res) :
    Fn1To o prog gp fp vp ns.Map_sum (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib pre res post := by
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  exact ⟨h.1, ⟨_, by constructor <;> assumption⟩, MapSum.Map_sum ns sg mf sz, _, _, _, rfl, by assumption,
    mapSum_run o prog gp fp vp ns sg mf sz hb0 hp0 hsz hsz2 hsz8 ib res hi pre post vi hI h hrl vr hr (Behind pre) (fun _ h => .inl h)⟩

/-- The calls that `map(f).sum()` makes, for any items `x i`: `f` returns `g i`, the accumulator is the sum so far. -/
theorem mapSumRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : MapFoldCall.Names) (nsA : SumCall.Names) (og : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt : Ty) (sg : Signedness)
    (hbC : MapFoldCall.Body prog nsC [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa xt sg) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA sg) (hpA : SumCall.Ptrs fp nsA) (hn : nsC.cmp___closure_0_ = nsA.sum__closure_0_)
    (hxt : xt.layout T = .Sized 8 8) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807) (hog : og ≤ fs)
    (pre : List Allocation) (lo n : Nat) (x env : Nat → Bytes) (g : Nat → Int) (henv : ∀ i, lo ≤ i → i ≤ n → (env i).length = fs)
    (hf : ∀ i, lo ≤ i → i < n → ClosureTo o prog gp fp vp nsC.map_max__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ (env i) (x i) pre (intBytes sg (g i)) (env (i + 1)) pre)
    (hg : ∀ i, lo ≤ i → i < n → IntIn sg (g i)) (hsum : ∀ j, lo + j ≤ n → IntIn sg (sumFrom g lo j))
    (hxl : ∀ i, lo ≤ i → i < n → (x i).length = 8) (hx : ∀ i, lo ≤ i → i < n → ∃ v, TypedAt pre xt v (x i)) (I : List Allocation → Prop) (hI : I pre) (hlo : lo ≤ n) :
    FoldRow o prog gp fp vp I nsC._closure_0____closure_0_ fs fa ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨xt, 8, 8⟩ x (intBytes sg (sumFrom g lo (n - lo))) (env n) pre (n - lo) lo zero8 (env lo) pre := by
  have h := mapRowVal o prog gp fp vp nsC og [] fl fs fa xt sg hbC hpC hxt hog hfa hfs hfs2 I pre hI lo n x (fun i => intBytes sg (g i)) env
    (fun i => intBytes sg (sumFrom g lo (i - lo))) henv hxl hx (fun i _ _ => intBytes_length sg _) (fun i h1 h2 => ⟨_, (hg i h1 h2).typed pre⟩)
    (fun i _ _ => intBytes_length sg _) (fun i h1 h2 => ⟨_, (hsum (i - lo) (by omega)).typed pre⟩) hf
    (fun i h1 h2 => by
      have e : i + 1 - lo = (i - lo) + 1 := by omega
      have e2 : lo + (i - lo) = i := by omega
      have hs := hsum (i - lo + 1) (by omega)
      simp only [e]
      rw [sumFrom_succ, e2] at hs ⊢
      rw [hn]
      exact sumCall o prog gp fp vp nsA sg hbA hpA _ _ (hsum (i - lo) (by omega)) (hg i h1 h2) hs pre)
    (n - lo) lo (Nat.le_refl lo) (by omega)
  simpa only [Nat.sub_self, show sumFrom g lo 0 = 0 from rfl, intBytes_zero] using h

/-- `Map::sum` from the inner iterator's `fold` with `map_fold`'s closure over `sum`'s, which gives `total` from 0. -/
theorem mapSumOf (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsS : MapSum.Names) (nsM : MapFold.Names) (sg : Signedness) (mf itf fl : List (Nat × Ty)) (sz og fs fa : Nat)
    (hbS : MapSum.Body prog nsS sg mf sz) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM sg mf sz [] itf [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa fl) (hpM : MapFold.Ptrs fp nsM) (hn : nsS.Map_fold = nsM.Map_fold)
    (hog : og ≤ fs) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (ib fb mb : Bytes) (hm : MapLayout itf fl fs fa mf sz ib fb mb) (hi : ib.length = 16) (hfl : fb.length = fs) (pre : List Allocation)
    (vi vf : Val BasicMemory) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) (total : Int) (ht : IntIn sg total)
    (h : Fn3To o prog gp fp vp nsM.Iter_fold (iterV itf) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Tuple [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] ⟨fs, fa, none⟩ none, fs, fa⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib zero8 fb pre (intBytes sg total) pre) :
    Run1 o prog gp fp vp (fun _ => True) (MapSum.Map_sum nsS sg mf sz) 3 (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ mb pre (intBytes sg total) pre ∧
      Fn1To o prog gp fp vp nsS.Map_sum (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ mb pre (intBytes sg total) pre := by
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have h0 : IntIn sg 0 := by cases sg <;> simp [IntIn, I64]
  have hz8 : TypedAt pre (.Int ⟨sg, 8⟩) (.Int 0) zero8 := intBytes_zero sg ▸ h0.typed pre
  have hf := mapFoldVal o prog gp fp vp nsM sg mf sz og itf [] fl fs fa hbM hpM hog hfa hfs hfs2 ib fb mb zero8 (intBytes sg total) hm hi hfl rfl (intBytes_length sg _)
    pre pre vi vf (.Tuple []) (.Int 0) (.Int total) hI hF hz hz8 (ht.typed pre) h
  have hM := hm.typed hfa.pos hfs hi hfl hI hF
  have hl := hm.length hi hfl
  exact ⟨mapSum_run o prog gp fp vp nsS sg mf sz hbS hpS hm.pos hm.2.1 hm.1 mb _ hl pre pre _ hM (hn ▸ hf) (intBytes_length sg _) _ (ht.typed pre) (fun _ => True) (fun _ _ => .inr rfl),
    mapSum o prog gp fp vp nsS sg mf sz hbS hpS hm.pos hm.2.1 hm.1 mb _ hl pre pre _ hM (hn ▸ hf) (intBytes_length sg _) _ (ht.typed pre)⟩

/-- **`(s..e).map(f).sum()`** for a range of `u64` or `usize`: `f` returns `g i` on `i`, and every partial sum is in range. -/
theorem rangeMapSum (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsS : MapSum.Names) (nsM : MapFold.Names) (nsF : RangeFold.Names) (nsC : MapFoldCall.Names) (nsA : SumCall.Names)
    (mf fl : List (Nat × Ty)) (sz og fs fa : Nat)
    (hbS : MapSum.Body prog nsS .Unsigned mf sz) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM .Unsigned mf sz [] [(0, .Int ⟨.Unsigned, 8⟩), (8, .Int ⟨.Unsigned, 8⟩)] [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa fl) (hpM : MapFold.Ptrs fp nsM)
    (hbF : RangeFold.Body prog nsF fs fa [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)]) (hpF : RangeFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa (.Int ⟨.Unsigned, 8⟩) .Unsigned) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA .Unsigned) (hpA : SumCall.Ptrs fp nsA)
    (hn1 : nsS.Map_fold = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Range_fold) (hn3 : nsF.sum__closure_0_ = nsC._closure_0____closure_0_)
    (hn4 : nsC.cmp___closure_0_ = nsA.sum__closure_0_) (hnx : RangeNextIs o prog gp fp vp nsF.range_next)
    (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807) (hog : og ≤ fs) (pre : List Allocation)
    (s e : Nat) (hse : s ≤ e) (he : e < 18446744073709551616) (env : Nat → Bytes) (g : Nat → Int) (henv : ∀ i, s ≤ i → i ≤ e → (env i).length = fs)
    (hf : ∀ i, s ≤ i → i < e → ClosureTo o prog gp fp vp nsC.map_max__closure_0_ fs fa usizeV ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (env i) (u64Bytes i).toList pre (intBytes .Unsigned (g i)) (env (i + 1)) pre)
    (hg : ∀ i, s ≤ i → i < e → IntIn .Unsigned (g i)) (hsum : ∀ j, s + j ≤ e → IntIn .Unsigned (sumFrom g s j))
    (mb : Bytes) (hm : MapLayout [(0, .Int ⟨.Unsigned, 8⟩), (8, .Int ⟨.Unsigned, 8⟩)] fl fs fa mf sz ((u64Bytes s).toList ++ (u64Bytes e).toList) (env s) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env s)) :
    Run1 o prog gp fp vp (fun _ => True) (MapSum.Map_sum nsS .Unsigned mf sz) 3 (mapV mf sz) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ mb pre (intBytes .Unsigned (sumFrom g s (e - s))) pre ∧
      Fn1To o prog gp fp vp nsS.Map_sum (mapV mf sz) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ mb pre (intBytes .Unsigned (sumFrom g s (e - s))) pre := by
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hrow := mapSumRow o prog gp fp vp nsC nsA og fl fs fa (.Int ⟨.Unsigned, 8⟩) .Unsigned hbC hpC hbA hpA hn4 rfl hfa hfs hfs2 hog pre s e (fun i => (u64Bytes i).toList) env g henv hf hg hsum
    (fun _ _ _ => rfl) (fun i _ h => ⟨_, TypedAt.int pre (Entry.encodeInt_u64 (Int.natCast_nonneg i) (by omega)) (by decide)⟩) (fun _ => True) trivial hse
  have h0 := henv s (Nat.le_refl s) hse
  have hfold := rangeFoldVal o prog gp fp vp nsF fs fa _ hbF hpF hfa hfs hfs2 hnx s e (by omega) he zero8 (env s) _ (env e) pre pre rfl h0 (.Int 0) _
    (TypedAt.int pre (x := 0) (Entry.encodeInt_u64 (by omega) (by omega)) (by decide)) (mapEnv_typed hfa.pos hfs h0 hog hz hF) (hn3 ▸ hrow)
  exact mapSumOf o prog gp fp vp nsS nsM .Unsigned mf _ fl sz og fs fa hbS hpS hbM hpM hn1 hog hfa hfs hfs2 _ _ mb hm rfl h0 pre _ vf (TypedAt.range (by omega) he) hF _
    (hsum (e - s) (by omega)) (hn2 ▸ hfold)

/-- **`s.iter().map(f).sum()`** for a slice of `n` elements: `f` returns `g i` on the pointer to the element `i`, and every partial sum is in range. -/
theorem sliceMapSum (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsS : MapSum.Names) (nsM : MapFold.Names) (nsF : SliceFold.Names) (nsC : MapFoldCall.Names) (nsA : SumCall.Names)
    (sg : Signedness) (mf fl : List (Nat × Ty)) (sz og fs fa : Nat) (pt : Ty) (es ea : Nat)
    (hbS : MapSum.Body prog nsS sg mf sz) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM sg mf sz [] sliceIterF [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa fl) (hpM : MapFold.Ptrs fp nsM)
    (hbF : SliceFold.Body prog nsF fs fa pt es ea (.Int ⟨sg, 8⟩) [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] es) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(og, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa (sharedRefTy es ea) sg) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA sg) (hpA : SumCall.Ptrs fp nsA)
    (hn1 : nsS.Map_fold = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Iter_fold) (hn3 : nsF.fold_none__closure_0_ = nsC._closure_0____closure_0_)
    (hn4 : nsC.cmp___closure_0_ = nsA.sum__closure_0_)
    (hpt : pt.layout T = .Sized es ea) (hes : 0 < es) (hes2 : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hea : ElemAlign ea)
    (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807) (hog : og ≤ fs) (pre : List Allocation)
    (n : Nat) (q : Option (Nat × Int)) (hq : SliceRef es ea pre n q) (env : Nat → Bytes) (g : Nat → Int) (henv : ∀ i, i ≤ n → (env i).length = fs)
    (hf : ∀ i, i < n → ClosureTo o prog gp fp vp nsC.map_max__closure_0_ fs fa ⟨sharedRefTy es ea, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ (env i) (vecPtrAt ea q (es * (i : Nat))) pre (intBytes sg (g i)) (env (i + 1)) pre)
    (hg : ∀ i, i < n → IntIn sg (g i)) (hsum : ∀ j, j ≤ n → IntIn sg (sumFrom g 0 j))
    (mb : Bytes) (hm : MapLayout sliceIterF fl fs fa mf sz (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))) (env 0) mb)
    (vf : Val BasicMemory) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf (env 0)) :
    Run1 o prog gp fp vp (fun _ => True) (MapSum.Map_sum nsS sg mf sz) 3 (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ mb pre (intBytes sg (sumFrom g 0 n)) pre ∧
      Fn1To o prog gp fp vp nsS.Map_sum (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ mb pre (intBytes sg (sumFrom g 0 n)) pre := by
  have hz : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have h0 := henv 0 (Nat.zero_le n)
  have hIz : IntIn sg 0 := hsum 0 (Nat.zero_le n)
  have hz8 : TypedAt pre (.Int ⟨sg, 8⟩) (.Int 0) zero8 := intBytes_zero sg ▸ hIz.typed pre
  have hE := mapEnv_typed hfa.pos hfs h0 hog hz hF
  obtain ⟨vi, hI⟩ := hq.iter hea
  have hil : (vecPtr ea q ++ vecPtrAt ea q (es * (n : Nat))).length = 16 := by rw [List.length_append, vecPtr_length, vecPtrAt_length]
  refine mapSumOf o prog gp fp vp nsS nsM sg mf _ fl sz og fs fa hbS hpS hbM hpM hn1 hog hfa hfs hfs2 _ _ mb hm hil h0 pre vi vf hI hF _ (hsum n (Nat.le_refl n)) ?_
  rw [hn2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq0 : vecPtrAt ea q (es * (0 : Nat)) = vecPtr ea q := by
      rcases q with _ | ⟨k, a⟩ <;> simp [vecPtrAt, vecPtr]
    rw [hq0, show intBytes sg (sumFrom g 0 0) = zero8 from intBytes_zero sg]
    obtain ⟨a1, a2⟩ := hq.addr hea
    exact sliceFoldVal_nil o prog gp fp vp nsF fs fa pt es ea _ _ hbF hpF hpt hes hesa hea rfl hfa hfs hfs2 q ⟨a1, by simpa using a2⟩ zero8 (env 0) pre rfl h0 _ _ hz8 hE
  · obtain ⟨ks, a, rfl⟩ : ∃ ks a, q = some (ks, a) := by
      rcases q with _ | ⟨ks, a⟩
      · exact absurd (show n = 0 from hq) (by omega)
      · exact ⟨ks, a, rfl⟩
    have hrow := mapSumRow o prog gp fp vp nsC nsA og fl fs fa (sharedRefTy es ea) sg hbC hpC hbA hpA hn4 rfl hfa hfs hfs2 hog pre 0 n (fun i => ptrBytes ks (a + es * (i : Nat))) env g
      (fun i _ h => henv i h) (fun i _ h => hf i h) (fun i _ h => hg i h) (fun j h => hsum j (by omega)) (fun _ _ _ => rfl) (fun i _ h => hq.item hes hesa h)
      (fun A => SliceRef es ea A n (some (ks, a))) hq (Nat.zero_le n)
    exact sliceFoldVal_cons o prog gp fp vp nsF fs fa pt es ea _ _ hbF hpF hpt hes hesa hea rfl hfa hfs hfs2 n hn ks a zero8 (env 0) _ (env n) pre pre rfl h0 _ _ hz8 hE (hn3 ▸ hrow)

end MiniRust.Library
