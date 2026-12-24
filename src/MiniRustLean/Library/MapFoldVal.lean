import MiniRustLean.Library.BundlesFold
import MiniRustLean.Library.MapAdaptor
import MiniRustLean.Library.MapForEach
import MiniRustLean.Proof.RefCallIn
/-!
# `Map::fold` with an accumulator of 8 bytes

`map_fold`'s closure calls the closure of the program and then the closure of the fold.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure of `map_fold`**, for an accumulator of type `i64` or `u64` and a fold closure without environment (`sum`, `max`, …): `f(x)` in the memory
`pre`, then the fold closure on the accumulator and `f`'s result. The environment is `f`'s. -/
theorem mapFoldCallVal (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldCall.Names) (og : Nat) (gl fl : List (Nat × Ty)) (fs fa : Nat) (xt : Ty) (sg : Signedness)
    (hb : MapFoldCall.Body prog ns [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa xt sg) (hp : MapFoldCall.Ptrs fp ns)
    (hxt : xt.layout T = .Sized 8 8) (hog : og ≤ fs) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (fE fE' a x res res' : Bytes) (vx va vr vr' : Val BasicMemory) (pre m post : List Allocation) (hfE : fE.length = fs)
    (hxl : x.length = 8) (hx : TypedAt pre xt vx x) (hal : a.length = 8) (ha : TypedAt pre (.Int ⟨sg, 8⟩) va a) (ha' : TypedAt m (.Int ⟨sg, 8⟩) va a)
    (hrl : res.length = 8) (hr : TypedAt m (.Int ⟨sg, 8⟩) vr res) (hrl' : res'.length = 8) (hr' : TypedAt post (.Int ⟨sg, 8⟩) vr' res')
    (hf : ClosureTo o prog gp fp vp ns.map_max__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ fE x pre res fE' m)
    (hg : FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ [] a res m res' [] post) :
    FoldClosureTo o prog gp fp vp ns._closure_0____closure_0_ fs fa ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨xt, 8, 8⟩ fE a x pre res' fE' post := by
  minirust_open hb hp
  have hf1 := hf.1
  have hf2 := hf.2.1
  have hg1 := hg.1
  refine ⟨by omega, hf2, ⟨_, by constructor <;> assumption⟩, MapFoldCall._closure_0____closure_0_ ns [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa xt sg,
    _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  have hrke : ke ≠ r := hrl0.2
  replace hrl0 := hrl0.1
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE.1).1
  rw [← List.set_append_left (t := L2) _ _ (by simp at hkel ⊢; omega)]
  rw [List.append_assoc pre L L2] at hk hslot ⊢
  rw [List.append_assoc post L L2]
  have hE1 : EnvIn (pre ++ (L ++ L2)) ke ae ab kd dl fE dr fa := by
    obtain ⟨h1, h2, h3⟩ := hE
    refine ⟨?_, h2, h3⟩
    rw [← List.append_assoc]
    exact getElem?_append_of_some (l₂ := L2) h1
  obtain ⟨-, -, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HF⟩ := hf
  have hF := HF (L ++ L2) ke ae ab kd dl dr hke hE1
  clear HF
  have hA1 : ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩).take m.length = m := by
    rw [List.set_append_right _ _ (by omega), List.take_left]
  have hkl : ke < (m ++ (L ++ L2)).length := by simp at hkel ⊢; omega
  have hcut : dl ++ fE'.take og ++ (([] : Bytes) ++ (fE'.drop og ++ dr)) = dl ++ (fE' ++ dr) := by
    rw [List.nil_append, List.append_assoc, ← List.append_assoc (fE'.take og), List.take_append_drop]
  have hol : (dl ++ fE'.take og).length = dl.length + og := by simp; omega
  have hE2 : EnvIn ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩) ke ae ab kd (dl ++ fE'.take og) []
      (fE'.drop og ++ dr) 1 := by
    obtain ⟨h1, h2, h3⟩ := hE
    refine ⟨?_, by omega, ?_⟩
    · rw [List.getElem?_set_self hkl, hcut]
    · unfold LocalAddr at h3 ⊢
      simp only [List.length_append, List.length_take, List.length_drop, List.length_nil] at h3 ⊢
      omega
  obtain ⟨⟨pg, hpg⟩, _, lsg, blg, stg, rfl, hng, hG⟩ := hg.at hA1 (ke := ke) (by omega) hE2
  rw [set_env_append (by omega) (by omega), hcut] at hG
  have hT := hx.append (L ++ L2)
  have hA := ha.append (L ++ L2)
  have hA' := ha'.of_take hA1
  have hR := hr.of_take hA1
  have hA2 : ((post ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩).take post.length = post := by
    rw [List.set_append_right _ _ (by omega), List.take_left]
  have hR' := hr'.of_take hA2
  have hslot1 : RetSlot ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩) r raddr 8 8 := by
    have := hslot.swap (P' := m) hf1 (by omega)
    unfold RetSlot at this ⊢
    rwa [List.getElem?_set_ne hrke]
  have hslot2 : RetSlot ((post ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩) r raddr 8 8 := by
    have := hslot.swap (P' := post) (by omega) (by omega)
    unfold RetSlot at this ⊢
    rwa [List.getElem?_set_ne hrke]
  have hE1' := hE1.1
  have hE2' : ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩)[ke]? = _ := List.getElem?_set_self hkl
  have hea : (ae + (dl.length : Int)) % fa = 0 := hE.2.1
  have heb := hE.2.2
  have hl1 : ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩).length = (pre ++ (L ++ L2)).length := by simp; omega
  have hl2 : ((post ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩).length =
      ((m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩).length := by simp; omega
  have hkA : ke < (pre ++ (L ++ L2)).length := by simp at hkel ⊢; omega
  have hptr : ae + ((dl ++ fE'.take og).length : Nat) = ae + dl.length + og := by rw [hol]; push_cast; omega
  rw [hptr] at hG
  rw [hfE] at heb
  clear hE hE1 hE2 hg hx ha ha' hr hr' hslot hkl hA1 hA2 hcut hol hptr
  generalize pre ++ (L ++ L2) = A0 at *
  generalize (m ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩ = A1 at *
  generalize (post ++ (L ++ L2)).set ke ⟨(dl ++ (fE' ++ dr)).toArray, ae, ab, kd, true, ()⟩ = A2 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrlt, hRR, hRR'⟩ := hslot2.elim8
  clear hslot2
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hxl
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := Bytes.eight hal
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := Bytes.eight hrl
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := Bytes.eight hrl'
  have ep := hfa.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  have hmkx := Ty.meta_kind_of_sized hxt
  simp only [T, x86_64] at hxt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  obtain ⟨hdecA', hencA', hchkA', habiA', hretA'⟩ := hA'
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hR
  obtain ⟨hdecR, hencR, hchkR, habiR, hretR⟩ := hR'
  dsimp only [Run2, Run3] at hF hG
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame3, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.fn2, MiniRust.fn3]
  minirust_call2 hF entering 3
  simp only [callFrame2, callFrame3, soloMachine, ptrBytes, ← hl1] at ⊢
  minirust_steps_to_top [MiniRust.fn2, MiniRust.fn3]
  minirust_call2 hG entering 4
  simp only [callFrame2, callFrame3, soloMachine, ptrBytes, ← hl2] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- **The calls of `map_fold`'s closure on the items `x lo`, …, `x (n - 1)`**, from those of the mapped closure (`res i`, the environment becomes `env (i + 1)`) and
of the fold closure (`acc i` is the accumulator before the item `i`). -/
theorem mapRowVal (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldCall.Names) (og : Nat) (gl fl : List (Nat × Ty)) (fs fa : Nat) (xt : Ty) (sg : Signedness)
    (hb : MapFoldCall.Body prog ns [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa xt sg) (hp : MapFoldCall.Ptrs fp ns)
    (hxt : xt.layout T = .Sized 8 8) (hog : og ≤ fs) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (I : List Allocation → Prop) (pre : List Allocation) (hI : I pre) (lo n : Nat) (x res env acc : Nat → Bytes)
    (henv : ∀ i, lo ≤ i → i ≤ n → (env i).length = fs) (hxl : ∀ i, lo ≤ i → i < n → (x i).length = 8) (hx : ∀ i, lo ≤ i → i < n → ∃ v, TypedAt pre xt v (x i))
    (hrl : ∀ i, lo ≤ i → i < n → (res i).length = 8) (hr : ∀ i, lo ≤ i → i < n → ∃ v, TypedAt pre (.Int ⟨sg, 8⟩) v (res i))
    (hal : ∀ i, lo ≤ i → i ≤ n → (acc i).length = 8) (ha : ∀ i, lo ≤ i → i ≤ n → ∃ v, TypedAt pre (.Int ⟨sg, 8⟩) v (acc i))
    (hf : ∀ i, lo ≤ i → i < n → ClosureTo o prog gp fp vp ns.map_max__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ (env i) (x i) pre (res i) (env (i + 1)) pre)
    (hg : ∀ i, lo ≤ i → i < n → FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ [] (acc i) (res i) pre (acc (i + 1)) [] pre) :
    ∀ (j i : Nat), lo ≤ i → i + j = n →
      FoldRow o prog gp fp vp I ns._closure_0____closure_0_ fs fa ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨xt, 8, 8⟩ x (acc n) (env n) pre j i (acc i) (env i) pre
  | 0, i, _, h => by
    obtain rfl : i = n := by omega
    exact ⟨rfl, rfl, rfl⟩
  | j + 1, i, hlo, h => by
    obtain ⟨vx, hvx⟩ := hx i (by omega) (by omega)
    obtain ⟨vr, hvr⟩ := hr i (by omega) (by omega)
    obtain ⟨va, hva⟩ := ha i (by omega) (by omega)
    obtain ⟨va', hva'⟩ := ha (i + 1) (by omega) (by omega)
    exact ⟨hI, ⟨vx, hvx⟩, acc (i + 1), env (i + 1), pre,
      mapFoldCallVal o prog gp fp vp ns og gl fl fs fa xt sg hb hp hxt hog hfa hfs hfs2 (env i) (env (i + 1)) (acc i) (x i) (res i) (acc (i + 1)) vx va vr va' pre pre pre
        (henv i (by omega) (by omega)) (hxl i (by omega) (by omega)) hvx (hal i (by omega) (by omega)) hva hva (hrl i (by omega) (by omega)) hvr (hal (i + 1) (by omega) (by omega)) hva' (hf i (by omega) (by omega)) (hg i (by omega) (by omega)),
      ⟨va', hva'⟩, hal (i + 1) (by omega) (by omega),
      mapRowVal o prog gp fp vp ns og gl fl fs fa xt sg hb hp hxt hog hfa hfs hfs2 I pre hI lo n x res env acc henv hxl hx hrl hr hal ha hf hg j (i + 1) (by omega) (by omega)⟩

/-- The environment of `map_fold`'s closure: `F`'s, with a fold closure without environment at the offset `og`. -/
theorem mapEnv_typed {fl gl : List (Nat × Ty)} {og fs fa : Nat} {fb : Bytes} {pre : List Allocation} {vg vf : Val BasicMemory}
    (hfa : 0 < fa) (hfs : fs % fa = 0) (hf : fb.length = fs) (hog : og ≤ fs)
    (hG : TypedAt pre (.Tuple gl ⟨0, 1, none⟩ none) vg []) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) :
    TypedAt pre (.Tuple [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] ⟨fs, fa, none⟩ none) (.Tuple [vg, vf]) fb := by
  have hn2 : (.Tuple fl ⟨fs, fa, none⟩ none : Ty).sizeN = fs := by simp [Ty.sizeN, Ty.tuple_size hfa hfs]
  have hs1 : ((.Tuple gl ⟨0, 1, none⟩ none : Ty).layout T).size? = some 0 := Ty.tuple_size (by omega) (by omega)
  refine TypedAt.tuple (hl := hf.trans (alignTo_self hfa hfs).symm) (hf := FieldsAt.cons hG hs1 (by omega) (by simp)
      (FieldsAt.cons hF (Ty.tuple_size hfa hfs) (by omega) ?_ trivial)) (hpad := ?_)
  · rw [List.drop_zero, ← hf, List.take_length]
  · intro i hi' hf'
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, hn2, Bool.or_eq_false_iff, inRange_false] at hf'
    omega

/-- **`<Map<I, F> as Iterator>::fold`** with an accumulator of type `i64` or `u64` and a fold closure without environment (`sum`, `max`, …): the inner
iterator's `fold` with `map_fold`'s closure, whose environment is `F`'s. -/
theorem mapFoldVal (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFold.Names) (sg : Signedness) (mf : List (Nat × Ty)) (sz og : Nat) (itf gl fl : List (Nat × Ty)) (fs fa : Nat)
    (hb : MapFold.Body prog ns sg mf sz gl itf [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa fl) (hp : MapFold.Ptrs fp ns) (hog : og ≤ fs)
    (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (ib fb mb a res : Bytes) (hm : MapLayout itf fl fs fa mf sz ib fb mb) (hi : ib.length = 16) (hf : fb.length = fs) (hal : a.length = 8) (hrl : res.length = 8)
    (pre post : List Allocation) (vi vf vg va vr : Val BasicMemory) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb)
    (hG : TypedAt pre (.Tuple gl ⟨0, 1, none⟩ none) vg []) (hA : TypedAt pre (.Int ⟨sg, 8⟩) va a) (hr : TypedAt post (.Int ⟨sg, 8⟩) vr res)
    (h : Fn3To o prog gp fp vp ns.Iter_fold (iterV itf) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Tuple [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] ⟨fs, fa, none⟩ none, fs, fa⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ib a fb pre res post) :
    Fn3To o prog gp fp vp ns.Map_fold (mapV mf sz) ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Tuple gl ⟨0, 1, none⟩ none, 0, 1⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ mb a [] pre res post := by
  have hl := h.1
  minirust_open hb hp
  refine ⟨hl, ⟨_, by constructor <;> assumption⟩, MapFold.Map_fold ns sg mf sz gl itf [(og, .Tuple gl ⟨0, 1, none⟩ none), (0, .Tuple fl ⟨fs, fa, none⟩ none)] fs fa fl, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) hl hrl0
  have hE := mapEnv_typed hfa.pos hfs hf hog hG hF
  replace hI := hI.append L
  replace hF := hF.append L
  replace hG := hG.append L
  replace hA := hA.append L
  replace hE := hE.append L
  replace hr := hr.append L
  replace h := h.append L
  replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
  clear hrl0
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  have hM := hm.typed hfa.pos hfs hi hf hI hF
  generalize Value.Tuple [vi, vf] = vM at hM
  have hml := hm.length hi hf
  obtain ⟨oi, oc, hmf0, hmf1, ho1, ho2, ho3, ho4, hfi, hfc⟩ := hm.fields hfs hi hf
  have hsz8 := hm.1
  have hsz := hm.2.1
  clear hm
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := Bytes.eight hal
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := Bytes.eight hrl
  have ep := hfa.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  have e0' : 0 < fa := hfa.pos
  subst hf
  obtain ⟨hdecI, hencI, hchkI, habiI, hretI⟩ := hI
  obtain ⟨hdecF, hencF, hchkF, habiF, hretF⟩ := hF
  obtain ⟨hdecG, hencG, hchkG, habiG, hretG⟩ := hG
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
  obtain ⟨hdecR, hencR, hchkR, habiR, hretR⟩ := hr
  dsimp only [Run3, iterV, mapV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases (show fb = [] ∨ fb ≠ [] by exact Classical.em _) with rfl | hfne
  all_goals
    (try simp only [List.length_nil] at *)
    minirust_facts
    simp only [callFrame3, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 H entering 4
    simp only [callFrame3, soloMachine, ← hl] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

end MiniRust.Library
