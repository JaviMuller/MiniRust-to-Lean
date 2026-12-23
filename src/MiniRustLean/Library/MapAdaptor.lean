import MiniRustLean.Library.BundlesIter
import MiniRustLean.Proof.RefCallIn
import MiniRustLean.Library.ScalarFns

/-!
# `Iterator::map` and the functions of `Map<I, F>`

`Map` holds the iterator and the closure, in the order of their alignments (`MapLayout`). Its `fold`, `for_each` and `size_hint` call the iterator's, which is
an argument (`Fn3To`, `RefCallIn`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `(usize, Option<usize>)`. -/
abbrev hintV : VTy := ⟨.Tuple [(0, .Int ⟨.Unsigned, 8⟩), (8, optIntTy .Unsigned)] ⟨24, 8, none⟩ none, 24, 8⟩

/-- `(n, Some(n))`. -/
def hintBytes (n : Nat) : Bytes := (u64Bytes n).toList ++ ((u64Bytes 1).toList ++ (u64Bytes n).toList)

/-- How `Map<I, F>` holds the iterator `ib` (16 bytes) and the closure `fb` (`fs` bytes aligned to `fa`): the closure first if it is
aligned to 8, else the iterator first, with padding behind the closure. `mf` are the fields of the struct, `mb` its bytes. -/
def MapLayout (itf fl : List (Nat × Ty)) (fs fa : Nat) (mf : List (Nat × Ty)) (sz : Nat) (ib fb mb : Bytes) : Prop :=
  sz % 8 = 0 ∧ sz ≤ 9223372036854775807 ∧
  ((sz = fs + 16 ∧ fa = 8 ∧ mf = [(fs, (iterV itf).ty), (0, .Tuple fl ⟨fs, fa, none⟩ none)] ∧ mb = fb ++ ib) ∨
   ∃ p, sz = 16 + fs + p ∧ mf = [(0, (iterV itf).ty), (16, .Tuple fl ⟨fs, fa, none⟩ none)] ∧
     mb = ib ++ (fb ++ List.replicate p .Uninit))

theorem Ty.tuple_size {fl : List (Nat × Ty)} {fs fa : Nat} (hfa : 0 < fa) (hfs : fs % fa = 0) :
    ((Ty.Tuple fl ⟨fs, fa, none⟩ none).layout T).size? = some fs := by
  show some ((Size.alignTo fs fa)) = some fs
  rw [alignTo_self hfa hfs]

theorem MapLayout.length {itf fl mf : List (Nat × Ty)} {fs fa sz : Nat} {ib fb mb : Bytes}
    (h : MapLayout itf fl fs fa mf sz ib fb mb) (hi : ib.length = 16) (hf : fb.length = fs) : mb.length = sz := by
  obtain ⟨-, -, ⟨rfl, -, -, rfl⟩ | ⟨p, rfl, -, rfl⟩⟩ := h <;> simp <;> omega

theorem MapLayout.pos {itf fl mf : List (Nat × Ty)} {fs fa sz : Nat} {ib fb mb : Bytes}
    (h : MapLayout itf fl fs fa mf sz ib fb mb) : 0 < sz := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨p, rfl, -⟩⟩ := h <;> omega

/-- The value of `Map<I, F>`. -/
theorem MapLayout.typed {itf fl mf : List (Nat × Ty)} {fs fa sz : Nat} {ib fb mb : Bytes} {pre : List Allocation}
    {vi vf : Val BasicMemory} (h : MapLayout itf fl fs fa mf sz ib fb mb) (hfa : 0 < fa) (hfs : fs % fa = 0) (hi : ib.length = 16)
    (hf : fb.length = fs) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) :
    TypedAt pre (mapV mf sz).ty (.Tuple [vi, vf]) mb := by
  have hl := h.length hi hf
  have hn1 : (iterV itf).ty.sizeN = 16 := by simp [Ty.sizeN, Ty.tuple_size]
  have hn2 : (Ty.Tuple fl ⟨fs, fa, none⟩ none).sizeN = fs := by simp [Ty.sizeN, Ty.tuple_size hfa hfs]
  have hs1 : ((iterV itf).ty.layout T).size? = some 16 := Ty.tuple_size (by omega) (by omega)
  obtain ⟨h8, -, ⟨rfl, -, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩⟩ := h
  · refine TypedAt.tuple (hl := ?_) (hf := FieldsAt.cons hI hs1 (by simp; omega) ?_
      (FieldsAt.cons hF (Ty.tuple_size hfa hfs) (by simp; omega) ?_ trivial)) (hpad := ?_)
    · rw [hl]; exact (alignTo_self (by omega) h8).symm
    · rw [← hf, List.drop_left, List.take_of_length_le (by omega)]
    · rw [List.drop_zero, ← hf, List.take_left]
    · intro i hi' hf'
      simp only [inField, List.any_cons, List.any_nil, Bool.or_false, hn1, hn2, Bool.or_eq_false_iff, inRange_false] at hf'
      omega
  · refine TypedAt.tuple (hl := ?_) (hf := FieldsAt.cons hI hs1 (by simp; omega) ?_
      (FieldsAt.cons hF (Ty.tuple_size hfa hfs) (by simp; omega) ?_ trivial)) (hpad := ?_)
    · rw [hl]; exact (alignTo_self (by omega) h8).symm
    · rw [List.drop_zero, ← hi, List.take_left]
    · rw [← hi, List.drop_left, ← hf, List.take_left]
    · intro i hi' hf'
      simp only [inField, List.any_cons, List.any_nil, Bool.or_false, hn1, hn2, Bool.or_eq_false_iff, inRange_false] at hf'
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos]
      simp at hi'; omega

/-- The environment of `map_fold`'s closure: that of `for_each`'s closure, that of the mapped closure, padding. -/
theorem mapFold_typed {fl : List (Nat × Ty)} {fs fa tot pad : Nat} {wb fb : Bytes} {pre : List Allocation}
    {vw vf : Val BasicMemory} (hfa : 0 < fa) (hfs : fs % fa = 0) (hw : wb.length = 24) (hf : fb.length = fs) (htot : 24 + fs + pad = tot)
    (h8 : tot % 8 = 0) (hW : TypedAt pre forEachV.ty vw wb) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) :
    TypedAt pre (mapFoldV tot fl fs fa).ty (.Tuple [vw, vf]) (wb ++ (fb ++ List.replicate pad .Uninit)) := by
  have hn1 : forEachV.ty.sizeN = 24 := by simp [Ty.sizeN, Ty.tuple_size]
  have hn2 : (Ty.Tuple fl ⟨fs, fa, none⟩ none).sizeN = fs := by simp [Ty.sizeN, Ty.tuple_size hfa hfs]
  have hs1 : (forEachV.ty.layout T).size? = some 24 := Ty.tuple_size (by omega) (by omega)
  refine TypedAt.tuple (hl := ?_) (hf := FieldsAt.cons hW hs1 (by simp; omega) ?_
      (FieldsAt.cons hF (Ty.tuple_size hfa hfs) (by simp; omega) ?_ trivial)) (hpad := ?_)
  · have e : (wb ++ (fb ++ List.replicate pad (AbstractByte.Uninit (Provenance := BasicProvenance)))).length = tot := by simp; omega
    exact e.trans (alignTo_self (by omega) h8).symm
  · rw [List.drop_zero, ← hw, List.take_left]
  · rw [← hw, List.drop_left, ← hf, List.take_left]
  · intro i hi' hf'
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, hn1, hn2, Bool.or_eq_false_iff, inRange_false] at hf'
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos]
    simp at hi'; omega

/-- Where the two fields lie. -/
theorem MapLayout.fields {itf fl mf : List (Nat × Ty)} {fs fa sz : Nat} {ib fb mb : Bytes}
    (h : MapLayout itf fl fs fa mf sz ib fb mb) (hfs : fs % fa = 0) (hi : ib.length = 16) (hf : fb.length = fs) :
    ∃ oi oc : Nat, mf[0]? = some (oi, (iterV itf).ty) ∧ mf[1]? = some (oc, .Tuple fl ⟨fs, fa, none⟩ none) ∧ oi % 8 = 0 ∧ oc % 8 = 0 ∧
      oi + 16 ≤ sz ∧ oc + fs ≤ sz ∧ (mb.drop oi).take 16 = ib ∧ (mb.drop oc).take fs = fb := by
  obtain ⟨-, -, ⟨rfl, rfl, rfl, rfl⟩ | ⟨p, rfl, rfl, rfl⟩⟩ := h
  · refine ⟨fs, 0, rfl, rfl, hfs, rfl, by omega, by omega, ?_, ?_⟩
    · rw [← hf, List.drop_left, List.take_of_length_le (by omega)]
    · rw [List.drop_zero, ← hf, List.take_left]
  · refine ⟨0, 16, rfl, rfl, rfl, rfl, by omega, by omega, ?_, ?_⟩
    · rw [List.drop_zero, ← hi, List.take_left]
    · rw [← hi, List.drop_left, ← hf, List.take_left]

theorem Bytes.sixteen {l : Bytes} (h : l.length = 16) :
    ∃ a b c d e f g i a' b' c' d' e' f' g' i', l = [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i'] := by
  match l, h with
  | [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i'], _ => exact ⟨a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', rfl⟩

theorem Bytes.twentyfour {l : Bytes} (h : l.length = 24) :
    ∃ a b c d e f g i a' b' c' d' e' f' g' i' a1 b1 c1 d1 e1 f1 g1 i1,
      l = [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1] := by
  match l, h with
  | [a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1], _ =>
    exact ⟨a, b, c, d, e, f, g, i, a', b', c', d', e', f', g', i', a1, b1, c1, d1, e1, f1, g1, i1, rfl⟩

/-- **`Iterator::map(self, f)`**: the pair of the iterator and the closure. -/
theorem iterMap (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterMap.Names) (mf : List (Nat × Ty)) (sz : Nat) (itf fl : List (Nat × Ty)) (fs fa : Nat)
    (hb : IterMap.Body prog ns mf sz itf fl fs fa) (hp : IterMap.Ptrs fp ns) (hfa : ElemAlign fa) (hfs : fs % fa = 0)
    (ib fb mb : Bytes) (hm : MapLayout itf fl fs fa mf sz ib fb mb) (hi : ib.length = 16) (hf : fb.length = fs) (pre : List Allocation)
    (vi vf : Val BasicMemory) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) :
    Fn2To o prog gp fp vp ns.Range_map (iterV itf) ⟨.Tuple fl ⟨fs, fa, none⟩ none, fs, fa⟩ (mapV mf sz) ib fb pre mb pre := by
  minirust_open hb hp
  refine ⟨rfl, ⟨_, by constructor <;> assumption⟩, IterMap.Range_map ns mf sz itf fl fs fa, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  replace hI := hI.append L
  replace hF := hF.append L
  clear hrl
  generalize pre ++ L = pre at *
  subst hk
  have hM := hm.typed hfa.pos hfs hi hf hI hF
  have hml := hm.length hi hf
  have hsz8 := hm.1
  have hsz := hm.2.1
  have h16 : 16 + fs ≤ sz := by
    obtain ⟨-, -, ⟨h, -⟩ | ⟨p, h, -⟩⟩ := hm <;> omega
  have hmf : mf = [(fs, (iterV itf).ty), (0, .Tuple fl ⟨fs, fa, none⟩ none)] ∨ mf = [(0, (iterV itf).ty), (16, .Tuple fl ⟨fs, fa, none⟩ none)] := by
    obtain ⟨-, -, ⟨-, -, h, -⟩ | ⟨p, -, h, -⟩⟩ := hm
    · exact .inl h
    · exact .inr h
  clear hm
  obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  have ep := hfa.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  subst hf
  obtain ⟨hdecI, hencI, hchkI, habiI, hretI⟩ := hI
  obtain ⟨hdecF, hencF, hchkF, habiF, hretF⟩ := hF
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  dsimp only [unitV, iterV, mapV] at *
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases hmf with rfl | rfl <;> rcases (show fb = [] ∨ fb ≠ [] by exact Classical.em _) with rfl | hfne
  ·
    simp only [List.length_nil] at *
    minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit
  ·
    minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit
  ·
    simp only [List.length_nil] at *
    minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit
  ·
    minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit

/-- **`<Map<I, F> as Iterator>::fold`** with the accumulator `()`: the iterator's `fold` with `map_fold`'s closure. -/
theorem mapFoldUnit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldUnit.Names) (mf : List (Nat × Ty)) (sz : Nat) (itf fl : List (Nat × Ty)) (fs fa tot : Nat)
    (hb : MapFoldUnit.Body prog ns mf sz itf fl fs fa tot) (hp : MapFoldUnit.Ptrs fp ns) (hfa : ElemAlign fa) (hfs : fs % fa = 0)
    (ib fb wb mb : Bytes) (hm : MapLayout itf fl fs fa mf sz ib fb mb) (hi : ib.length = 16) (hf : fb.length = fs) (hw : wb.length = 24)
    (pad : Nat) (htot : 24 + fs + pad = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807) (pre post : List Allocation)
    (vi vf vw : Val BasicMemory) (hI : TypedAt pre (iterV itf).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb)
    (hW : TypedAt pre forEachV.ty vw wb)
    (h : Fn3To o prog gp fp vp ns.Range_fold (iterV itf) unitV (mapFoldV tot fl fs fa) unitV ib []
      (wb ++ (fb ++ List.replicate pad .Uninit)) pre [] post) :
    Fn3To o prog gp fp vp ns.Map_fold (mapV mf sz) unitV forEachV unitV mb [] wb pre [] post := by
  have hl := h.1
  minirust_open hb hp
  refine ⟨hl, ⟨_, by constructor <;> assumption⟩, MapFoldUnit.Map_fold ns mf sz itf fl fs fa tot, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) hl hrl
  replace hI := hI.append L
  replace hF := hF.append L
  replace hW := hW.append L
  replace h := h.append L
  replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
  clear hrl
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
  have hE := mapFold_typed hfa.pos hfs hw hf htot htot8 hW hF
  have hel : (wb ++ (fb ++ List.replicate pad (AbstractByte.Uninit (Provenance := BasicProvenance)))).length = tot := by simp; omega
  generalize wb ++ (fb ++ List.replicate pad AbstractByte.Uninit) = eb at hE hel h
  have hene : eb ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ :=
    Bytes.twentyfour hw
  have ep := hfa.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  have e0' : 0 < fa := hfa.pos
  subst hf
  obtain ⟨hdecI, hencI, hchkI, habiI, hretI⟩ := hI
  obtain ⟨hdecF, hencF, hchkF, habiF, hretF⟩ := hF
  obtain ⟨hdecW, hencW, hchkW, habiW, hretW⟩ := hW
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
  dsimp only [Run3, unitV, iterV, mapFoldV, forEachV, writerV, mapV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  subst hml
  subst hel
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases (show fb = [] ∨ fb ≠ [] by exact Classical.em _) with rfl | hfne
  ·
    simp only [List.length_nil] at *
    minirust_facts
    simp only [callFrame3, soloMachine, Array.replicate, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 H entering 4
    simp only [callFrame3, soloMachine, ← hl] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts

  ·
    minirust_facts
    simp only [callFrame3, soloMachine, Array.replicate, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 H entering 4
    simp only [callFrame3, soloMachine, ← hl] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts


/-- **`<Map<I, F> as Iterator>::for_each`** with `extend_trusted`'s writer: `fold` with the accumulator `()`. -/
theorem forEachUnit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ForEach.Names) (mf : List (Nat × Ty)) (sz : Nat) (itf fl : List (Nat × Ty)) (fs fa tot : Nat) (hb : ForEach.Body prog ns mf sz itf fl fs fa tot) (hp : ForEach.Ptrs fp ns)
    (hsz8 : sz % 8 = 0) (hsz : sz ≤ 9223372036854775807) (hsz0 : 0 < sz) (mb wb : Bytes) (hml : mb.length = sz) (hw : wb.length = 24) (pre post : List Allocation)
    (vM vw : Val BasicMemory) (hM : TypedAt pre (mapV mf sz).ty vM mb) (hW : TypedAt pre writerV.ty vw wb)
    (h : Fn3To o prog gp fp vp ns.MapFoldUnit.Map_fold (mapV mf sz) unitV forEachV unitV mb [] wb pre [] post) :
    Fn2To o prog gp fp vp ns.Map_for_each (mapV mf sz) writerV unitV mb wb pre [] post := by
  have hl := h.1
  minirust_open hb hp
  minirust_forget MapFoldUnit
  refine ⟨hl, ⟨_, by constructor <;> assumption⟩, ForEach.Map_for_each ns mf sz itf fl fs fa tot, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  replace hslot := hslot.swap (P' := post) hl hrl
  replace hM := hM.append L
  replace hW := hW.append L
  replace h := h.append L
  replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
  clear hrl
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  have hE : TypedAt pre forEachV.ty (.Tuple [vw]) wb := hW.tuple1 rfl (by omega) (by omega) hw
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
  obtain ⟨dd, hsz0', hrl, hR⟩ := hslot.elim
  obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0'
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ :=
    Bytes.twentyfour hw
  obtain ⟨hdecW, hencW, hchkW, habiW, hretW⟩ := hW
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
  dsimp only [Run3, unitV, forEachV, writerV, mapV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  minirust_facts
  simp only [callFrame2, soloMachine, Array.replicate, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to_top [MiniRust.fn3]
  minirust_call2 H entering 4
  simp only [callFrame3, soloMachine, ← hl] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit_junk hR ?_
  minirust_junk_parts

/-- **`<Map<I, F> as Iterator>::size_hint`**: the iterator's. -/
theorem mapSizeHint (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapSizeHint.Names) (mf : List (Nat × Ty)) (sz : Nat) (hb : MapSizeHint.Body prog ns mf sz) (hp : MapSizeHint.Ptrs fp ns)
    (itf fl : List (Nat × Ty)) (fs fa : Nat) (hfs : fs % fa = 0) (ib fb mb : Bytes) (hm : MapLayout itf fl fs fa mf sz ib fb mb)
    (hi : ib.length = 16) (hf : fb.length = fs) (n : Nat) (hn : n < 18446744073709551616) (pre : List Allocation)
    (h : RefCallIn o prog gp fp vp ns.range_size_hint 16 8 hintV ib pre (hintBytes n)) :
    RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes n) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, MapSizeHint.Map_size_hint ns mf sz, _, _, _, rfl, by assumption, ?_⟩
  intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
  have hrk := hrl.2
  replace hrl := hrl.1
  have hml := hm.length hi hf
  obtain ⟨oi, oc, hmf0, hmf1, ho1, ho2, ho3, ho4, hfi, hfc⟩ := hm.fields hfs hi hf
  have hsz8 := hm.1
  have hsz := hm.2.1
  clear hm
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have e : mb = mb.take oi ++ (ib ++ mb.drop (oi + 16)) := by
    rw [← hfi, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hE2 : EnvIn (pre ++ L) kx ax ab kd (dl ++ mb.take oi) ib (mb.drop (oi + 16) ++ dr) 8 := by
    obtain ⟨h1, h2, h3⟩ := hX
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; conv => lhs; rw [e]
      simp only [List.append_assoc]
    · rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]; push_cast at h2 ⊢; omega
    · unfold LocalAddr at h3 ⊢
      simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (show oi ≤ mb.length by omega)]
      omega
  have H := (h.at (A := pre ++ L) (by simp) hkl hE2)
  obtain ⟨⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := H
  replace H := H.append L2
  obtain ⟨hX, hdl, hax⟩ := hX
  replace hX := getElem?_append_of_some (l₂ := L2) hX
  have hpt : ax + ((dl ++ mb.take oi).length : Nat) = ax + dl.length + oi := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]; push_cast; omega
  rw [hpt] at H
  have hpl : pre.length ≤ (pre ++ L ++ L2).length := by simp only [List.length_append]; omega
  replace H := H.mono (S' := fun r => (pre ++ L ++ L2).length ≤ r ∧ kx ≠ r) (fun r h => ⟨by have := h.1; omega, h.2⟩)
  clear hE2 e hkl hrl hpl hpt h
  generalize pre ++ L ++ L2 = pre at *
  subst hk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  dsimp only [Run1, hintV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call' H entering 2
  simp only [hintBytes, soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- **`<Range<usize> as Iterator>::size_hint`**. -/
theorem rangeSizeHint (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeSizeHint.Names) (hb : RangeSizeHint.Body prog ns) (hp : RangeSizeHint.Ptrs fp ns)
    (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616) (pre : List Allocation) :
    RefCallIn o prog gp fp vp ns.range_size_hint 16 8 hintV ((u64Bytes s).toList ++ (u64Bytes e).toList) pre (hintBytes (e - s)) := by
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, RangeSizeHint.range_size_hint ns, _, _, _, rfl, by assumption, ?_⟩
  intro L kx ax ab kd dl dr hkl hX L2 k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
  have hrk := hrl.2
  obtain ⟨hX, hdl, hax⟩ := hX
  replace hX := getElem?_append_of_some (l₂ := L2) hX
  clear hrl hkl
  generalize pre ++ L ++ L2 = pre at *
  subst hk
  dsimp only [hintV] at *
  have hpl : ((u64Bytes s).toList ++ (u64Bytes e).toList).length = 16 := by simp [u64Bytes]
  rw [hpl] at hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  minirust_facts
  simp only [hintBytes, callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray,
    List.cons_append, List.nil_append, List.append_assoc] at ⊢
  rcases Nat.lt_or_ge s e with hse | hse
  · have hd : ((e - s : Nat) : Int) = (e : Int) - s := by omega
    rw [hd]
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts
  · have hd : e - s = 0 := by omega
    rw [hd]
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

end MiniRust.Library
