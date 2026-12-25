import MiniRustStd.Iter.FilterNext
import MiniRustStd.Iter.CollectGrow
import MiniRustStd.Iter.CollectSlice
import MiniRustStd.Iter.MapAdaptor

/-!
# `s.iter().copied().filter(p).collect::<Vec<i64>>()`

`iterCopied`, `iterFilter`: the adaptors, which only wrap the iterator. `filterRow`: the elements for which the predicate says yes, one call of `next` after the
other, as a `GrowRow`. `filterCollect_summary`: the vector of these elements, in order.
-/

namespace MiniRust.Library
open MiniRust MiniRust.Library.ExtendGrow

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `Copied<slice::Iter<T>>`'s field. -/
abbrev copiedF : List (Nat × Ty) := [(0, (iterV sliceIterF).ty)]

/-- The fields of `Filter<Copied<slice::Iter<T>>, F>`; the closure has the fields `fl` and `es` bytes aligned to `ea`. -/
abbrev filterF (fl : List (Nat × Ty)) (es ea : Nat) : List (Nat × Ty) := [(0, (iterV copiedF).ty), (16, .Tuple fl ⟨es, ea, none⟩ none)]

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`Iterator::copied(self)`** of a slice's iterator. -/
theorem iterCopied (ns : IterCopied.Names) (hb : IterCopied.Body prog ns) (hp : IterCopied.Ptrs fp ns) (ib : Bytes) (hi : ib.length = 16) (pre : List Allocation)
    (vi : Val BasicMemory) (hI : TypedAt pre (iterV sliceIterF).ty vi ib) :
    Fn1To o prog gp fp vp ns.Iter_copied (iterV sliceIterF) (iterV copiedF) ib pre ib pre := by
  minirust_open hb hp
  refine ⟨rfl, ⟨_, by constructor <;> assumption⟩, IterCopied.Iter_copied ns, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl hslot hr h0 h1
  replace hI := hI.append L
  clear hrl
  generalize pre ++ L = pre at *
  subst hk
  have hM : TypedAt pre (iterV copiedF).ty (.Tuple [vi]) ib := hI.tuple1 rfl (by omega) (by omega) hi
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := (show RetSlot pre r raddr 16 8 from hslot).elim16
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  obtain ⟨hdecI, hencI, hchkI, habiI, hretI⟩ := hI
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  dsimp only [iterV] at *
  minirust_facts
  simp only [callFrame1, soloMachine, List.cons_append, List.nil_append] at ⊢
  minirust_run 24 then minirust_exit

/-- **`Iterator::filter(self, f)`**: the iterator and the closure behind it. -/
theorem iterFilter (ns : IterFilter.Names) (fl : List (Nat × Ty)) (fs fa sz : Nat) (hb : IterFilter.Body prog ns fl fs fa sz) (hp : IterFilter.Ptrs fp ns)
    (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hsz8 : sz % 8 = 0) (hsz : sz ≤ I64_MAX) (p : Nat) (hszp : sz = 16 + fs + p)
    (ib fb : Bytes) (hi : ib.length = 16) (hf : fb.length = fs) (pre : List Allocation)
    (vi vf : Val BasicMemory) (hI : TypedAt pre (iterV copiedF).ty vi ib) (hF : TypedAt pre (.Tuple fl ⟨fs, fa, none⟩ none) vf fb) :
    Fn2To o prog gp fp vp ns.Copied_filter (iterV copiedF) ⟨.Tuple fl ⟨fs, fa, none⟩ none, fs, fa⟩ (mapV (filterF fl fs fa) sz) ib fb pre
      (ib ++ (fb ++ List.replicate p .Uninit)) pre := by
  have hm : MapLayout copiedF fl fs fa (filterF fl fs fa) sz ib fb (ib ++ (fb ++ List.replicate p .Uninit)) := ⟨hsz8, hsz, .inr ⟨p, hszp, rfl, rfl⟩⟩
  minirust_open hb hp
  refine ⟨rfl, ⟨_, by constructor <;> assumption⟩, IterFilter.Copied_filter ns fl fs fa sz, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
  replace hI := hI.append L
  replace hF := hF.append L
  clear hrl
  generalize pre ++ L = pre at *
  subst hk
  have hM := hm.typed hfa.pos hfs hi hf hI hF
  have hml := hm.length hi hf
  have h16 : 16 + fs ≤ sz := by omega
  clear hm hszp
  generalize ib ++ (fb ++ List.replicate p .Uninit) = mb at *
  obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, rfl⟩ := Bytes.sixteen hi
  have ep := hfa.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  subst hf
  obtain ⟨hdecI, hencI, hchkI, habiI, hretI⟩ := hI
  obtain ⟨hdecF, hencF, hchkF, habiF, hretF⟩ := hF
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  dsimp only [iterV, mapV, filterF] at *
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases (show fb = [] ∨ fb ≠ [] by exact Classical.em _) with rfl | hfne
  · simp only [List.length_nil] at *
    minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit
  · minirust_facts
    simp only [callFrame2, soloMachine, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then minirust_exit

/-- A list up to the first element for which `p` says yes. -/
theorem filter_cases (p : Int → Bool) : ∀ ws : List Int, ((∀ v ∈ ws, p v = false) ∧ ws.filter p = []) ∨
    ∃ us v vs, ws = us ++ v :: vs ∧ (∀ u ∈ us, p u = false) ∧ p v = true ∧ ws.filter p = v :: vs.filter p
  | [] => .inl ⟨by simp, rfl⟩
  | w :: ws => by
    cases hw : p w with
    | true => exact .inr ⟨[], w, ws, rfl, by simp, hw, by rw [List.filter_cons_of_pos hw]⟩
    | false =>
      have hf : (w :: ws).filter p = ws.filter p := List.filter_cons_of_neg (by simp [hw])
      rcases filter_cases p ws with ⟨h, h'⟩ | ⟨us, v, vs, rfl, h1, h2, h3⟩
      · exact .inl ⟨List.forall_mem_cons.mpr ⟨hw, h⟩, hf.trans h'⟩
      · exact .inr ⟨w :: us, v, vs, rfl, List.forall_mem_cons.mpr ⟨hw, h1⟩, h2, hf.trans h3⟩

section
variable (ns : FilterNext.Names) (nh : FilterSizeHint.Names) (es ea : Nat) (fl : List (Nat × Ty))
    (hb : FilterNext.Body prog ns fl es ea (16 + es) 8 (.Int ⟨.Signed, 8⟩) 8) (hp : FilterNext.Ptrs fp ns)
    (hbh : FilterSizeHint.Body prog nh fl es ea (16 + es) 8) (hph : FilterSizeHint.Ptrs fp nh)
    (hea : ElemAlign ea) (hesa : es % ea = 0) (hes8 : es % 8 = 0) (hes : 16 + es ≤ I64_MAX)
    (pre : List Allocation) (eb : Bytes) (heb : eb.length = es) (vE : Val BasicMemory) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (p : Int → Bool)
include hea hesa hes8 hes heb hE

/-- The iterator is a value of its type. -/
theorem filter_typed (n ks : Nat) (a : Int) (hq : SliceRef 8 8 pre n (some (ks, a))) :
    ∃ v, TypedAt pre (mapV (filterF fl es ea) (16 + es)).ty v (ptrBytes ks a ++ (ptrBytes ks (a + 8 * n) ++ eb)) := by
  obtain ⟨vi, hi⟩ := hq.iter (.inr (.inr (.inr rfl)))
  have hl : (vecPtr 8 (some (ks, a)) ++ vecPtrAt 8 (some (ks, a)) ((8 : Nat) * (n : Nat))).length = 16 := by rw [List.length_append, vecPtr_length, vecPtrAt_length]
  have hc := hi.tuple1 (sz := 16) (al := 8) rfl (by omega) (by omega) hl
  have hm : MapLayout copiedF fl es ea (filterF fl es ea) (16 + es) (vecPtr 8 (some (ks, a)) ++ vecPtrAt 8 (some (ks, a)) ((8 : Nat) * (n : Nat))) eb _ :=
    ⟨by omega, hes, .inr ⟨0, rfl, rfl, rfl⟩⟩
  have := hm.typed hea.pos hesa hl heb hc hE
  simp only [List.replicate_zero, List.append_nil, List.append_assoc] at this
  exact ⟨_, this⟩

include hb hp hbh hph
/-- **The elements of the filter**: from the elements `ws` of the slice, those for which the predicate says yes, in order. -/
theorem filterRow (g : Nat → Int) (ks : Nat) (e : Int) (sr : Bytes) (sa : Int) (als : Nat) (kks : AllocationKind) (tot : Nat) (htot : tot ≤ I64_MAX) (hsa : LocalAddr sa 1 tot) :
    ∀ (m : Nat) (ws : List Int) (i : Nat) (a : Int) (sl : Bytes), ws.length ≤ m →
      (∀ v ∈ ws, I64 v ∧ RefPredTo o prog gp fp vp ns.FilterTryFold.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre (p v)) →
      pre[ks]? = some ⟨(sl ++ (i64sBytes ws ++ sr)).toArray, sa, als, kks, true, ()⟩ →
      sl.length + 8 * ws.length + sr.length = tot → a = sa + sl.length → e = a + 8 * (ws.length : Int) → a % 8 = 0 →
      (∀ m, (ws.filter p).getD m 0 = g (i + m)) →
      GrowRow o prog gp fp vp ns.Filter_next nh.Filter_size_hint (16 + es) (mapV (filterF fl es ea) (16 + es)).ty g pre (ws.filter p).length i
        (ptrBytes ks a ++ (ptrBytes ks e ++ eb)) := by
  intro m
  induction m with
  | zero =>
    intro ws i a sl hm hws hS hl ha he hal _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hm)
    subst hl
    exact ⟨_, filterNext_none o prog gp fp vp ns es ea fl hb hp hea hesa hes pre ks a e eb heb sl sr sa als kks [] [] (by simp) hS hsa htot ha (by simpa using he) hal rfl⟩
  | succ m ih =>
    intro ws i a sl hm hws hS hl ha he hal hg
    subst hl
    rcases filter_cases p ws with ⟨h, h'⟩ | ⟨us, v, vs, rfl, h1, h2, h3⟩
    · rw [h']
      exact ⟨_, filterNext_none o prog gp fp vp ns es ea fl hb hp hea hesa hes pre ks a e eb heb sl sr sa als kks ws [] (fun v hv => by have := hws v hv; rwa [h v hv] at this)
        (by rw [List.append_nil]; exact hS) (by simpa using hsa) (by simpa using htot) ha (by simpa using he) hal rfl⟩
    · have hv := hws v (by simp)
      rw [h2] at hv
      have hlen : (us ++ v :: vs).length = us.length + (v :: vs).length := List.length_append
      have hlu := i64sBytes_length us
      have hl8 : (i64Bytes v).length = 8 := rfl
      have hg0 : v = g i := by have := hg 0; rwa [h3] at this
      rw [hlen] at hsa htot he
      simp only [List.length_cons, List.length_append] at hm hlen
      have hnx := filterNext_found o prog gp fp vp ns es ea fl hb hp hea hesa hes pre ks a e eb heb sl sr sa als kks us (v :: vs)
        (fun u hu => by have := hws u (by simp [hu]); rwa [h1 u hu] at this) hS hsa htot ha (by rw [he]; push_cast; omega) hal v vs rfl hv.1 hv.2
      have he' : e = a + 8 * (us.length : Int) + 8 + 8 * (vs.length : Int) := by rw [he, List.length_cons]; push_cast; omega
      have hS' : pre[ks]? = some ⟨((sl ++ (i64sBytes us ++ i64Bytes v)) ++ (i64sBytes vs ++ sr)).toArray, sa, als, kks, true, ()⟩ := by
        rw [hS]; congr 3; simp only [i64sBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have hsl : (sl ++ (i64sBytes us ++ i64Bytes v)).length = sl.length + 8 * us.length + 8 := by rw [List.length_append, List.length_append, hlu, hl8]; omega
      simp only [List.length_cons] at hsa htot
      have hq : SliceRef 8 8 pre vs.length (some (ks, a + 8 * us.length + 8)) :=
        ⟨sa, als, kks, sl ++ (i64sBytes us ++ i64Bytes v), i64sBytes vs, sr, by rw [hS']; simp only [List.append_assoc], i64sBytes_length vs, by rw [hsl, ha]; push_cast; omega, by omega,
          by rw [hsl, i64sBytes_length]; refine ⟨hsa.1, hsa.2.1, ?_⟩; have := hsa.2.2; push_cast at this ⊢; omega, by omega⟩
      rw [h3, List.length_cons]
      refine ⟨_, 0, vs.length, hg0 ▸ hnx, hg0 ▸ hv.1, ?_, ?_, Nat.zero_le _, ?_⟩
      · rw [he']; exact filter_typed es ea fl hea hesa hes8 hes pre eb heb vE hE vs.length ks _ hq
      · rw [he']; exact filterSizeHint o prog gp fp vp nh es ea fl hbh hph hes pre vs.length ks _ eb heb hq
      · refine ih vs (i + 1) (a + 8 * us.length + 8) (sl ++ (i64sBytes us ++ i64Bytes v)) (by omega) (fun w hw => hws w (by simp [hw])) hS' ?_ ?_ he' (by omega) ?_
        · rw [hsl]; simp only [List.length_append, List.length_cons]; omega
        · rw [hsl, ha]; push_cast; omega
        · intro m; have := hg (m + 1); rw [h3] at this; rw [show i + 1 + m = i + (m + 1) by omega, ← this]; rfl

/-- **`filter(p).collect::<Vec<i64>>()`**: the vector of the elements for which the predicate says yes, in order. -/
theorem filterCollect_summary (nc : CollectNext.Names) (hbc : CollectNext.Body prog nc (16 + es) (filterF fl es ea) VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩))
    (hpc : CollectNext.Ptrs fp nc) (hn1 : nc.FromIterNext.StepBy_next = ns.Filter_next) (hn2 : nc.FromIterNext.StepBy_size_hint = nh.Filter_size_hint)
    (hn3 : nc.FromIterNext.ExtendNext.StepBy_next = ns.Filter_next) (hn4 : nc.FromIterNext.ExtendNext.StepBy_size_hint = nh.Filter_size_hint)
    (xs : List Int) (hxs : ∀ v ∈ xs, I64 v ∧ RefPredTo o prog gp fp vp ns.FilterTryFold.none__closure_0_ es ea ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb (i64Bytes v) pre (p v))
    (ks : Nat) (a : Int) (sl sr : Bytes) (sa : Int) (als : Nat) (kks : AllocationKind) (hS : pre[ks]? = some ⟨(sl ++ (i64sBytes xs ++ sr)).toArray, sa, als, kks, true, ()⟩)
    (htot : sl.length + 8 * xs.length + sr.length ≤ I64_MAX) (hsa : LocalAddr sa 1 (sl.length + 8 * xs.length + sr.length)) (ha : a = sa + sl.length) (hal : a % 8 = 0)
    (hN : 16 * xs.length + 32 ≤ VEC_BYTES_MAX) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 (16 + es) →
      Reaches o (CollectPost prog gp fp vp pre r raddr (fun i => (xs.filter p).getD i 0) (xs.filter p).length cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes ks a ++ (ptrBytes ks (a + 8 * xs.length) ++ eb)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CollectNext.StepBy_collect nc (16 + es) (filterF fl es ea) VEC_WORDS_MAX 8 (.Int ⟨.Signed, 8⟩)) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hq : SliceRef 8 8 pre xs.length (some (ks, a)) :=
    ⟨sa, als, kks, sl, i64sBytes xs, sr, by rw [hS]; simp only [List.append_assoc], i64sBytes_length xs, ha, hal, by rw [i64sBytes_length]; exact hsa, by omega⟩
  obtain ⟨vI, hI⟩ := filter_typed es ea fl hea hesa hes8 hes pre eb heb vE hE xs.length ks a hq
  have hrow := filterRow o prog gp fp vp ns nh es ea fl hb hp hbh hph hea hesa hes8 hes pre eb heb vE hE p (fun i => (xs.filter p).getD i 0) ks (a + 8 * xs.length) sr sa als kks _ htot hsa
    xs.length xs 0 a sl (Nat.le_refl _) hxs hS rfl ha rfl hal (fun m => by simp)
  exact collectGrow_summary o prog gp fp vp nc (16 + es) (filterF fl es ea) hbc hpc (by omega) hes (by omega) (hn3.trans hn1.symm) (hn4.trans hn2.symm) pre _ _ _
    (by simp only [List.length_append, ptrBytes, u64Bytes, List.length_map, List.length_cons, List.length_nil, heb]; omega) vI hI (by rw [hn1, hn2]; exact hrow)
    (by have := List.length_filter_le p xs; omega)
end
end

end MiniRust.Library
