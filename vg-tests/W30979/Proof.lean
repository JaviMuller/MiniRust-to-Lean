import W30979.Program
import W30979.Range
import W30979.Even

/-! W3-0979 (`even`): the translation is correct (`Impl.Correct`). -/

namespace MiniRust.VGTest.W30979
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.W30979 Problems.W30979.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

noncomputable def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩
abbrev V : String := "std::vec::Vec<i64>"
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev vecR (xs : List Int) : RepV := fun A => Rep.vec 8 8 intR A xs
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, i64T), (⟨2⟩, i64T)]
abbrev fe : Function := Even.translation_even program.Even_names

def vt : VecTable types V := vec_table

abbrev toV (xs : List Int) : VG.Val := .seq (xs.map .int)

theorem decs (xs : List Int) : Decs types 1 none (.vec (.int .i64)) V vecTy (vecR xs) (toV xs) :=
  decs_vec (n := 1) (ty := V) (r := intR) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
    fun i _ => decs_int .i64 i (ty := "i64") (by decide +kernel)

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry fe vecTy lts := by
  refine ⟨program.check_wf_eq, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

/-- The arguments as the adapter places them. -/
abbrev es (s e : Int) : List SliceSpec := [.scalar (.int s), .scalar (.int e)]

theorem scalar_i64 {i : Int} (h : I64 i) : SliceSpec.LocalOk i64T (.scalar (.int i)) :=
  .inl ⟨_, _, rfl, rfl, (I64_iff_can_represent _).mp h⟩

theorem setup {s e : Int} (hs : I64 s) (he : I64 e) : ∃ info, SharedSetup impl (s, e) (es s e) fe vecTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (scalar_i64 hs) (.cons (scalar_i64 he) .nil), ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro n p v e t hp hv he ht
    match n with
    | 0 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | n + 2 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rfl

/-- What the call leaves: the returned `Vec` holds `ys`; every other allocation it made is dead. -/
def Post (ys : List Int) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ vecTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ vecR ys A ids bs ∧ ∀ (j : Nat) (a : Allocation), junk[j]? = some a → a.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {s e : Int} {ys : List Int} (hs : I64 s) (he : I64 e) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe vecTy lts (sliceImage (es s e)) (Post ys)) (hok : ok (toV ys) [.int s, .int e]) : impl.Total (s, e) ok := by
  obtain ⟨_, hS⟩ := setup hs he
  refine total_of_summary_owned impl (s, e) ok hS sizeAlign_vecTy (n := 1) (by simp only [depthC]; omega) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, hen, hnd, hids, hrep, hj⟩
  have hty : (toV ys).hasTy .unit Problems.W30979.problem.sig.ret = true := VG.Abstract.toVal_hasTy (α := List Int) ys
  refine ⟨toV ys, vecR ys, fun _ => .unit, ids, decs ys, hnd,
    result_of_rep hA hen hids (.of_good (Rep.vec_good (Rep.pure_good _)) ys) hrep, hty, ⟨fun _ => [], trivial, fun j a h => ?_⟩, hok⟩
  rcases hj j a h with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem evenList_length (s e : Int) : (evenList s e).length = len s e := by
  unfold evenList len
  have hd : debOf s = deb s := rfl
  rw [hd]
  split
  · rw [upList_length, stepCount]; split <;> omega
  · rw [downList_length, downCount]; split <;> omega

theorem evenList_mem {s e x : Int} (hs : I64 s) (he : I64 e) (hf : s % 2 = 0 ∨ I64 (s + 1)) (h : x ∈ evenList s e) : I64 x ∧ x % 2 = 0 := by
  have hb := I64.bounds hs
  have hb' := I64.bounds he
  have h1 : debOf s % 2 = 0 := by unfold debOf; split <;> omega
  have h2 : -9223372036854775808 ≤ debOf s ∧ debOf s < 9223372036854775808 := by
    unfold debOf; split
    · exact hb
    · rcases hf with hf | hf
      · omega
      · exact I64.bounds hf
  rw [I64_iff]
  unfold evenList at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have := stepElem_lt (List.mem_range.1 hi)
    refine ⟨by omega, ?_⟩
    unfold stepElem; push_cast; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have hi := List.mem_range.1 hi
    unfold downCount at hi
    unfold revElem
    push_cast
    split at hi <;> omega

/-- `even(s, e)` in the program. -/
theorem even_full (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) {s e : Int} (hs : I64 s) (he : I64 e) (hf : s % 2 = 0 ∨ I64 (s + 1))
    (hsz : 8 * (evenList s e).length ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (NewVec program gp fp vp pre r raddr (evenList s e) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine program gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes s).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩])
          acc ({ func := fe
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨11⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  have hB := program.Even_body
  have hP := Even.ptrs_of_fns hB hfn
  have hb0 := I64.bounds hs
  have hb1 := I64.bounds he
  have hd : I64 (debOf s) := by
    unfold debOf; split
    · exact hs
    · exact hf.resolve_left (by assumption)
  refine even_summary o program gp fp vp program.Even_names hB hP s e hs he (fun xs st hst hxs => ?_) hf
  rcases hst with ⟨hse, rfl⟩ | ⟨hse, rfl⟩
  · have hx : evenList s e = upList (debOf s) e := by rw [evenList, ite_eq_left hse]
    rw [hx, upList_length] at hsz
    rw [hxs, hx]
    exact range_up o program gp fp vp program.Even_names.Range hB.Range hP.Range program.StepForEach_names program.StepSizeHint_names
      program.StepForEach_body (StepForEach.ptrs_of_fns program.StepForEach_body hfn) program.StepSizeHint_body (StepSizeHint.ptrs_of_fns program.StepSizeHint_body hfn)
      rfl rfl rfl (debOf s) e hd he hsz
  · have hx : evenList s e = downList (debOf s) e := by rw [evenList, ite_eq_right (by omega)]
    rw [hx, downList_length] at hsz
    rw [hxs, hx]
    have he' : I64 (e + 1) := by
      rw [I64_iff]
      rcases hf with hf | hf
      · omega
      · have := I64.bounds hf; omega
    exact range_down o program gp fp vp program.Even_names.Range hB.Range hP.Range program.RevStepNext_names program.RevStepSizeHint_names
      program.RevStepNext_body (RevStepNext.ptrs_of_fns program.RevStepNext_body hfn) program.RevStepSizeHint_body (RevStepSizeHint.ptrs_of_fns program.RevStepSizeHint_body hfn)
      rfl rfl rfl (debOf s) e hd he he' (by omega)

theorem encode_i64 {v : Int} (h : I64 v) : i64T.encode (P := BasicProvenance) (.Int v) = .ok (i64Bytes v) := by
  simpa only [Ty.encode] using encodeInt_i64 h

theorem encode_none : vecTy.encode (vecVal ⟨8, none⟩ 0 0) = .ok (vecHdr 0 (vecPtr 8 none) 0) :=
  encode_vecVal (encode_ptr_none (by omega) (by omega)) rfl (by omega) (by omega) (by omega) (by omega)

theorem encode_some {kn : Nat} {an : Int} {cap n : Nat} (h0 : 0 < an) (h1 : an < 18446744073709551616) (hc : cap < 18446744073709551616) (hn : n ≤ cap) :
    vecTy.encode (vecVal ⟨an, some (⟨kn⟩, ())⟩ cap n) = .ok (vecHdr cap (vecPtr 8 (some (kn, an))) n) :=
  encode_vecVal (encode_ptr_bytes (by omega) h1) rfl (by omega) (by omega) (by omega) (by omega)

/-- **The entry function on the arguments' image**: the returned `Vec` holds `evenList s e`. -/
theorem entry {s e : Int} (hs : I64 s) (he : I64 e) (hf : s % 2 = 0 ∨ I64 (s + 1)) (hsz : 8 * (evenList s e).length ≤ 9223372036854775800) :
    EntrySummaryH program fe vecTy lts (sliceImage (es s e)) (Post (evenList s e)) := by
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn _ hcells hA hAl hret h0 hxl
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xl = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxl with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hargs : (sliceImage (es s e)).args (cellPtrs pre.length addrs) = [.Int s, .Int e] := rfl
  rw [hargs]
  have hm : argLocals lts [x1, x2] [.Int s, .Int e] = [⟨(i64Bytes s).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes e).toArray, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, encode_i64 hs, encode_i64 he]; rfl
  rw [hm]
  have hsum := even_full o gp fp vp hfn hs he hf hsz
    (A ++ [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub ch out
    (by simp) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2)
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  have hset : ∀ X : Allocation, (A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length X = A ++ [X] := fun X => by
    rw [List.set_append_right _ _ (Nat.le_refl _)]; simp
  have hIn : ∀ (X : Allocation) (junk : List Allocation), (After.mk (cellPtrs pre.length addrs) (A.drop pre.length) (A.length + 1) junk).In (A ++ [X] ++ junk) := by
    intro X junk
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      have hla : addrs.length = (sliceImage (es s e)).cells.length := hcells.length_eq.symm
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  have hxs : ∀ x ∈ evenList s e, I64 x := fun x hx => (evenList_mem hs he hf hx).1
  rintro m (⟨hnil, junk, acc', c', hjk, rfl⟩ | ⟨kn, an, cap, n, d, hkn, ⟨hc0, hn, hnc, hcb, hdl, hdt⟩, ⟨ha0, ha1, ha2, -⟩, junk, acc', c', hjk, hpost, rfl⟩)
  · rw [hset]
    have hrep : ∀ X : Allocation, vecR (evenList s e) (A ++ [X] ++ junk) [] (vecHdr 0 (vecPtr 8 none) 0) := fun X => by
      rw [hnil]; exact Rep.vec_iff.mpr ⟨0, none, [], [], Nat.le_refl _, ⟨rfl, rfl⟩, rfl, rfl, by simp [Rep.seq]⟩
    refine ⟨_, _, A, junk, acc', out, c', rfl, fun _ _ => rfl, ⟨_, [], _, hIn ⟨#[], raddr, 8, .Stack, true, ()⟩ junk, encode_none, List.nodup_nil, by simp, hrep _,
      fun j a h => .inl (hjk a (List.mem_of_getElem? h)).1⟩, encode_none, ?_⟩
    rw [List.append_assoc]; rfl
  · rw [hset] at hpost ⊢
    simp only [List.length_append, List.length_singleton] at hkn hjk
    have hrep : ∀ X : Allocation, vecR (evenList s e) (A ++ [X] ++ junk) [kn] (vecHdr cap (vecPtr 8 (some (kn, an))) n) := fun X => by
      refine Rep.vec_iff.mpr ⟨cap, some (kn, an), d, [], by omega, ⟨hc0, by omega, ?_, ⟨ha0, ha1, by omega⟩, hdl⟩, by rw [hn], rfl, ?_⟩
      · rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)] at hpost ⊢
        simpa only [List.length_append, List.length_singleton] using hpost
      · rw [hn, hdt]; exact Rep.seq_i64 hxs
    have hv := encode_some (kn := kn) (cap := cap) (n := n) ha1 (by omega) (by omega) hnc
    refine ⟨_, _, A, junk, acc', out, c', rfl, fun _ _ => rfl, ⟨_, [kn], _, hIn ⟨#[], raddr, 8, .Stack, true, ()⟩ junk, hv, List.nodup_singleton _, ?_, hrep _,
      fun j a h => ?_⟩, hv, ?_⟩
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact .inr ⟨i - (A.length + 1), by simp only; omega⟩
    · rcases hjk j a h with h | h
      · exact .inl h.1
      · exact .inr h.2
    · rw [List.append_assoc]; rfl

/-! ## The theorem -/

theorem spec_ok {s e : Int} (hs : I64 s) (he : I64 e) (hf : s % 2 = 0 ∨ I64 (s + 1)) (h : even_precond s e) : even_postcond s e (evenList s e) h := by
  intro i hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact (evenList_mem hs he hf (List.getElem_mem hi)).2

/-- **W3-0979**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨s, e⟩ hpre hadm
  have fs : VG.Rust.IntTy.i64.Fits s := VG.Rust.fits_of_admits impl (s, e) hadm (k := 0) rfl rfl rfl rfl
  have fe' : VG.Rust.IntTy.i64.Fits e := VG.Rust.fits_of_admits impl (s, e) hadm (k := 1) rfl rfl rfl rfl
  have hs : I64 s := by rw [I64_iff]; simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] at fs; omega
  have he : I64 e := by rw [I64_iff]; simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] at fe'; omega
  have hf : s % 2 = 0 ∨ I64 (s + 1) := hadm.2 _ (List.mem_cons_self ..)
  have hl : len s e * 8 ≤ 2 ^ 63 - 1 := hadm.2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hsz : 8 * (evenList s e).length ≤ 9223372036854775800 := by rw [evenList_length]; omega
  refine total hs he _ (entry hs he hf hsz) ⟨evenList s e, (s, e), VG.Abstract.ofVal_toVal _, problem.args.ofVals_toVals (s, e), ?_, spec_ok hs he hf hpre⟩
  intro n p hn _ hobs hdel
  match n with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | n + 2 => simp [problem] at hn

end MiniRust.VGTest.W30979
#print axioms MiniRust.VGTest.W30979.correct
