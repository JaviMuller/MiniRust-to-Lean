import SB0023.Funs
import SB0023.Layout

/-!
# SB-0023: `del_min` in Rust is correct

`entry`: the entry function on the forest as the adapter places it, from `fun_del`; `correct`: VerificationGym's statement.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SB0023 Problems.SB0023.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The translation as the Rust adapter runs it. -/
noncomputable def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

abbrev lts : List (LocalName × Ty) := [(⟨1⟩, vecTy)]
abbrev fe : Function := Del.translation_del_min program.Del_names

theorem facts : EntryFacts program impl.prog.types.entry fe vecTy lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide +kernel

theorem size_vec : sizeAlign vecTy = .ok (vecTy.sizeN, 8) := rfl

/-- The argument as the adapter places it. -/
abbrev es (ts : List Tr) (h : AdmL ts) (hs : 40 * ts.length ≤ I64_MAX) : List SliceSpec :=
  [.obj (valueArg (valL ts) (Pl.vec treeTy 8 (plL ts)) (encs_forest h hs).good)]

theorem setup {ts : List Tr} (h : AdmL ts) (hs : 40 * ts.length ≤ I64_MAX) :
    ∃ info, SharedSetup impl (uns ts) (es ts h hs) fe vecTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk size_vec) .nil, ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro n p v e t hp hv he ht
    match n with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact valueArg_matches rfl rfl (by decide) (encs_forest h hs)
    | n + 1 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ownedArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rfl

/-- What the call leaves: the result `us`, every other allocation the call made dead. -/
def Post (us : List Tr) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ vecTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ forestV us A ids bs ∧ ∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {ts us : List Tr} (h : AdmL ts) (hs : 40 * ts.length ≤ I64_MAX) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe vecTy lts (sliceImage (es ts h hs)) (Post us)) (hok : ok (valL us) [valL ts]) : impl.Total (uns ts) ok := by
  obtain ⟨_, hS⟩ := setup h hs
  refine total_of_summary_owned impl (uns ts) ok hS size_vec (n := 1) (by simp only [depthC]; omega) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (valL us).hasTy .unit problem.sig.ret = true := VG.Abstract.toVal_hasTy (α := List Tree) (uns us)
  refine ⟨valL us, forestV us, fun _ => .unit, ids, decs_forest us, hnd, result_of_rep hA he hids (forestV_good us) hrep, hty,
    ⟨fun _ => [], ⟨fun h => absurd h Bool.false_ne_true, trivial⟩, ?_⟩, hok⟩
  intro j a h
  simpa [specIds, es, ownedArg] using hj j a h

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

section
variable {es : List SliceSpec} {n₀ : Nat} {addrs : List Int} {A : List Allocation} {j : Nat} {τ : Ty} {r : RepV} {v : VG.Val} {p : Pl}
  {cell : Nat → Option Nat} {bytes : Nat} {obs : Bool} {Final : After → Nat → VG.Val → List Nat → Prop}

/-- `owned_placed`, with the argument's first cell, `specN es j`. -/
theorem owned_at {h : p.Good τ r} (hP : CellsPlaced (specSS es 0) n₀ addrs A) (hj : es[j]? = some (.obj (ownedArg v p h cell bytes obs Final))) :
    ∃ (w : Val BasicMemory) (bs : Bytes) (ids : List Nat), ((sliceImage es).args (cellPtrs n₀ addrs))[argIdx es j]? = some w ∧
      τ.encode w = .ok bs ∧ r A ids bs ∧ InR ids (n₀ + specN es j) p.size := by
  obtain ⟨S, W, hN, hH⟩ := sliceImage_argN es j _ hj (cellPtrs n₀ addrs)
  obtain ⟨bs, h1, h2, -, h4⟩ := h.placed _ _ hH n₀ addrs hP.addrsOk
  obtain ⟨ids, hr, hi⟩ := h4 A hP.here
  exact ⟨_, bs, ids, hN.trans (congrArg some ((h.plain _).val _ S W)), h1, hr, hi⟩

end

/-- The empty global behind `Box::new_uninit`'s layout. -/
theorem boxGlobal {gp : Map GlobalName (ThinPointer BasicProvenance)} {pre : List Allocation} (hgl : GlobalsAt program gp pre) : G0At gp := by
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ program.globals, y.1 = program.BoxNewUninitT_names.BoxNewUninit.g0 := by decide
  obtain ⟨ag, kg, h1, -, h2⟩ := hgl y hy
  rw [hy'] at h1
  obtain ⟨-, h2, h3⟩ := AddrFit.bounds h2
  exact ⟨ag, kg, h1, h2, by omega⟩

/-- **The entry function on the argument's image**, from `del_min`'s summary. -/
theorem entry {ts : List Tr} (h : AdmL ts) (hs : 40 * ts.length ≤ I64_MAX) (h0 : ts ≠ []) (hn : Tr.nodesL ts ≤ NODES) (hk : ∀ t ∈ ts, Rk t)
    (hk' : ∀ t ∈ (getMinRest ts).1.kids, Rk t) : EntrySummaryH program fe vecTy lts (sliceImage (es ts h hs)) (Post (delMin ts)) := by
  obtain ⟨_, hS⟩ := setup h hs
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn hgl hcells hA hAl hret hx0 hxl
  obtain ⟨x1, rfl, f1⟩ : ∃ x1, xl = [x1] ∧ Init.AddrFit 24 8 x1 := by
    rcases hxl with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es ts h hs)).cells.length := hcells.length_eq.symm
  obtain ⟨w, bs, ids, k1, k2, k3, k4⟩ := owned_at (j := 0) hP rfl
  have hN0 : specN (es ts h hs) 0 = 0 := rfl
  rw [hN0] at k4
  have hargs : (sliceImage (es ts h hs)).args (cellPtrs pre.length addrs) = [w] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es ts h hs)).args (cellPtrs pre.length addrs) = [v0] := ⟨_, rfl⟩
    rw [hv] at k1 ⊢
    rw [show v0 = _ from Option.some.inj k1]
  rw [hargs]
  have hm : argLocals lts [x1] [w] = [⟨bs.toArray, x1, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, k2]; rfl
  rw [hm]
  have hlt : ∀ i ∈ ids, i < A.length := (forestV_good ts).bound _ _ _ k3
  have k3' := forestR_good.append [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩] k3
  have hsum := fun_del (o := o) (gp := gp) (vp := vp) hfn (boxGlobal hgl) ts h0 hn hk hk'
    (A ++ [⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩]) ids bs ⟨ids, [], by simp, forestV_good ts, k3', rfl⟩ k4.1
    (fun i hi a ha => by obtain ⟨a', e1, e2⟩ := forest_heap k3' i hi; rw [e1] at ha; cases ha; exact e2)
    (A.length + 1) A.length raddr x0 x1 acc cf callers nb ub ch out
    (by simp) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds hx0) (AddrFit.bounds f1)
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨rb, _, M, acc', c', rfl, ⟨p, hL, p1, _, rfl, -, hR, rfl⟩, rfl⟩
  simp only [List.append_nil] at hL
  have hset : (A ++ [(⟨Array.replicate 24 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length ⟨rb.toArray, raddr, 8, .Stack, true, ()⟩ =
      A ++ [⟨rb.toArray, raddr, 8, .Stack, true, ()⟩] := by
    rw [List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset] at hL
  have hXl : (A ++ [(⟨rb.toArray, raddr, 8, .Stack, true, ()⟩ : Allocation)]).length = A.length + 1 := by simp
  have hMl : A.length + 1 ≤ M.length := hXl ▸ hL.len
  have hMr : M[A.length]? = some ⟨rb.toArray, raddr, 8, .Stack, true, ()⟩ := by
    rw [hL.keep _ (by omega) (fun hi => by have := hlt _ hi; omega)]; simp
  have hME : M = M.take A.length ++ ⟨rb.toArray, raddr, 8, .Stack, true, ()⟩ :: M.drop (A.length + 1) := by
    have hlt' : A.length < M.length := by omega
    have e := (List.getElem?_eq_some_iff.mp hMr).2
    conv_lhs => rw [← List.take_append_drop A.length M, List.drop_eq_getElem_cons hlt', e]
  obtain ⟨v, hv⟩ := forestR_typed hR
  have hsz : A.length = pre.length + addrs.length := by rw [hla]; exact hAl
  have hTl : (M.take A.length).length = A.length := by rw [List.length_take]; omega
  have cellP : ∀ i (_ : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  refine ⟨v, rb, M.take A.length, M.drop (A.length + 1), acc', out, c', hTl, fun i hi => ?_, ⟨M, p1, rb, ⟨?_, ?_⟩, hv.encode, hL.nodup, ?_, hR, ?_⟩, hv.encode, ?_⟩
  · rw [List.getElem?_take_of_lt (by omega), hL.keep _ (by omega) (fun hc => by have := k4.2 _ hc; omega), List.getElem?_append_left (by omega)]
  · intro k al hk
    have hk1 := (List.getElem?_eq_some_iff.mp hk).1
    simp only [List.length_drop, hTl] at hk1
    simp only at hk
    rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)] at hk
    exact ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), hk⟩
  · intro j
    simp only [List.getElem?_drop]
  · intro k hk
    rcases hL.src k hk with hc | hc
    · have := k4.2 _ hc
      have := hlt _ hc
      exact .inl ⟨k - pre.length, _, by simp only [List.length_drop, hTl]; omega, cellP k (by omega) (by omega)⟩
    · exact .inr ⟨k - (A.length + 1), by simp only; omega⟩
  · intro j a hj
    rw [List.getElem?_drop] at hj
    by_cases ha : a.live = true
    · exact .inr (hL.live _ a hj (.inr (by omega)) ha)
    · exact .inl (by simpa using ha)
  · exact congrArg (fun L => soloMachine program gp fp vp L acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c') hME

/-- `Impl.Admits` for one parameter: its integers are in range. -/
theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

/-- **SB-0023**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  intro ts0 hpre hadm
  obtain ⟨ts, rfl⟩ : ∃ ts, ts0 = uns ts := ⟨ofTrees ts0, (uns_of ts0).symm⟩
  have hw : VG.Rust.Val.weightL (problem.args.toVals (uns ts)) ≤ 2 ^ 47 := hadm.1 _ (List.mem_append_left _ (List.mem_append_right _ (by
    have : (impl.binding.binding.params.any fun p => !p.isScalarSlice && p.layout.holdsVec) = true := by decide
    simp only [this, ite_true]; exact List.mem_singleton_self _)))
  have hn : Tr.nodesL ts ≤ 2 ^ 47 := Nat.le_trans (weight_forest ts) hw
  have hx := adm_forest hn (admits_param impl (uns ts) hadm (k := 0) rfl rfl rfl rfl)
  have hs : 40 * ts.length ≤ I64_MAX := by have := Tr.length_le_nodesL ts; omega
  have hpre' : del_min_precond (uns ts) := hpre
  have h0 : ts ≠ [] := by rintro rfl; exact hpre'.2 rfl
  have hi := (inv_iff ts).mp hpre'.1.2
  have hm := (getMinRest_sub ts h0).1
  have hk' : ∀ t ∈ (getMinRest ts).1.kids, Rk t := by
    obtain ⟨hb, -⟩ := hi.1 _ hm
    generalize (getMinRest ts).1 = u at hb
    obtain ⟨r, x, us⟩ := u
    exact fun t ht => ((bt_node.mp hb).1 t ht).rk
  refine total hx hs _ (entry hx hs h0 hn (fun t ht => (hi.1 t ht).1.rk) hk') ⟨uns (delMin ts), uns ts, VG.Abstract.ofVal_toVal _,
      problem.args.ofVals_toVals (uns ts), ?_, delMin_ok hpre'⟩
  intro n p hn _ hobs hdel
  match n with
  | 0 => exact absurd hobs (by decide)
  | n + 1 => simp [problem] at hn

end MiniRust.VGTest.SB0023
#print axioms MiniRust.VGTest.SB0023.correct
