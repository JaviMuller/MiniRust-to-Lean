import Problems.AV0055.Problem
import Problems.AV0055.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import AV0055.Program
import AV0055.Dequeue

/-! AV-0055: the arguments as the adapter places them, the result, and `Impl.Correct`. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

open MiniRust.Entry VG.Rust Problems.AV0055 Problems.AV0055.rust

/-! ## A `Vec` argument as the adapter places it has its length as its capacity (`Rep.vec` allows any) -/

/-- The header says so: the capacity in `bs` is `n`. -/
def Exact (n : Nat) (bs : Bytes) : Prop := ∃ pb : Bytes, pb.length = 8 ∧ bs = vecHdr n pb n

/-- `placedAt_vec`, with the capacity. -/
theorem placedAt_vec_exact {ss : List CellSpec} {n : Nat} {addrs : List Int} {τ : Ty} {al : Nat} (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (h0 : 0 < τ.sizeN)
    {f : List (ThinPointer BasicProvenance) → Val BasicMemory} {lo : Nat} {ps : List PPart} (hne : ps ≠ [])
    (hsz : τ.sizeN * ps.length ≤ I64_MAX) (hτ : ∀ p ∈ ps, p.τ = τ)
    (ha : AddrsOk ss addrs) (hc : ss[lo]? = some (.any .Heap (.Array τ ps.length) f))
    (hf : f (cellPtrs n addrs) = .Tuple (ps.map (·.w))) (h : PlacedL ss n addrs ps (lo + 1)) :
    PlacedAt ss n addrs vecTy (vecVal ((cellPtrs n addrs).getD lo default) ps.length ps.length) lo (1 + PPart.total ps)
      (fun A ids bs => Rep.vec τ.sizeN al evalR A (ps.map (·.r)) ids bs ∧ Exact ps.length bs) := by
  obtain ⟨bs, h1, h2, h3, h4⟩ := placedAt_vec hsa h0 hne hsz hτ ha hc hf h
  have hsa' := sizeAlign_array hsa ps.length
  have hP := placedAt_array (szd_of hsa) hτ h
  rw [← hf] at hP
  obtain ⟨a, -, hpt, ha0, -, hlt, hbl, -, -⟩ := cell_facts ha hc hsa' hP
  rw [(sizeN_array τ _).2] at hlt
  have hlt' : a < U64_MOD := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hlt
  have hle : ps.length ≤ τ.sizeN * ps.length := Nat.le_mul_of_pos_left _ h0
  have he := encode_vecVal (encode_ptr_bytes (k := n + lo) (Int.le_of_lt ha0) hlt') rfl (show (0 : Int) ≤ ps.length by omega) (show (ps.length : Int) < U64_MOD by omega)
    (show (0 : Int) ≤ ps.length by omega) (show (ps.length : Int) < U64_MOD by omega)
  rw [← hpt] at he
  have hb : bs = _ := Except.ok.inj (h1.symm.trans he)
  exact ⟨bs, h1, h2, h3, fun A hA => let ⟨ids, hi, hn⟩ := h4 A hA; ⟨ids, ⟨hi, _, rfl, hb⟩, hn⟩⟩

/-- `good_vec`, with the capacity, for a `Vec` that is not empty. -/
theorem good_vec_exact {τ : Ty} {al : Nat} (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (h0 : 0 < τ.sizeN)
    {js : List It} (hne : js ≠ []) (hsz : τ.sizeN * js.length ≤ I64_MAX) (hτ : ∀ i ∈ js, i.τ = τ) (h : ∀ i ∈ js, i.Good) :
    (Pl.vec τ al js).Good vecTy (fun A ids bs => Rep.vec τ.sizeN al evalR A (js.map (·.r)) ids bs ∧ Exact js.length bs) := by
  unfold Pl.vec
  rw [if_neg (by simpa using hne)]
  have hsN := (sizeN_array τ js.length).2
  refine good_celled (good_array (szd_of hsa) hτ h) (sizeAlign_array hsa _) (by rw [hsN]; omega)
    (fun N => plain_vecPV (plain_ptr N 0) _ _) fun ss₀ N hH n addrs ha => ?_
  obtain ⟨h1, h2⟩ := celled_holds hH
  have hq : ∀ p ∈ It.parts (cellPtrs n addrs) js (N + 1), p.τ = τ := by
    intro p hp
    have : p.τ ∈ js.map (·.τ) := by rw [← It.parts_τ (ps := cellPtrs n addrs) js (N + 1)]; exact List.mem_map_of_mem hp
    obtain ⟨i, hi, he⟩ := List.mem_map.mp this
    rw [← he, hτ i hi]
  have hl := It.length_parts (ps := cellPtrs n addrs) js (N + 1)
  have := placedAt_vec_exact (ps := It.parts (cellPtrs n addrs) js (N + 1)) (f := fun ps => ((Pl.tup js).pv (N + 1)).toValue ps [] []) hsa h0
    (by intro h; rw [h] at hl; exact hne (List.length_eq_zero_iff.mp hl.symm)) (by rw [hl]; exact hsz) hq ha (by rw [hl]; exact h1)
    (by simp only [Pl.tup, PV.toValue, It.parts_w]) (It.placedL h ss₀ _ h2 n addrs ha)
  rw [hl, It.parts_total, It.parts_r] at this
  simpa only [vecPV, vecVal, PV.toValue, PV.toValueL, thinAt_zero, ThinPointer.widen, Pl.tup] using this

/-! ## The entry function -/

minirust_types types from "types.json"

noncomputable def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions

abbrev u64T : Ty := .Int ⟨.Unsigned, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev vecR (xs : List Int) : RepV := fun A => Rep.vec 8 8 intR A xs
abbrev V : String := "std::vec::Vec<i64>"
abbrev B : String := "translation::RingBuffer<i64>"
abbrev bufL : Layout := .struct "RingBuffer<i64>" [("capacity", .int .usize), ("view", .vec (.int .i64))]
abbrev bufHead : TupleHeadLayout := ⟨32, 8, none⟩
abbrev retHead : TupleHeadLayout := ⟨40, 8, none⟩
abbrev bufTy : Ty := .Tuple [(24, u64T), (0, vecTy)] bufHead none
abbrev retTy : Ty := .Tuple [(0, i64T), (8, bufTy)] retHead none
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, bufTy)]
abbrev fe : Function := Deq.translation_dequeue program.Deq_names

def vt : VecTable types V := vec_table
def ve : VecEnc vt := vec_enc

abbrev toV (xs : List Int) : VG.Val := .seq (xs.map .int)
abbrev pl (xs : List Int) : Pl := Pl.vec i64T 8 ((EE.of .int intR (fun i => Pl.leaf (.int i)) xs).map (EE.it i64T))

/-- `RingBuffer { capacity, view }`, the layout of the `Vec` given. -/
def fields (c : Int) (xs : List Int) (r : RepV) : List FE :=
  [⟨⟨"capacity", .int .usize, "capacity", "usize", 24, u64T, fun A => Rep.int ⟨.Unsigned, 8⟩ A c, .int c⟩, Pl.leaf (.int c)⟩,
   ⟨⟨"view", .vec (.int .i64), "view", V, 0, vecTy, r, toV xs⟩, pl xs⟩]

/-- A `RingBuffer`'s bytes. -/
def bufR (c : Int) (xs : List Int) (r : RepV) : RepV := structR ((fields c xs r).map FE.toFD) bufHead

/-- A `Vec` whose capacity is its length. -/
def vecX (xs : List Int) : RepV := fun A ids bs => Rep.vec 8 8 intR A xs ids bs ∧ Exact xs.length bs

theorem encs_vecX {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ I64_MAX) (hne : xs ≠ []) :
    Encs types 0 none (.vec (.int .i64)) V vecTy (vecX xs) (toV xs) (pl xs) := by
  have h0 : Encs types 0 none (.vec (.int .i64)) V vecTy (vecR xs) (toV xs) (pl xs) :=
    encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) hs fun i hi => encs_int (h i hi)
  refine ⟨?_, h0.run⟩
  have hg := good_vec_exact (τ := i64T) (al := 8) rfl (by decide) (js := (EE.of .int intR (fun i => Pl.leaf (.int i)) xs).map (EE.it i64T))
    (by simpa using hne) (by simp; exact hs) (by simp [EE.it]) (by
      intro i hi
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact (encs_int (types := types) (o := none) (ty := "i64") (h x hx)).good)
  refine hg.congr fun A ids bs hA => ?_
  have e : ((EE.of .int intR (fun i => Pl.leaf (.int i)) xs).map (EE.it i64T)).map (·.r) = xs.map fun x A => intR A x := by
    rw [List.map_map, List.map_map]; rfl
  rw [e] at hA
  exact ⟨vec_evalR.mp hA.1, by simpa using hA.2⟩

theorem encs {c : Int} {xs : List Int} (hc : IntTy.usize.Fits c) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ I64_MAX) (hne : xs ≠ []) :
    Encs types 0 none bufL B bufTy (bufR c xs (vecX xs)) (.tuple [.int c, toV xs]) (Pl.fields (fields c xs (vecX xs))) := by
  refine encs_struct (n := 0) (gs := fields c xs (vecX xs)) (head := bufHead) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) ?_
  intro g hg
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact encs_int hc
  · exact encs_vecX h hs hne

theorem decs_buf (c : Int) (xs : List Int) : Decs types 2 none bufL B bufTy (bufR c xs (vecR xs)) (.tuple [.int c, toV xs]) := by
  refine decs_struct (gs := (fields c xs (vecR xs)).map FE.toFD) (head := bufHead) (by decide +kernel) rfl rfl (by shape [fields]) ?_
  intro g hg
  simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact decs_int .usize _ (ty := "usize") (by decide +kernel)
  · exact decs_vec (n := 1) (ty := V) (r := intR) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
      fun i _ => decs_int .i64 i (ty := "i64") (by decide +kernel)

/-- The result `(v, RingBuffer { capacity, view })`. -/
def retF (v c : Int) (xs : List Int) : List FD :=
  [⟨"", .int .i64, "0", "i64", 0, i64T, fun A => intR A v, .int v⟩,
   ⟨"", bufL, "1", B, 8, bufTy, bufR c xs (vecR xs), .tuple [.int c, toV xs]⟩]

def retR (v c : Int) (xs : List Int) : RepV := structR (retF v c xs) retHead

theorem decs (v c : Int) (xs : List Int) :
    Decs types 3 none binding.ret "(i64, translation::RingBuffer<i64>)" retTy (retR v c xs) (.tuple [.int v, .tuple [.int c, toV xs]]) := by
  refine decs_tuple (n := 2) (gs := retF v c xs) (head := retHead) (by decide +kernel) rfl rfl ?_
  intro g hg
  simp only [retF, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide)
  · exact decs_buf c xs

theorem good_ret (v c : Int) (xs : List Int) : GoodV (retR v c xs) := by
  refine .struct ?_
  simp only [retF, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FD.fv]
  refine ⟨intRep_good _, .struct ?_⟩
  simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, FD.fv]
  exact ⟨intRep_good _, .of_good (Rep.vec_good (Rep.pure_good _)) xs⟩

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry fe retTy lts := by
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

theorem sizeAlign_buf : sizeAlign bufTy = .ok (bufTy.sizeN, 8) := rfl
theorem sizeAlign_ret : sizeAlign retTy = .ok (retTy.sizeN, 8) := rfl

/-- The argument as the adapter places it. -/
abbrev es (rb : RingBuffer Int) (hc : IntTy.usize.Fits rb.capacity) (h : ∀ i ∈ rb.view, IntTy.i64.Fits i) (hs : 8 * rb.view.length ≤ I64_MAX)
    (hne : rb.view ≠ []) : List SliceSpec :=
  [.obj (valueArg (.tuple [.int rb.capacity, toV rb.view]) (Pl.fields (fields rb.capacity rb.view (vecX rb.view))) (encs hc h hs hne).good)]

theorem setup {rb : RingBuffer Int} (hc : IntTy.usize.Fits rb.capacity) (h : ∀ i ∈ rb.view, IntTy.i64.Fits i) (hs : 8 * rb.view.length ≤ I64_MAX)
    (hne : rb.view ≠ []) : ∃ info, SharedSetup impl rb (es rb hc h hs hne) fe retTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk sizeAlign_buf) .nil, ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro n p v e t hp hv he ht
    match n with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact valueArg_matches rfl rfl (by decide) (encs hc h hs hne)
    | n + 1 => simp [es] at he
  · simp only [es, List.mem_singleton, forall_eq]
    exact ownedArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rfl

/-- What the call leaves: the head `v` and the ring of `tl`, whose buffer is an allocation that the call made; every other one is dead. -/
def Post (v c : Int) (tl : List Int) (ps : List (ThinPointer BasicProvenance)) (w : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ retTy.encode w = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ retR v c tl A ids bs ∧ ∀ (j : Nat) (al : Allocation), junk[j]? = some al → al.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {rb : RingBuffer Int} (hc : IntTy.usize.Fits rb.capacity) (h : ∀ i ∈ rb.view, IntTy.i64.Fits i) (hs : 8 * rb.view.length ≤ I64_MAX)
    (hne : rb.view ≠ []) (v : Int) (tl : List Int) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe retTy lts (sliceImage (es rb hc h hs hne)) (Post v rb.capacity tl))
    (hok : ok (.tuple [.int v, .tuple [.int rb.capacity, toV tl]]) [.tuple [.int rb.capacity, toV rb.view]]) : impl.Total rb ok := by
  obtain ⟨_, hS⟩ := setup hc h hs hne
  refine total_of_summary_owned impl rb ok hS sizeAlign_ret (n := 3) (by decide +kernel) (hsum.mono ?_)
  rintro ps w cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (VG.Val.tuple [.int v, .tuple [.int rb.capacity, toV tl]]).hasTy .unit Problems.AV0055.problem.sig.ret = true :=
    VG.Abstract.toVal_hasTy (α := Int × RingBuffer Int) (v, ⟨rb.capacity, tl⟩)
  refine ⟨_, retR v rb.capacity tl, fun _ => .unit, ids, decs v rb.capacity tl, hnd, result_of_rep hA he hids (good_ret _ _ _) hrep, hty,
    ⟨fun _ => [], ⟨fun h => absurd h Bool.false_ne_true, trivial⟩, fun j al hal => ?_⟩, hok⟩
  rcases hj j al hal with h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)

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

theorem encode_u64 {n : Nat} (h : n < U64_MOD) : u64T.encode (P := BasicProvenance) (.Int n) = .ok (u64Bytes n).toList := by
  simpa only [Ty.encode] using encodeInt_u64 (x := n) (by omega) (by omega)

theorem u64_inj {a b : Nat} (ha : a < U64_MOD) (hb : b < U64_MOD) (h : (u64Bytes a).toList = (u64Bytes b).toList) : a = b := by
  have h1 := (decodeInt_of_encode (encodeInt_u64 (x := a) (by omega) (by omega)) (by decide)).1
  have h2 := (decodeInt_of_encode (encodeInt_u64 (x := b) (by omega) (by omega)) (by decide)).1
  rw [h, h2] at h1
  injection h1 with h1; injection h1 with h1; injection h1 with h1
  omega

/-- Two fields that fill a value: its bytes. -/
theorem encode_pair {o1 o2 : Nat} {t1 t2 : Ty} {hd : TupleHeadLayout} {v1 v2 : Val BasicMemory} {b1 b2 : Bytes} (h1 : t1.encode v1 = .ok b1) (h2 : t2.encode v2 = .ok b2)
    (l1 : b1.length = t1.sizeN) (l2 : b2.length = t2.sizeN) (f1 : o1 + t1.sizeN ≤ hd.head_size_and_align.1) (f2 : o2 + t2.sizeN ≤ hd.head_size_and_align.1)
    (hd' : ([(o1, t1), (o2, t2)] : List (Offset × Ty)).Pairwise Disj) :
    ∃ bs : Bytes, (Ty.Tuple [(o1, t1), (o2, t2)] hd none).encode (.Tuple [v1, v2]) = .ok bs ∧ bs.length = hd.head_size_and_align.1 ∧
      (bs.drop o1).take t1.sizeN = b1 ∧ (bs.drop o2).take t2.sizeN = b2 := by
  obtain ⟨bs, he, hl, hall⟩ := encode_tuple_ok [(o1, t1), (o2, t2)] hd [v1, v2] rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨f1, _, h1, l1⟩, f2, _, h2, l2⟩) hd'
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, h1, h2, Except.ok.injEq,
    exists_eq_left', subsliceWithLength] at hall
  exact ⟨bs, he, hl, hall.1, hall.2⟩

/-- The result as a value, and its bytes. -/
theorem encode_ret {v : Int} (hv : I64 v) {c n : Nat} (hc : c < U64_MOD) (hn : n < U64_MOD) {p : ThinPointer BasicProvenance} {pb : Bytes}
    (hp : encode_ptr p = .ok pb) (hpl : pb.length = 8) :
    ∃ w, retTy.encode w = .ok (i64Bytes v ++ (vecHdr n pb n ++ (u64Bytes c).toList)) := by
  have hV := encode_vecVal hp hpl (cap := n) (n := n) (by omega) (by omega) (by omega) (by omega)
  have lV : (vecHdr n pb n).length = 24 := by rw [vecHdr_length, hpl]
  obtain ⟨b1, e1, l1, a1, a2⟩ := encode_pair (o1 := 24) (o2 := 0) (hd := bufHead) (encode_u64 hc) hV (u64Bytes_toList_length _) lV (by decide) (by decide) (by decide)
  have hb1 : b1 = vecHdr n pb n ++ (u64Bytes c).toList := by
    rw [← List.take_append_drop 24 b1]
    exact congrArg₂ (· ++ ·) (by rw [List.drop_zero] at a2; exact a2) (by rw [← a1]; exact (List.take_of_length_le (by rw [List.length_drop, l1]; decide)).symm)
  have l1' : b1.length = 32 := l1
  have hI : i64T.encode (P := BasicProvenance) (.Int v) = .ok (i64Bytes v) := by simpa only [Ty.encode] using encodeInt_i64 hv
  obtain ⟨b2, e2, l2, a3, a4⟩ := encode_pair (o1 := 0) (o2 := 8) (hd := retHead) hI e1 (i64Bytes_length _) l1' (by decide) (by decide) (by decide)
  refine ⟨_, e2.trans (congrArg _ ?_)⟩
  rw [← hb1, ← List.take_append_drop 8 b2]
  exact congrArg₂ (· ++ ·) (by rw [List.drop_zero] at a3; exact a3) (by rw [← a4]; exact (List.take_of_length_le (by rw [List.length_drop, l2]; decide)).symm)

/-- The result's bytes are the ring's layout. -/
theorem ret_rep {v : Int} (hv : I64 v) {c : Nat} (hc : c < U64_MOD) {tl : List Int} (htl : ∀ y ∈ tl, I64 y) {A : List Allocation} {p : Option (Nat × Int)}
    (hB : VecBuf 8 8 A tl.length p (i64Data tl)) :
    retR v c tl A (p.map (·.1)).toList (i64Bytes v ++ (vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes c).toList)) := by
  have lV : (vecHdr tl.length (vecPtr 8 p) tl.length).length = 24 := by rw [vecHdr_length, vecPtr_length]
  have li := i64Bytes_length v
  have lu := u64Bytes_toList_length c
  refine ⟨by simp only [List.length_append, li, lV, lu]; rfl, [], _, rfl, ?_, (p.map (·.1)).toList, [], (List.append_nil _).symm, ?_, rfl⟩
  · show intR A v [] (((i64Bytes v ++ (vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes c).toList)).drop 0).take 8)
    rw [List.drop_zero, List.take_left' li]
    exact Rep.int_i64 hv
  · show bufR c tl (vecR tl) A _ (((i64Bytes v ++ (vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes c).toList)).drop 8).take 32)
    rw [List.drop_left' li, List.take_of_length_le (by simp only [List.length_append, lV, lu]; decide)]
    refine ⟨by simp only [List.length_append, lV, lu]; rfl, [], _, rfl, ?_, (p.map (·.1)).toList, [], (List.append_nil _).symm, ?_, rfl⟩
    · show Rep.int ⟨.Unsigned, 8⟩ A (c : Int) [] (((vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes c).toList).drop 24).take 8)
      rw [List.drop_left' lV, List.take_of_length_le (by rw [lu])]
      exact ⟨rfl, encodeInt_u64 (by omega) (by omega)⟩
    · show Rep.vec 8 8 intR A tl _ (((vecHdr tl.length (vecPtr 8 p) tl.length ++ (u64Bytes c).toList).drop 0).take 24)
      rw [List.drop_zero, List.take_left' lV]
      refine Rep.vec_iff.mpr ⟨tl.length, p, i64Data tl, [], Nat.le_refl _, hB, rfl, by simp, ?_⟩
      rw [List.take_of_length_le (by rw [i64Data_length])]
      exact Rep.seq_i64 htl

/-- What the ring's bytes say: the capacity, and a `Vec` as long as its buffer. -/
theorem buf_inv {c : Nat} (hc : c < U64_MOD) {xs : List Int} (hne : 0 < xs.length) {A : List Allocation} {ids : List Nat} {bs : Bytes}
    (h : bufR c xs (vecX xs) A ids bs) :
    ∃ (kb : Nat) (ab : Int), bs = vecHdr xs.length (ptrBytes kb ab) xs.length ++ (u64Bytes c).toList ∧ ids = [kb] ∧ (∀ x ∈ xs, I64 x) ∧
      VecBuf 8 8 A xs.length (some (kb, ab)) (i64Data xs) := by
  obtain ⟨hl, i1, i2, rfl, h1, i3, i4, rfl, h2, rfl⟩ := h
  have h1' : Rep.int ⟨.Unsigned, 8⟩ A (c : Int) i1 ((bs.drop 24).take 8) := h1
  have h2' : Rep.vec 8 8 intR A xs i3 ((bs.drop 0).take 24) ∧ Exact xs.length ((bs.drop 0).take 24) := h2
  have hl' : bs.length = 32 := hl
  obtain ⟨rfl, hb⟩ := h1'
  have hb' : (u64Bytes c).toList = (bs.drop 24).take 8 := Except.ok.inj ((encodeInt_u64 (x := c) (by omega) (by omega)).symm.trans hb)
  rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at hb'
  rw [List.drop_zero] at h2'
  obtain ⟨hv, pb, hpb, he⟩ := h2'
  obtain ⟨cap, p, d, ids', hcap, hB, hbs, rfl, hsq⟩ := Rep.vec_iff.mp hv
  obtain ⟨hxs, rfl, hd⟩ := Rep.seq_i64_inv hsq
  cases p with
  | none => have := hB.1; omega
  | some q =>
  obtain ⟨kb, ab⟩ := q
  have hB1 := hB.2.1
  have e8 := congrArg (List.take 8) (hbs.symm.trans he)
  simp only [vecHdr, List.append_assoc] at e8
  rw [List.take_left' (u64Bytes_toList_length _), List.take_left' (u64Bytes_toList_length _)] at e8
  obtain rfl : cap = xs.length := u64_inj (by omega) (by omega) e8
  have hd' : d = i64Data xs := by rw [← hd]; exact (List.take_of_length_le (by rw [hB.length])).symm
  subst hd'
  refine ⟨kb, ab, ?_, by simp, hxs, hB⟩
  rw [hb', show vecHdr (xs.length : Int) (ptrBytes kb ab) xs.length = bs.take 24 from hbs.symm, List.take_append_drop]

/-- **The entry function on the argument's image.** -/
theorem entry {c : Nat} {v : Int} {tl : List Int} (hc : IntTy.usize.Fits (RingBuffer.mk c (v :: tl)).capacity) (h : ∀ i ∈ (RingBuffer.mk c (v :: tl)).view, IntTy.i64.Fits i)
    (hs : 8 * (RingBuffer.mk c (v :: tl)).view.length ≤ I64_MAX) (hne : (RingBuffer.mk c (v :: tl)).view ≠ [])
    (hle : (v :: tl).length ≤ c) (hM : 8 * c ≤ I64_MAX) (hmb : (v :: tl).length ≤ 140737488355328) :
    EntrySummaryH program fe retTy lts (sliceImage (es ⟨c, v :: tl⟩ hc h hs hne)) (Post v c tl) := by
  obtain ⟨_, hS⟩ := setup hc h hs hne
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn _ hcells hA hAl hret h0 hxl
  obtain ⟨x1, rfl, f1⟩ : ∃ x1, xl = [x1] ∧ Init.AddrFit 32 8 x1 := by
    rcases hxl with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es ⟨c, v :: tl⟩ hc h hs hne)).cells.length := hcells.length_eq.symm
  obtain ⟨w, bs, ids, k1, k2, k3, k4⟩ := owned_at (j := 0) hP rfl
  obtain ⟨kb, ab, rfl, rfl, hxs, hB⟩ := buf_inv (c := c) (xs := v :: tl) (by omega) (by simp) k3
  have hN0 : specN (es ⟨c, v :: tl⟩ hc h hs hne) 0 = 0 := rfl
  rw [hN0] at k4
  have rk := k4.2 kb (by simp)
  have lk := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  have hargs : (sliceImage (es ⟨c, v :: tl⟩ hc h hs hne)).args (cellPtrs pre.length addrs) = [w] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es ⟨c, v :: tl⟩ hc h hs hne)).args (cellPtrs pre.length addrs) = [v0] := ⟨_, rfl⟩
    rw [hv] at k1 ⊢
    rw [show v0 = _ from Option.some.inj k1]
  rw [hargs]
  have hm : argLocals lts [x1] [w] =
      [⟨(vecHdr (v :: tl).length (ptrBytes kb ab) (v :: tl).length ++ (u64Bytes c).toList).toArray, x1, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, k2]; rfl
  rw [hm]
  obtain ⟨n, rfl⟩ : ∃ n, c = (v :: tl).length + n := ⟨c - (v :: tl).length, by omega⟩
  have hbody := program.Deq_body
  have hsum := dequeue_summary o program gp fp vp program.Deq_names hbody (Deq.ptrs_of_fns hbody hfn) program.Clo_names (collectFns hfn)
    program.DropSliceNop_names program.DropSliceNop_body (DropSliceNop.ptrs_of_fns program.DropSliceNop_body hfn) rfl (cloneZero o gp vp hfn) v tl n hxs hM hmb
    (A ++ [⟨Array.replicate 40 .Uninit, raddr, 8, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 acc cf callers nb ub ch out kb ab
    (by simp) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (hB.append _) (by omega)
  rw [← Int.natCast_add] at hsum
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨p, junk, acc', ch', E, hE, hj, hpk, hBE, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = A.set kb ⟨(i64Data (v :: tl)).toArray, ab, 8, .Heap, false, ()⟩ := ⟨_, rfl⟩
  have hPl : P.length = A.length := by rw [hPd, List.length_set]
  have hset : ∀ X : Allocation, (vecFree (A ++ [(⟨Array.replicate 40 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]) 8 (some (kb, ab)) (i64Data (v :: tl))).set A.length X = P ++ [X] := fun X => by
    simp only [vecFree]
    rw [List.set_append_left _ _ lk, ← hPd, ← hPl, List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset] at hE
  have hl1 : (A ++ [(⟨Array.replicate 40 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).length = A.length + 1 := by simp
  rw [hl1] at hj hpk
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  have hIn : ∀ X : Allocation, (After.mk (cellPtrs pre.length addrs) (P.drop pre.length) (A.length + 1) junk).In (P ++ [X] ++ junk) := by
    intro X
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  have hv : I64 v := hxs v List.mem_cons_self
  have htl : ∀ y ∈ tl, I64 y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  have hcn : tl.length + 1 + n = (v :: tl).length + n := by simp
  have hlc : (v :: tl).length + n < U64_MOD := by omega
  have hlt : tl.length < (v :: tl).length := by simp
  rw [hcn] at hE
  obtain ⟨tp, htp⟩ : ∃ tp : ThinPointer BasicProvenance, encode_ptr tp = .ok (vecPtr 8 p) := by
    cases p with
    | none => exact ⟨_, encode_ptr_none (a := 8) (by decide) (by decide)⟩
    | some q =>
      obtain ⟨k, a⟩ := q
      have hL := hBE.2.2.2.1
      exact ⟨_, encode_ptr_bytes (k := k) (a := a) (Int.le_of_lt hL.2.1) (by have := hL.2.2; omega)⟩
  obtain ⟨w', hw'⟩ := encode_ret hv hlc (n := tl.length) (by omega) htp (vecPtr_length _ _)
  refine ⟨w', _, P, junk, acc', out, ch', hPl, fun i hi => by rw [hPd, List.getElem?_set_ne (by omega)],
    ⟨E, (p.map (·.1)).toList, _, hE ▸ hIn _, hw', ?_, ?_, ret_rep hv hlc htl hBE, ?_⟩, hw', ?_⟩
  · cases p <;> simp
  · intro k hk
    cases p with
    | none => simp at hk
    | some q =>
      obtain ⟨k', a⟩ := q
      obtain rfl : k = k' := by simpa using hk
      have := hpk k a rfl
      exact .inr ⟨k - (A.length + 1), by simp only; omega⟩
  · intro j al hal
    rcases hj j al hal with h1 | ⟨an, h1⟩
    · exact .inl h1
    · exact .inr (by rw [h1]; simp)
  · rw [hE, List.append_assoc]; rfl

/-! ## The theorem -/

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

theorem weightL_ints (xs : List Int) : VG.Rust.Val.weightL (xs.map .int) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have : VG.Rust.Val.weight (.int x) = 1 := by simp [VG.Rust.Val.weight]
    rw [List.map_cons, VG.Rust.Val.weightL, ih, this, List.length_cons]; omega

theorem admits_all : ∀ xs : List Int, Layout.admitsAll { shapes := false } none (.int .i64) (xs.map .int) = true → ∀ i ∈ xs, IntTy.i64.Fits i
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, Layout.admitsAll, Layout.admits, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨h.1, admits_all xs h.2⟩

/-- **AV-0055**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨c, view⟩ hpre hadm
  have hpre' : dequeue_precond (RingBuffer.mk c view) := hpre
  obtain ⟨⟨hc0, hle⟩, hpos⟩ := id hpre'
  have hle' : view.length ≤ c := hle
  have hpos' : 0 < view.length := hpos
  have hcap : c * 8 ≤ 2 ^ 63 - 1 := hadm.2 _ (List.mem_singleton_self _)
  have hw : VG.Rust.Val.weightL (problem.args.toVals ⟨c, view⟩) ≤ 2 ^ 47 := hadm.1 _ (List.mem_append_left _ (List.mem_append_right _ (by
    have : (impl.binding.binding.params.any fun p => !p.isScalarSlice && p.layout.holdsVec) = true := by decide
    simp only [this, ite_true]; exact List.mem_singleton_self _)))
  have hw' : VG.Rust.Val.weightL [.tuple [.int c, toV view]] ≤ 2 ^ 47 := hw
  simp only [VG.Rust.Val.weightL, VG.Rust.Val.weight, weightL_ints] at hw'
  have ha : Layout.admits { shapes := false } none bufL (.tuple [.int c, toV view]) = true := admits_param impl ⟨c, view⟩ hadm (k := 0) rfl rfl rfl rfl
  have hx : ∀ i ∈ view, IntTy.i64.Fits i := by
    simp only [Layout.admits, List.map_cons, List.map_nil, Layout.admitsList, Bool.and_eq_true] at ha
    exact admits_all view ha.2.1
  obtain ⟨v, tl, rfl⟩ : ∃ v tl, view = v :: tl := by
    cases view with
    | nil => simp at hpos'
    | cons v tl => exact ⟨v, tl, rfl⟩
  have hcf : IntTy.usize.Fits (c : Int) := by
    simp only [IntTy.Fits, IntTy.range]; omega
  have hs8 : 8 * (v :: tl).length ≤ I64_MAX := by omega
  have hmb : (v :: tl).length ≤ 140737488355328 := by omega
  refine total (rb := ⟨c, v :: tl⟩) hcf hx hs8 (List.cons_ne_nil _ _) v tl _ (entry hcf hx hs8 (List.cons_ne_nil _ _) hle' (by omega) hmb)
    ⟨(v, ⟨c, tl⟩), ⟨c, v :: tl⟩, VG.Abstract.ofVal_toVal (α := Int × RingBuffer Int) (v, ⟨c, tl⟩), problem.args.ofVals_toVals ⟨c, v :: tl⟩, ?_, ?_⟩
  · intro n p hn _ hobs hdel
    match n with
    | 0 => exact absurd hobs (by decide)
    | n + 1 => simp [problem] at hn
  · have : tl.length ≤ c := by simp only [List.length_cons] at hle'; omega
    exact ⟨⟨hc0, this⟩, rfl, rfl⟩

end MiniRust.VGTest.AV0055
#print axioms MiniRust.VGTest.AV0055.correct
