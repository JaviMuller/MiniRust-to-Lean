import SB0002.Base
import SB0002.Clone
import SB0002.Concat
import SB0002.Delete
import SB0002.Glue
import SB0002.SplitProgram
import SB0002.Tree

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SB0002 Problems.SB0002.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The translation as the Rust adapter runs it. -/
noncomputable def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

minirust_generic_library_in program from "program.json" fn 3 is Del

abbrev RT : String := "&translation::Rope"
abbrev ptR : PointeeInfo := { layout := .Sized 48 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev refTy : Ty := .Ptr (.Ref .Immutable ptR)
theorem safeR : SafePtr (.Ref .Immutable ptR) 48 8 := MiniRust.Entry.safePtr_ref rfl rfl
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, refTy), (⟨2⟩, u64T), (⟨3⟩, u64T)]
abbrev fe : Function := Del.Rope_delete program.Del_names

theorem facts : EntryFacts program impl.prog.types.entry fe nodeTy lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel

theorem size_node : sizeAlign nodeTy = .ok (nodeTy.sizeN, 8) := rfl

/-- The arguments as the adapter places them. -/
abbrev es (x : Rope) (i n : Nat) (hx : Fits x) : List SliceSpec :=
  [.obj (refArg types 0 rope N nodeTy false (Rope.toV x) (nodePl x) (good_ref safeR size_node (by decide +kernel) (encs_node x none hx).good)),
   .scalar (.int i), .scalar (.int n)]

theorem scalar_u64 {i : Nat} (h : i < U64_MOD) : SliceSpec.LocalOk u64T (.scalar (.int i)) :=
  .inl ⟨_, _, rfl, rfl, (U64_iff_can_represent _).mp ((U64_iff _).mpr (by omega))⟩

theorem setup {x : Rope} {i n : Nat} (hx : Fits x) (hi : i < U64_MOD) (hn : n < U64_MOD) :
    ∃ info, SharedSetup impl (x, i, n) (es x i n hx) fe nodeTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin safeR))
    (.cons (scalar_u64 hi) (.cons (scalar_u64 hn) .nil)), ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (encs_node x none hx)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 2 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 3 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ownedArg_fits, trivial, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rfl

/-- What the call leaves: the result `y`, in allocations the call made, every other one dead. -/
def Post (y : Rope) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ nodeTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ nodeR y A ids bs ∧ ∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {x y : Rope} {i n : Nat} (hx : Fits x) (hi : i < U64_MOD) (hn : n < U64_MOD) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe nodeTy lts (sliceImage (es x i n hx)) (Post y))
    (hok : ok (Rope.toV y) [Rope.toV x, .int i, .int n]) : impl.Total (x, i, n) ok := by
  obtain ⟨_, hS⟩ := setup hx hi hn
  refine total_of_summary_owned impl (x, i, n) ok hS size_node (n := 3) (by show 3 ≤ 2 * depthC types; decide) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (Rope.toV y).hasTy .unit problem.sig.ret = true := VG.Abstract.toVal_hasTy (α := Rope) y
  refine ⟨Rope.toV y, nodeR y, fun _ => .unit, ids, decs_node y none, hnd, result_of_rep hA he hids (nodeR_good y) hrep, hty,
    ⟨fun _ => [], ⟨fun h => absurd h Bool.false_ne_true, trivial⟩, ?_⟩, hok⟩
  intro j a h
  simpa [specIds, es, ownedArg] using hj j a h

/-! ## The entry function -/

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

/-- `celled_placed`, with the argument's first cell, `specN es j`. -/
theorem celled_at {kind : AllocationKind} {f : Nat → PV} {ρ : Ty} {r' : RepV} {al : Nat} {h : (Pl.celled kind τ p f).Good ρ r'}
    (hg : p.Good τ r) (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (hP : CellsPlaced (specSS es 0) n₀ addrs A)
    (hj : es[j]? = some (.obj (ownedArg v (Pl.celled kind τ p f) h cell bytes obs Final))) :
    ∃ (a : Int) (bs : Bytes) (ids : List Nat),
      ((sliceImage es).args (cellPtrs n₀ addrs))[argIdx es j]? = some ((f (specN es j)).toValue (cellPtrs n₀ addrs) [] []) ∧
      (cellPtrs n₀ addrs).getD (specN es j) default = ⟨a, some (⟨n₀ + specN es j⟩, ())⟩ ∧ 0 < a ∧ a % al = 0 ∧ a + τ.sizeN < U64_MOD ∧
      A[n₀ + specN es j]? = some ⟨bs.toArray, a, al, kind, true, ()⟩ ∧ r A ids bs ∧ InR ids (n₀ + specN es j + 1) p.size := by
  obtain ⟨S, W, hN, hH⟩ := sliceImage_argN es j _ hj (cellPtrs n₀ addrs)
  obtain ⟨h1, h2⟩ := celled_holds (ss₀ := specSS es 0) (N := specN es j) (kind := kind) (τ := τ) (p := p) (f := f) hH
  obtain ⟨a, bs, hpt, h0, hal, hlt, hbl, -, hA⟩ := cell_facts (f := fun ps => (p.pv (specN es j + 1)).toValue ps [] []) hP.addrsOk h1 hsa
    (hg.placed _ _ h2 n₀ addrs hP.addrsOk)
  obtain ⟨g1, ids, g2, g3⟩ := hA A hP.here
  exact ⟨a, bs, ids, hN.trans (congrArg some ((h.plain _).val _ S W)), hpt, h0, hal, hlt, g1, g2, g3⟩
end


theorem encode_ref {m : Mutability} {pt : PointeeInfo} {n : Nat} {al : Align} (hlay : pt.layout = .Sized n al) {k : Nat} {a : Int} (h0 : 0 ≤ a)
    (h1 : a < U64_MOD) :
    (Ty.Ptr (.Ref m pt)).encode (P := BasicProvenance) (.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩) = .ok (ptrBytes k a) := by
  have e : (PtrType.Ref m pt).meta_kind = .None := by obtain ⟨_, _, _, _, _⟩ := pt; cases hlay; rfl
  simp [Ty.encode, encodePtr, PtrType.as_wide_pair, e, encode_ptr_bytes h0 h1]

theorem encode_u64 {n : Nat} (h : n < U64_MOD) : u64T.encode (P := BasicProvenance) (.Int n) = .ok (u64Bytes n).toList := by
  simpa only [Ty.encode] using encodeInt_u64 (x := n) (by omega) (by omega)

/-- The rope's bytes are a value's. -/
theorem encode_rope {A : List Allocation} {t : T} {ids : List Nat} {b : Bytes} (h : ropeR t A ids b) (hO : Ok t) :
    ∃ v, nodeTy.encode v = .ok b := by
  obtain ⟨v, hv⟩ := ropeR_typed h hO
  exact ⟨v, (hv.at (.refl A)).encode⟩

/-- **The entry function on the arguments' image**, from `delete`'s summary. -/
theorem entry (hdel : ∀ {o gp fp vp pre}, (∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt program gp pre → DelSummary o program gp fp vp program.Del_names 13)
    {x y : Rope} {i n : Nat} (hx : Fits x) (hw : (ofRope x).Wf) (hlen : (ofRope x).str.length < TWO_POW_31) (hin : i + n ≤ (ofRope x).str.length)
    (hy : ofRope y = (ofRope x).del i n) :
    EntrySummaryH program fe nodeTy lts (sliceImage (es x i n hx)) (Post y) := by
  obtain ⟨_, hS⟩ := setup (i := i) (n := n) hx (by omega) (by omega)
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xl nb ub A hfn hgl hcells hA hAl hret h0 hxl
  obtain ⟨x1, x2, x3, rfl, f1, f2, f3⟩ : ∃ x1 x2 x3, xl = [x1, x2, x3] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 ∧ Init.AddrFit 8 8 x3 := by
    rcases hxl with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h⟩⟩⟩
    cases h
    exact ⟨_, _, _, rfl, h1, h2, h3⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es x i n hx)).cells.length := hcells.length_eq.symm
  obtain ⟨ao, b, ids, g1, g2, g3, g4, g5, g6, g7, g8⟩ := celled_at (j := 0) (encs_node x none hx).good size_node hP rfl
  have hN0 : specN (es x i n hx) 0 = 0 := rfl
  rw [hN0] at g1 g2 g6 g8
  simp only [Nat.add_zero] at g2 g6 g8
  have hargs : (sliceImage (es x i n hx)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩, .Int i, .Int n] := by
    obtain ⟨v0, hv⟩ : ∃ v0, (sliceImage (es x i n hx)).args (cellPtrs pre.length addrs) = [v0, .Int i, .Int n] := ⟨_, rfl⟩
    rw [hv] at g1 ⊢
    have e0 : v0 = _ := Option.some.inj g1
    rw [e0]
    simp only [PV.toValue, g2, thinAt, Int.add_zero]
  rw [hargs]
  have hm : argLocals lts [x1, x2, x3] [.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩, .Int i, .Int n] =
      [⟨(ptrBytes pre.length ao).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩] := by
    have e1 : refTy.encode (P := BasicProvenance) (.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length ao) :=
      encode_ref rfl (Int.le_of_lt g3) (by have : ((nodeTy.sizeN : Nat) : Int) = 48 := rfl; omega)
    simp only [argLocals, encBytes, e1, encode_u64 (show i < U64_MOD by omega), encode_u64 (show n < U64_MOD by omega)]; rfl
  rw [hm]
  rw [nodeR_eq x hw (by omega)] at g7
  have hkA := (List.getElem?_eq_some_iff.mp g6).1
  have hsum := hdel (o := o) (gp := gp) (vp := vp) hfn hgl (ofRope x) i n hw hlen hin
    (A ++ [⟨Array.replicate 48 .Uninit, raddr, 8, .Stack, true, ()⟩]) pre.length ao .Stack b ids
    (by rw [List.getElem?_append_left hkA]; exact g6) ⟨g4, g3, g5⟩ (ropeR_append g7 _) (A.length + 1) A.length raddr x0 x1 x2 x3 acc cf callers nb ub ch out
    (by simp) (by omega) (by simp [RetSlot, Array.replicate]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2) (AddrFit.bounds f3)
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨bs, _, M, acc', c', rfl, hL, rfl⟩
  obtain ⟨J, rfl, -, p, hL, hH⟩ := hL.fresh
  have hset : ∀ X : Allocation, (A ++ [(⟨Array.replicate 48 .Uninit, raddr, 8, .Stack, true, ()⟩ : Allocation)]).set A.length X = A ++ [X] := fun X => by
    rw [List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset] at hL hH ⊢
  obtain ⟨p1, _, rfl, -, hR, rfl⟩ := hH
  simp only [List.append_nil] at hL
  obtain ⟨w1, w2⟩ := hw.del hin
  have hO : Ok ((ofRope x).del i n) := ⟨w1, by rw [w2, List.length_append, List.length_take, List.length_drop]; omega⟩
  obtain ⟨v, hv⟩ := encode_rope hR hO
  have hsz : A.length = pre.length + addrs.length := by rw [hla]; exact hAl
  have hIn : (After.mk (cellPtrs pre.length addrs) (A.drop pre.length) (A.length + 1) J).In
      (A ++ [⟨bs.toArray, raddr, 8, .Stack, true, ()⟩] ++ J) := by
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
  refine ⟨v, bs, A, J, acc', out, c', rfl, fun i hi => ?_, ⟨_, p1, bs, hIn, hv, hL.nodup, fun k hk => .inr ?_, ?_, fun j a hj => ?_⟩, hv, ?_⟩
  · rfl
  · obtain h | h := hL.src k hk
    · cases h
    · simp only [List.length_append, List.length_singleton] at h
      exact ⟨k - (A.length + 1), by simp only; omega⟩
  · rw [nodeR_eq y (by rw [hy]; exact hO.1) (by rw [hy]; exact hO.2), hy]; exact hR
  · by_cases ha : a.live = true
    · refine .inr (hL.live _ a ?_ (.inr (by simp only [List.length_append, List.length_singleton]; omega)) ha)
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      simpa using hj
    · exact .inl (by simpa using ha)
  · rw [List.append_assoc]; rfl

/-! ## `Impl.Correct` -/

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

theorem admits_int {o : Option Layout} {w : IntTy} {v : Int} (h : Layout.admits { shapes := false } o (.int w) (.int v) = true) : w.Fits v := by
  simp only [Layout.admits] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h


theorem admits_bytes : ∀ v : List Int, Layout.admitsAll { shapes := false } (some rope) (.int .u8) (v.map .int) = true → ∀ i ∈ v, IntTy.u8.Fits i
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, Layout.admitsAll, Bool.and_eq_true] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨admits_int h.1, admits_bytes xs h.2⟩

theorem admits_fields {l r : Option Rope} {v : List Int} {w : Nat}
    (h : Layout.admitsList { shapes := false } (some rope) [.option (.box .self), .option (.box .self), .vec (.int .u8), .int .usize]
      [Rope.optToV l, Rope.optToV r, .seq (v.map .int), .int w] = true) :
    Layout.admits { shapes := false } (some rope) (.option (.box .self)) (Rope.optToV l) = true ∧
      Layout.admits { shapes := false } (some rope) (.option (.box .self)) (Rope.optToV r) = true ∧ (∀ i ∈ v, IntTy.u8.Fits i) ∧ IntTy.usize.Fits w := by
  rw [Layout.admitsList, Layout.admitsList, Layout.admitsList, Layout.admitsList] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, h.2.1, admits_bytes v ?_, admits_int h.2.2.2.1⟩
  have := h.2.2.1
  rwa [Layout.admits] at this

/-- A value is no longer than the bytes of a well-formed rope's string. -/
theorem value_le {l r : T} {v : List Int} {w : Nat} (h : (T.node l r v w).Wf) : v.length ≤ (T.node l r v w).str.length := by
  rw [T.str]; split <;> omega

mutual
theorem fits_node : ∀ n : Rope, (ofRope n).Wf → (ofRope n).str.length < OBJECT_BYTES_SUP →
    Layout.admits { shapes := false } (some rope) .self (Rope.toV n) = true → Fits n
  | .mk l r v w, hw, hs, h => by
    rw [ofRope] at hw hs
    have hO : Ok (.node (ofOpt l) (ofOpt r) v w) := ⟨hw, hs⟩
    rw [Rope.toV] at h
    have e : Layout.admits { shapes := false } (some rope) .self (.ctor 0 [Rope.optToV l, Rope.optToV r, .seq (v.map .int), .int w]) =
      Layout.admitsList { shapes := false } (some rope) [.option (.box .self), .option (.box .self), .vec (.int .u8), .int .usize]
        [Rope.optToV l, Rope.optToV r, .seq (v.map .int), .int w] := by
      simp only [rope, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    obtain ⟨h1, h2, h3, h4⟩ := admits_fields h
    rw [Fits]
    exact ⟨fits_kid l hO.left.1 hO.left.2 h1, fits_kid r hO.right.1 hO.right.2 h2, ⟨h3, by have := value_le hw; omega⟩, h4⟩
theorem fits_kid : ∀ x : Option Rope, (ofOpt x).Wf → (ofOpt x).str.length < OBJECT_BYTES_SUP →
    Layout.admits { shapes := false } (some rope) (.option (.box .self)) (Rope.optToV x) = true → OptFits x
  | none, _, _, _ => by rw [OptFits]; trivial
  | some n, hw, hs, h => by
    rw [ofOpt] at hw hs
    rw [Rope.optToV, Layout.admits, Layout.admits] at h
    rw [OptFits]; exact fits_node n hw hs h
end

theorem fits_root (n : Rope) (hw : (ofRope n).Wf) (hs : (ofRope n).str.length < OBJECT_BYTES_SUP)
    (h : Layout.admits { shapes := false } none rope (Rope.toV n) = true) : Fits n := by
  refine fits_node n hw hs ?_
  obtain ⟨l, r, v, w⟩ := n
  have e : Layout.admits { shapes := false } none rope (Rope.toV (.mk l r v w)) =
      Layout.admits { shapes := false } (some rope) .self (Rope.toV (.mk l r v w)) := by
    simp only [Rope.toV, rope, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
  rwa [e] at h

/-- **SB-0002** from the summary of `delete`. -/
theorem correct_of (hdel : ∀ {o gp fp vp pre}, (∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt program gp pre → DelSummary o program gp fp vp program.Del_names 13) :
    impl.Correct := by
  rintro ⟨x, i, n⟩ hpre hadm
  have hpre' : delete_precond x i n := hpre
  obtain ⟨h1, h2, h3⟩ := id hpre'
  have hw := (wf_ofRope x).mpr h1
  rw [Rope.str_len_spec, ← str_ofRope] at h2 h3
  have hx : Fits x := fits_root x hw (by omega) (admits_param impl (x, i, n) hadm (k := 0) rfl rfl rfl rfl)
  obtain ⟨y, hy, hok⟩ := del_ok hpre'
  refine total hx (by omega) (by omega) _ (entry hdel hx hw (by omega) h2 hy) ⟨y, (x, i, n), VG.Abstract.ofVal_toVal _,
      problem.args.ofVals_toVals (x, i, n), ?_, hok⟩
  intro k p hk _ hobs hdel'
  match k with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | 2 => exact absurd hobs (by decide)
  | k + 3 => simp [problem] at hk



minirust_generic_library_in program from "program.json" fn 5 is Clo
minirust_generic_library_in program from "program.json" fn 20 is Len
minirust_generic_library_in program from "program.json" fn 10 is BoxNew
minirust_generic_library_in program from "program.json" fn 11 is VecClone1

/-- The empty global behind `Box::new`'s layout. -/
theorem boxGlobal {gp : Map GlobalName (ThinPointer BasicProvenance)} {pre : List Allocation} (hgl : GlobalsAt program gp pre) :
    ∃ (ag : Int) (kg : Nat), List.lookup program.BoxNew_names.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < U64_MOD := by
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ program.globals, y.1 = program.BoxNew_names.BoxNewUninit.g0 := by decide
  obtain ⟨ag, kg, h1, -, h2⟩ := hgl y hy
  rw [hy'] at h1
  obtain ⟨-, h2, h3⟩ := AddrFit.bounds h2
  exact ⟨ag, kg, h1, h2, by omega⟩

/-- **`concat` in the translation.** -/
theorem concats_program {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {pre : List Allocation} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
    (hgl : GlobalsAt program gp pre) (a b : T) (ha : Ok a) (hb : Ok b) : Concats o program gp fp vp program.Cat_names a b :=
  concats { bL := program.Len_body, pL := Len.ptrs_of_fns program.Len_body hfn, eL := rfl
            bI := program.OptBoxIsNone_body, pI := OptBoxIsNone.ptrs_of_fns program.OptBoxIsNone_body hfn, eI := rfl
            bX := program.BoxNew_body, pX := BoxNew.ptrs_of_fns program.BoxNew_body hfn, eX := rfl
            bV := program.VecNew_body, pV := VecNew.ptrs_of_fns program.VecNew_body hfn, eV := rfl
            g0 := boxGlobal hgl } (ropeGlue hfn) program.Cat_body (Cat.ptrs_of_fns program.Cat_body hfn) ha hb

/-- **SB-0002.** -/
theorem correct : impl.Correct := by
  refine correct_of fun {o gp fp vp pre} hfn hgl => ?_
  exact del_summary program.Del_body (Del.ptrs_of_fns program.Del_body hfn)
    program.Clo_body (Clo.ptrs_of_fns program.Clo_body hfn) rfl
    (clones program.Clo_body (Clo.ptrs_of_fns program.Clo_body hfn)
      ⟨program.BoxNew_body, BoxNew.ptrs_of_fns program.BoxNew_body hfn, rfl, boxGlobal hgl⟩ program.VecClone1_body
      (VecClone1.ptrs_of_fns program.VecClone1_body hfn) rfl (by decide))
    program.Spl_body (Spl.ptrs_of_fns program.Spl_body hfn) rfl (splits_program hfn (concats_program hfn hgl))
    program.Cat_body (Cat.ptrs_of_fns program.Cat_body hfn) rfl (concats_program hfn hgl) (ropeGlue hfn)

end MiniRust.VGTest.SB0002
#print axioms MiniRust.VGTest.SB0002.correct
