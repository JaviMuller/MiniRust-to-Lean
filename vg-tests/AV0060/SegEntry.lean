import AV0060.SegEnc
import AV0060.SegSpec
import MiniRustEntry.Call

/-! From `modify`'s summary to the entry function's, over the adapter's arguments. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Entry Problems.AV0060 Problems.AV0060.rust
open VG.Rust (Encs Decs Pl SliceSpec After sliceImage CellsPlaced specSS outs SharesOk Delivers ArgsOk specFinals valueArg)

theorem image_len (es : List SliceSpec) (ps : List (ThinPointer BasicProvenance)) : ((sliceImage es).contents ps).length = (sliceImage es).cells.length := by
  simp [sliceImage]

/-- The arguments' cells in the caller's allocations `A`. -/
theorem placed_image (es : List SliceSpec) (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : VG.Rust.specBytes es ≤ 2 ^ 63 - 1)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := VG.Rust.sliceImage_placed es hs hfit hbytes default [] [] [] pre [] default [] "" 0 default (.Tuple [] (headL 0 1) none) [] addrs 0 [0] ⟨0⟩ none hF
  have hal : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (image_len es _), hF.length_eq]
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h2 := h.cells c s a hc ha
  have hca : c < addrs.length := (List.getElem?_eq_some_iff.mp ha).1
  rw [← h2]
  simp only [entryMachine, soloMachine, imageCells, cellAllocs, List.append_assoc] at hal ⊢
  show _ = (pre ++ _)[_]?
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]

abbrev segArgs (T : TypeTable) (t : ST) (i x : Int) (p : Pl) (h : Encs T 0 none node nName nTy t.repN (Node.toV t.toNode) p) : List SliceSpec :=
  [.obj (valueArg (Node.toV t.toNode) p h.good), .scalar (.int i), .scalar (.int x)]

abbrev segLts : List (LocalName × Ty) := [(⟨1⟩, nTy), (⟨2⟩, i64T), (⟨3⟩, i64T)]

theorem entry_summary {prog : Program} {ns : ModF.Names} {T : TypeTable} {t : ST} {i x : Int} {p : Pl} (hT : SegTypes T)
    (hf : t.Fits) (gi : I64 i) (gx : I64 x) (henc : Encs T 0 none node nName nTy t.repN (Node.toV t.toNode) p)
    (hM : ∀ o gp fp vp pre, (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) → GlobalsAt prog gp pre → ModSpec o prog gp fp vp ns i x t)
    (ok : VG.Val → List VG.Val → Prop) (hok : ok (Node.toV (t.mod i x).toNode) [Node.toV t.toNode, .int i, .int x]) (qs : List VG.Param) :
    EntrySummaryH prog (ModF.translation_modify ns) nTy segLts (sliceImage (segArgs T t i x p henc)) fun ps v cells nj junk =>
      ∃ (rv : VG.Val) (r : RepV) (fin : Nat → VG.Val) (ids : List Nat),
        Decs T 5 none node nName nTy r rv ∧ ids.Nodup ∧
        (∀ A, After.In ⟨ps, cells, nj, junk⟩ A → (∀ k ∈ ids, k < A.length) ∧ ∀ bs, nTy.encode v = .ok bs → r A ids bs) ∧
        Delivers .returned (VG.Abstract.ty Node) rv fin (segArgs T t i x p henc).length ∧ ArgsOk qs ⟨ps, cells, nj, junk⟩ (segArgs T t i x p henc) ids fin ∧
        ok (VG.Rust.delivered .returned rv (specFinals fin (segArgs T t i x p henc) 0)) (specFinals fin (segArgs T t i x p henc) 0) := by
  have hf' : ∀ e ∈ segArgs T t i x p henc, e.Fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨VG.Rust.ownedArg_fits, trivial, trivial⟩
  have hsh := VG.Rust.sharesOk_plain (segArgs T t i x p henc) 0 (by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, SliceSpec.obj.injEq, reduceCtorEq] at hg
    subst hg; rfl)
  refine EntrySummaryH.of_call (image_len _) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub A hfn hgl hcells hA hAl hr h0 hxs
  have hP : CellsPlaced (specSS (segArgs T t i x p henc) 0) pre.length addrs A := hA ▸ placed_image _ (hsh.1 ▸ hsh.2) hf' (by show 0 + 0 ≤ _; omega) pre addrs hcells
  obtain ⟨N, w, bs, ids, hw, -, hwe, hbl, hrep, hnd, hin⟩ := VG.Rust.owned_placed hP (j := 0) rfl
  have hargs : (sliceImage (segArgs T t i x p henc)).args (cellPtrs pre.length addrs) = [w, .Int i, .Int x] := by
    have hw' : ((sliceImage (segArgs T t i x p henc)).args (cellPtrs pre.length addrs))[0]? = some w := hw
    have : (sliceImage (segArgs T t i x p henc)).args (cellPtrs pre.length addrs) =
      [VG.Rust.PV.toValue (cellPtrs pre.length addrs) _ _ (p.pv 0), .Int i, .Int x] := rfl
    rw [this] at hw' ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hw'
    rw [hw']
  rcases hxs with _ | ⟨h1, hxs⟩
  rcases hxs with _ | ⟨h2, hxs⟩
  rcases hxs with _ | ⟨h3, hxs⟩
  cases hxs
  rename_i x1 x2 x3
  have hbd : ∀ k ∈ ids, k < A.length := ST.repN_bound hrep
  have e1 : encBytes nTy w = bs := by simp only [encBytes, hwe]
  have e2 : encBytes i64T (.Int i) = i64Bytes i := by
    simp only [encBytes, i64T, Ty.encode, encodeInt_i64 gi]
  have e3 : encBytes i64T (.Int x) = i64Bytes x := by
    simp only [encBytes, i64T, Ty.encode, encodeInt_i64 gx]
  have hsum := (hM o gp fp vp pre hfn hgl).inner hrep hnd [⟨Array.replicate 40 .Uninit, raddr, 8, .Stack, true, ()⟩] (A.length + 1) A.length raddr x0 x1 x2 x3
    acc cf callers nb ub c out (by simp) (Nat.le_refl _)
    (by unfold RetSlot; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    (AddrFit.of_cell hr rfl rfl) (AddrFit.of_cell h0 rfl rfl) (AddrFit.of_cell h1 rfl rfl) (AddrFit.of_cell h2 rfl rfl) (AddrFit.of_cell h3 rfl rfl)
  rw [hargs]
  simp only [argLocals, e1, e2, e3]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨Q, J, bs', ids', acc', c', hQ, hQ', hrp, hnd', hin', hj, rfl⟩
  have hf2 := ST.mod_fits gx (i := i) hf
  have hrp1 := hrp [⟨bs'.toArray, raddr, 8, .Stack, true, ()⟩] rfl
  obtain ⟨ol, or, -, hTy⟩ := ST.repN_typed hf2 hrp1
  have hT1 := hTy _ (fun _ _ => rfl)
  refine ⟨_, bs', Q, J, acc', out, c', hQ, fun k hk => hQ' k fun hh => by have := (hin k hh).1; omega, ?_, hT1.encode, ?_⟩
  · have hq : After.In ⟨cellPtrs pre.length addrs, Q.drop pre.length, A.length + 1, J⟩ (Q ++ ([⟨bs'.toArray, raddr, 8, .Stack, true, ()⟩] ++ J)) := by
      constructor
      · intro k al hk
        have hkl := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_drop] at hkl
        have hka : k < addrs.length := by rw [← hcells.length_eq]; omega
        refine ⟨addrs[k], pre.length + k, cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem hka), ?_⟩
        rw [List.getElem?_append_left (by omega)]
        simpa using hk
      · intro j
        show (Q ++ ([_] ++ J))[A.length + 1 + j]? = J[j]?
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
        congr 1; simp; omega
    refine ⟨Node.toV (t.mod i x).toNode, (t.mod i x).repN, fun _ => .unit, ids', decN hT hf2 none, hnd',
      VG.Rust.result_of_rep hq hT1.encode (fun k hk => ?_) ⟨fun _ _ _ _ h h' => ST.repN_congr h h', fun _ _ _ h => ST.repN_bound h⟩ hrp1,
      VG.Abstract.toVal_hasTy (α := Node) (t.mod i x).toNode, ⟨fun _ => [], ⟨fun h => by simp [VG.Rust.ownedArg] at h, trivial⟩, fun j a hja => ?_⟩, hok⟩
    · rcases hin' k hk with ⟨hki, hkQ⟩ | hkQ
      · have hk1 := (hin k hki).1
        have hka : k - pre.length < addrs.length := by rw [← hcells.length_eq]; omega
        refine .inl ⟨k - pre.length, addrs[k - pre.length], by simp only [List.length_drop]; omega, ?_⟩
        have := cellPtrs_getElem? pre.length addrs _ _ (List.getElem?_eq_getElem hka)
        rw [this]
        congr 5; omega
      · exact .inr ⟨k - (A.length + 1), by simp only [List.length_cons, List.length_nil] at hkQ; show k = A.length + 1 + _; omega⟩
    · rcases hj j a hja with h | ⟨-, h⟩
      · exact .inl h.1
      · exact .inr (.inl (by simpa [hQ] using h))
  · simp only [Nat.sub_self, List.set_cons_zero, List.cons_append, List.nil_append]; rfl

end MiniRust.VGTest.AV0060
