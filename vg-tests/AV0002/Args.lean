import Problems.AV0002.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.EntryRc
import MiniRustLean.Frontend.TypesElab
import AV0002.Program
import AV0002.Run

/-! AV-0002: the arguments as the adapter places them, and `Impl.Total` from the entry function's summary. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
open MiniRust.Entry VG.Rust Problems.AV0002 Problems.AV0002.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The arguments and the result -/

def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions
abbrev EN : String := "(usize, i64)"
abbrev RN : String := "std::vec::Vec<(usize, i64)>"
abbrev OI : String := "std::option::Option<i64>"
abbrev ON : String := "std::vec::Vec<std::option::Option<i64>>"
abbrev u64T : Ty := .Int ⟨.Unsigned, 8⟩
abbrev i64T : Ty := .Int ⟨.Signed, 8⟩

/-- An edge as its two fields. -/
abbrev edgeF (e : Nat × Int) : List FE :=
  [⟨⟨"0", .int .usize, "0", "usize", 0, u64T, fun A => Rep.int ⟨.Unsigned, 8⟩ A e.1, .int e.1⟩, Pl.leaf (.int e.1)⟩,
   ⟨⟨"1", .int .i64, "1", "i64", 8, i64T, fun A => Rep.int ⟨.Signed, 8⟩ A e.2, .int e.2⟩, Pl.leaf (.int e.2)⟩]
abbrev edgeTy : Ty := .Tuple [(0, u64T), (8, i64T)] (headL 16 8) none
abbrev edgeV (e : Nat × Int) : VG.Val := .tuple [.int e.1, .int e.2]
abbrev edgeR : Rep (Nat × Int) := fun A e => structR ((edgeF e).map FE.toFD) (headL 16 8) A
abbrev edgePl (e : Nat × Int) : Pl := Pl.fields (edgeF e)
abbrev edgeL : Layout := .tuple [.int .usize, .int .i64]

def EdgeFits (e : Nat × Int) : Prop := IntTy.usize.Fits e.1 ∧ IntTy.i64.Fits e.2

theorem encs_edge {e : Nat × Int} (h : EdgeFits e) : Encs types 0 none edgeL EN edgeTy (fun A => edgeR A e) (edgeV e) (edgePl e) := by
  refine encs_tuple (n := 0) (gs := edgeF e) (head := headL 16 8) (by decide) rfl rfl (by shape [edgeF]) ?_
  simp only [edgeF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨encs_int h.1, encs_int h.2⟩

def vt : VecTable types RN := vec_table
def ve : VecEnc vt := vec_enc
abbrev rowR : Rep (List (Nat × Int)) := Rep.vec 16 8 edgeR
abbrev rowV (es : List (Nat × Int)) : VG.Val := .seq (es.map edgeV)
abbrev rowPl (es : List (Nat × Int)) : Pl := Pl.vec edgeTy 8 ((EE.of edgeV edgeR edgePl es).map (EE.it edgeTy))

def RowFits (es : List (Nat × Int)) : Prop := (∀ e ∈ es, EdgeFits e) ∧ 16 * es.length ≤ 9223372036854775807

theorem encs_row {es : List (Nat × Int)} (h : RowFits es) : Encs types 0 none (.vec edgeL) RN vecTy (fun A => rowR A es) (rowV es) (rowPl es) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) h.2 fun e he => encs_edge (h.1 e he)

/-- The rows of the graph. -/
def rowsG (g : WeightedGraph) : List (List (Nat × Int)) := g.adj.toList.map (·.toList)

theorem toVal_g (g : WeightedGraph) : VG.Abstract.toVal g = .seq ((rowsG g).map rowV) := by
  show VG.Val.seq _ = VG.Val.seq _
  rw [rowsG, List.map_map]; rfl

/-- The pointee of the parameter `graph`. -/
abbrev sliceTy : Ty := .Ptr (.Ref .Immutable ⟨.Slice 24 8, true, .Slice [], true, true⟩)
example : (types.get? (types.args[0]!)).map (·.ty) = some sliceTy := rfl

theorem row_good {R : List (List (Nat × Int))} (h : ∀ es ∈ R, RowFits es) (hs : 24 * R.length ≤ 9223372036854775807) :
    (seqPl vecTy rowV rowR rowPl R).Good sliceTy (fun A => Rep.slice 24 8 rowR A R) :=
  seq_good (types := types) (n := 0) (l := .vec edgeL) (elem := RN) rfl rfl rfl (by decide) (by exact hs) fun es he => encs_row (h es he)

/-- The arguments as the adapter places them. -/
abbrev es (R : List (List (Nat × Int))) (s : Nat) (h : ∀ es ∈ R, RowFits es) (hs : 24 * R.length ≤ 9223372036854775807) : List SliceSpec :=
  [.obj (seqArg types 0 (.vec edgeL) RN vecTy false rowV rowR rowPl R (row_good h hs)), .scalar (.int s)]

abbrev lts : List (LocalName × Ty) := [(⟨1⟩, sliceTy), (⟨2⟩, u64T)]
abbrev fe : Function := BF.translation_bellman_ford program.BF_names

/-! ## The rows in memory -/

theorem edge_inv {A : List Allocation} {e : Nat × Int} {ids : List Nat} {bs : Bytes} (h : edgeR A e ids bs) : ids = [] ∧ bs = pairBytes e := by
  obtain ⟨hl, i₁, i₂, rfl, ⟨rfl, h1⟩, i₃, i₄, rfl, ⟨rfl, h2⟩, rfl⟩ := h
  have hl : bs.length = 16 := hl
  have b1 := encodeInt_u64_inv h1
  rw [encodeInt_u64 b1.1 b1.2] at h1
  rw [encodeInt_i64 (encodeInt_i64_inv h2)] at h2
  have e1 : (u64Bytes e.1).toList = (bs.drop 0).take 8 := Except.ok.inj h1
  have e2 : i64Bytes e.2 = (bs.drop 8).take 8 := Except.ok.inj h2
  refine ⟨rfl, ?_⟩
  rw [pairBytes, e1, e2, List.drop_zero, List.take_of_length_le (l := bs.drop 8) (by rw [List.length_drop]; omega), List.take_append_drop]

theorem edges_inv {A : List Allocation} : ∀ {es : List (Nat × Int)} {ids : List Nat} {bs : Bytes}, Rep.seq 16 edgeR A es ids bs → ids = [] ∧ bs = rowData es
  | [], _, _, h => ⟨h.1, h.2⟩
  | e :: es, _, bs, ⟨_, i₁, i₂, hids, h1, h2⟩ => by
    subst hids
    obtain ⟨rfl, hb1⟩ := edge_inv h1
    obtain ⟨rfl, hb2⟩ := edges_inv h2
    refine ⟨rfl, ?_⟩
    rw [rowData, List.flatMap_cons, ← hb1, ← rowData, ← hb2, List.take_append_drop]

theorem rows_inv {A : List Allocation} : ∀ {R : List (List (Nat × Int))} {ids : List Nat} {bs : Bytes}, Rep.seq 24 rowR A R ids bs →
    ∃ rows : List Row, rows.map Row.es = R ∧ bs = rows.flatMap Row.hdr ∧ ∀ r ∈ rows, VecBuf 16 8 A r.cap r.q (rowData r.es ++ r.sp) ∧ r.es.length ≤ r.cap
  | [], _, _, h => ⟨[], rfl, h.2, by simp⟩
  | es :: R, _, bs, ⟨_, i₁, i₂, hids, h1, h2⟩ => by
    obtain ⟨cap, p, d, ids', hc, hB, hb1, -, hsq⟩ := Rep.vec_iff.mp h1
    obtain ⟨-, hd⟩ := edges_inv hsq
    obtain ⟨rows, hr, hb2, hall⟩ := rows_inv h2
    refine ⟨⟨cap, p, es, d.drop (16 * es.length)⟩ :: rows, by rw [List.map_cons, hr], ?_, ?_⟩
    · rw [List.flatMap_cons, ← hb2, Row.hdr, ← hb1, List.take_append_drop]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨?_, hc⟩
        simp only [← hd, List.take_append_drop]
        exact hB
      · exact hall r hr

/-! ## The result -/

abbrev i64w : IntType := ⟨.Signed, 8⟩
abbrev optR : Rep (Option Int) := fun A x => optWordR i64w x A

theorem optR_good : optR.Good :=
  ⟨fun A A' x ids bs hk hr => (GoodV.optWord x).local_ A A' ids bs hk hr, fun A x ids bs hr => (GoodV.optWord x).bound A ids bs hr⟩

def resR : Option (List (Option Int)) → RepV
  | none => noneVecR
  | some xs => fun A => Rep.vec 16 8 optR A xs
def resV : Option (List (Option Int)) → VG.Val
  | none => .none
  | some xs => .some (.seq (xs.map optVal))

theorem resV_eq (r : Option (List (Option Int))) : resV r = VG.Abstract.toVal r := by
  have e : optVal = (VG.Abstract.toVal : Option Int → VG.Val) := by funext x; cases x <;> rfl
  cases r with
  | none => rfl
  | some xs => simp only [resV, e]; rfl

theorem res_good : ∀ r, GoodV (resR r)
  | none => GoodV.noneVec
  | some xs => .of_good (Rep.vec_good optR_good) xs

def vtO : VecTable types ON := vec_table

theorem decs_res : ∀ r, Decs types 2 none binding.ret types.ret optVecTy (resR r) (resV r)
  | none => (decs_optionVec_none (by decide +kernel) rfl rfl rfl).mono (by decide)
  | some xs => decs_optionVec_some (n := 1) (pf := ⟨"0", .vec (.option (.int .i64)), "0", ON, 0, vecTy, _, .seq (xs.map optVal)⟩) (by decide) (by decide +kernel) rfl rfl rfl rfl rfl rfl
    (decs_vec (n := 2) (r := optR) vtO (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
      fun x _ => decs_optWord (w := .i64) (wt := "i64") x rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl)

/-! ## The statement of the entry function -/

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry fe optVecTy lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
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

theorem scalar_u64 {i : Nat} (h : i < 18446744073709551616) : SliceSpec.LocalOk u64T (.scalar (.int i)) :=
  .inl ⟨_, _, rfl, rfl, (U64_iff_can_represent _).mp ((U64_iff _).mpr (by omega))⟩

theorem setup {g : WeightedGraph} {s : Nat} (h : ∀ es ∈ rowsG g, RowFits es) (hs : 24 * (rowsG g).length ≤ 9223372036854775807) (hi : s < (rowsG g).length) :
    ∃ info, SharedSetup impl (g, s) (es (rowsG g) s h hs) fe optVecTy lts info := by
  refine ⟨_, EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (al := 8) rfl) (.cons (scalar_u64 (by omega)) .nil), ?_, ?_, rfl, rfl, ?_⟩⟩
  · intro n p v e t hp hv he ht
    match n with
    | 0 =>
      cases hp
      obtain rfl : _ = v := Option.some.inj ((congrArg some (toVal_g g)).symm.trans hv)
      cases he; cases ht
      exact seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) fun es he => encs_row (h es he)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | n + 2 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨seqArg_fits, trivial⟩
  · show impl.binding.binding.sliceBytes [VG.Abstract.toVal g, .int s] ≤ 2 ^ 63 - 1
    rw [toVal_g]
    first
      | (show 0 * ((rowsG g).map rowV).length + (0 + 0) ≤ 2 ^ 63 - 1; omega)
      | (simp [Binding.sliceBytes]; done)
      | decide
  · rfl

/-- What the call leaves: the returned value holds `r`. -/
def Post (r : Option (List (Option Int))) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  ∃ (A : List Allocation) (ids : List Nat) (bs : Bytes), (After.mk ps cells n junk).In A ∧ optVecTy.encode v = .ok bs ∧ ids.Nodup ∧
    (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ resR r A ids bs ∧ ∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids

/-- `Impl.Total` from the entry function's summary. -/
theorem total {g : WeightedGraph} {s : Nat} (r : Option (List (Option Int))) (h : ∀ es ∈ rowsG g, RowFits es) (hs : 24 * (rowsG g).length ≤ 9223372036854775807)
    (hi : s < (rowsG g).length) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe optVecTy lts (sliceImage (es (rowsG g) s h hs)) (Post r)) (hok : ok (resV r) [.seq ((rowsG g).map rowV), .int s]) :
    impl.Total (g, s) ok := by
  obtain ⟨_, hS⟩ := setup h hs hi
  refine total_of_summary_owned impl (g, s) ok hS (al := 8) rfl (n := 2) (by simp only [depthC]; omega) (hsum.mono ?_)
  rintro ps v cells nj junk ⟨A, ids, bs, hA, he, hnd, hids, hrep, hj⟩
  have hty : (resV r).hasTy .unit Problems.AV0002.problem.sig.ret = true := by rw [resV_eq]; exact VG.Abstract.toVal_hasTy r
  refine ⟨resV r, resR r, fun _ => .unit, ids, decs_res r, hnd, result_of_rep hA he hids (res_good r) hrep, hty, ⟨fun _ => [], ?_, fun j a ha => ?_⟩, hok⟩
  · exact ⟨fun h => absurd h Bool.false_ne_true, trivial⟩
  · exact (hj j a ha).imp_right .inl

end MiniRust.VGTest.AV0002
