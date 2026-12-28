import MiniRustTools.Speed.ProgramDefs
import Problems.AV0029.Problem
import Problems.AV0029.rust.Impl
import VGRustAdapterEntry
import MiniRustEntry
import MiniRustLean.Frontend.TypesElab
import MiniRustCore.Start.Program
import MiniRustTools.Speed.Engine
import AV0029.Glue

namespace MiniRust.VGTest.AV0029
open MiniRust MiniRust.Entry Problems.AV0029 Problems.AV0029.rust

minirust_program_defs program from "program.json"
minirust_types types from "types.json"

/-- The translation as the Rust adapter runs it. -/
noncomputable def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := []

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open VG
open VG.Rust (SliceSpec EntrySetup adapter ScalarParam specSS)

def specs (x : problem.Arg) : List SliceSpec :=
  [.slice .usize (x.1.map Int.ofNat) false, .slice .u64 (x.2.1.map Int.ofNat) false, .scalar (.int x.2.2)]

abbrev sliceRefTy : MiniRust.Ty := .Ptr (.Ref .Immutable ⟨.Slice 8 8, true, .Slice [], true, true⟩)
abbrev u64Ty : MiniRust.Ty := .Int ⟨.Unsigned, 8⟩
abbrev lts : List (LocalName × MiniRust.Ty) := [(⟨1⟩, sliceRefTy), (⟨2⟩, sliceRefTy), (⟨3⟩, u64Ty)]

theorem facts : EntryFacts program ⟨3⟩ program.fn_3 u64Ty lts where
  wf := program.check_wf_eq
  gs := by decide +kernel
  ng := by decide +kernel
  abiS := by
    intro f hf rty hr
    have h0 : program.functions.get? program.start = some f := hf
    rw [show program.functions.get? program.start = some program.fn_218 from rfl] at h0
    cases h0
    rw [show program.fn_218.locals.get? program.fn_218.ret = some (.Tuple [] ⟨0, 1, none⟩ none) from rfl] at hr
    cases hr
    decide +kernel
  start := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  entryFn := rfl
  ret := rfl
  args := rfl
  argTys := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  nd := by decide
  loc := by
    intro c hc
    simp only [localCells, lts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  abi := by
    intro c hc
    simp only [localCells, lts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel

theorem setup (x : problem.Arg) (hp : solve_knapsack_unbounded_precond x.1 x.2.1 x.2.2) (ha : impl.Admits x) :
    ∃ info, EntrySetup impl x (specs x) program.fn_3 u64Ty lts info := by
  obtain ⟨ws, vs, cap⟩ := x
  have hI := _root_.AV0029.Input.of_pre hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨info, hi1, hi2⟩ : ∃ info, types.get? types.ret = some info ∧ info.ty = u64Ty := ⟨_, rfl, rfl⟩
  refine ⟨info, ?_⟩
  constructor
  case facts => exact facts
  case args_len => rfl
  case tys_len => rfl
  case es_len => rfl
  case args_match =>
    intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact ⟨rfl, by simp [toVal], rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    | 1 =>
      cases hp; cases hv; cases he; cases ht
      exact ⟨rfl, by simp [toVal], rfl, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    | 2 =>
      cases hp; cases hv; cases he; cases ht
      exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 3 => simp [specs] at he
  case locals => 
    refine .cons ⟨_, _, rfl, rfl, rfl⟩ (.cons ⟨_, _, rfl, rfl, rfl⟩ (.cons ?_ .nil))
    refine .inl ⟨_, _, rfl, rfl, ?_⟩
    have hc : cap ≤ 1000 := h3
    show IntType.can_represent ⟨.Unsigned, 8⟩ (cap : Int) = true
    simp only [IntType.can_represent, Int.inBounds, decide_eq_true_eq, Bool.and_eq_true]
    have : Int.bringInBounds (cap : Int) .Unsigned 8 = cap := by
      simp only [Int.bringInBounds]
      rw [show (2 : Int) ^ Size.bits 8 = 18446744073709551616 from rfl]
      omega
    rw [this]; exact beq_self_eq_true _
  case fits =>
    intro e he
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · intro i hi
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha'
      have := h5 k hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
      show (0 : Int) ≤ Int.ofNat ws[k] ∧ Int.ofNat ws[k] ≤ 18446744073709551615
      simp only [Int.ofNat_eq_natCast]
      omega
    · intro i hi
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hi
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha'
      have := h6 k hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
      show (0 : Int) ≤ Int.ofNat vs[k] ∧ Int.ofNat vs[k] ≤ 18446744073709551615
      simp only [Int.ofNat_eq_natCast]
      omega
    · trivial
  case size =>
    exact ha.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  case delivery => rfl
  case ret_info => exact hi1
  case ret_ty => exact hi2

theorem finals_eq (x : problem.Arg) (fin : Nat → VG.Val) : VG.Rust.specFinals fin (specs x) 0 = problem.args.toVals x := by
  obtain ⟨ws, vs, cap⟩ := x
  show [VG.Val.seq ((ws.map Int.ofNat).map VG.Val.int), VG.Val.seq ((vs.map Int.ofNat).map VG.Val.int), VG.Val.int cap] =
    [VG.Val.seq (ws.map toVal), VG.Val.seq (vs.map toVal), VG.Val.int cap]
  rw [List.map_map, List.map_map]
  rfl

open MiniRust.Library

minirust_generic_library_in program from "program.json" fn 3 is AV0029.Knap as Knap
minirust_generic_library_in program from "program.json" fn 40 is DropSliceNop
minirust_generic_library_in program from "program.json" fn 26 is IsZeroInt


theorem encBytes_u64s (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x ∧ x < U64_MOD) :
    encBytes (.Array (.Int ⟨.Unsigned, 8⟩) xs.length) (.Tuple (xs.map .Int)) = _root_.AV0029.u64Data xs := by
  have h1 : List.Forall₂ (fun (w : MiniRust.Val BasicMemory) (c : Bytes) => (MiniRust.Ty.Int ⟨.Unsigned, 8⟩).encode (P := BasicProvenance) w = .ok c ∧ c.length = (MiniRust.Ty.Int ⟨.Unsigned, 8⟩).sizeN)
      (xs.map .Int) (xs.map fun x => (u64Bytes x).toList) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      refine .cons ⟨by simpa [MiniRust.Ty.encode] using encodeInt_u64 (h x (by simp)).1 (h x (by simp)).2, by rw [u64Bytes_toList_length]; rfl⟩ (ih fun y hy => h y (by simp [hy]))
  have h2 := encode_array_ok (τ := .Int ⟨.Unsigned, 8⟩) rfl h1
  rw [List.length_map] at h2
  simp only [encBytes, h2, _root_.AV0029.u64Data, List.flatMap]

theorem u64s_bound (ws : List Nat) (h : ∀ i (h : i < ws.length), ws[i] < 18446744073709551616) : ∀ x ∈ ws.map Int.ofNat, 0 ≤ x ∧ x < U64_MOD := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have := h i hi
  constructor
  · exact Int.natCast_nonneg _
  · show ((ws[i] : Nat) : Int) < _
    omega

--#eval (program.globals.map (·.1.id), program.IsZeroInt_names.g0.id)

theorem encBytes_of_ok {ty : Ty} {v : MiniRust.Val BasicMemory} {bs : Bytes} (h : ty.encode (P := BasicProvenance) v = .ok bs) : encBytes ty v = bs := by
  simp only [encBytes, h]

theorem u64_ret (r : Nat) (h : r < 288230376151711744) : u64Ty.encode (P := BasicProvenance) (.Int (r : Int)) = .ok (u64Bytes (r : Int)).toList := by
  simpa [MiniRust.Ty.encode] using encodeInt_u64 (x := (r : Int)) (by omega) (by omega)

theorem summary (x : problem.Arg) (hp : solve_knapsack_unbounded_precond x.1 x.2.1 x.2.2) (hsz : 8 * x.1.length + 8 * x.2.1.length ≤ 2 ^ 63 - 1) :
    EntrySummaryH program program.fn_3 u64Ty lts (VG.Rust.sliceImage (specs x)) fun _ v _ _ junk =>
        (∃ r : Nat, v = .Int r ∧ ∀ hp, solve_knapsack_unbounded_postcond x.1 x.2.1 x.2.2 r hp) ∧ ∀ a ∈ junk, a.live = false := by
  obtain ⟨ws, vs, cap⟩ := x
  simp only at hsz
  have hI : _root_.AV0029.Input ws vs := _root_.AV0029.Input.of_pre hp
  have hlen : ws.length = vs.length := hI.len
  have hcap : cap ≤ 1000 := hp.2.2.1
  have hw1 : ∀ i (h : i < ws.length), ws[i] ≤ 1000 := by
    intro i hi
    have := hp.2.2.2.2.1 i hi
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using this
  have hv1 : ∀ i (h : i < vs.length), vs[i] < 18446744073709551616 := by
    intro i hi
    have := hI.val i hi
    omega
  apply EntrySummaryH.of_call
  · intro ps; rfl
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub A hfn hgl hcf hA hAl hra h0 hxs
  have hAok := addrsOk_of (specSS (specs (ws, vs, cap)) 0) addrs hcf
  have hl := hAok.len
  match addrs, hl with
  | [aw, av], _ =>
  match xs, hxs with
  | [x1, x2, x3], .cons h1 (.cons h2 (.cons h3 .nil)) =>
  have f0 := hAok.fit 0 _ aw rfl rfl
  have f1 := hAok.fit 1 _ av rfl rfl
  clear hAok
  have ew : (ws.map Int.ofNat).length = ws.length := by simp
  have ev : (vs.map Int.ofNat).length = vs.length := by simp
  have f0' : LocalAddr aw 8 (_root_.AV0029.dat ws).length := AddrFit.of_cell f0
    ((cellSize_intArray _ _).trans (by have := _root_.AV0029.dat_length ws; rw [ew]; show 8 * ws.length = _; omega)) (cellAlign_intArray _ _)
  have f1' : LocalAddr av 8 (_root_.AV0029.dat vs).length := AddrFit.of_cell f1
    ((cellSize_intArray _ _).trans (by have := _root_.AV0029.dat_length vs; rw [ev]; show 8 * vs.length = _; omega)) (cellAlign_intArray _ _)
  have hA' : A = pre ++ [⟨(_root_.AV0029.dat ws).toArray, aw, 8, .Heap, true, ()⟩, ⟨(_root_.AV0029.dat vs).toArray, av, 8, .Heap, true, ()⟩] := by
    have d1 := encBytes_u64s (ws.map Int.ofNat) (u64s_bound ws fun i hi => by have := hw1 i hi; omega)
    have d2 := encBytes_u64s (vs.map Int.ofNat) (u64s_bound vs fun i hi => hv1 i hi)
    rw [hA]
    unfold _root_.AV0029.dat
    rw [← d1, ← d2]
    have a1 := cellAlign_intArray ⟨.Unsigned, 8⟩ (ws.map Int.ofNat).length
    have a2 := cellAlign_intArray ⟨.Unsigned, 8⟩ (vs.map Int.ofNat).length
    show pre ++ [Allocation.mk (encBytes _ _).toArray aw (cellAlign (.Array (.Int ⟨.Unsigned, 8⟩) ((ws.map Int.ofNat).length : Nat))) .Heap true (),
      Allocation.mk (encBytes _ _).toArray av (cellAlign (.Array (.Int ⟨.Unsigned, 8⟩) ((vs.map Int.ofNat).length : Nat))) .Heap true ()] = _
    rw [a1, a2]
    simp only [VG.Rust.PV.toValue, VG.Rust.toValueL_int]
    rfl
  have hAl' : A.length = pre.length + 2 := by rw [hA']; simp
  clear hA hAl
  have hargs : argLocals lts [x1, x2, x3] ((VG.Rust.sliceImage (specs (ws, vs, cap))).args (cellPtrs pre.length [aw, av])) =
      [⟨(ptrBytes pre.length aw ++ (u64Bytes ws.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
       ⟨(ptrBytes (pre.length + 1) av ++ (u64Bytes ws.length).toList).toArray, x2, 8, .Stack, true, ()⟩,
       ⟨u64Bytes cap, x3, 8, .Stack, true, ()⟩] := by
    have e1 : (Ty.encode (P := BasicProvenance) sliceRefTy (.Ptr ⟨⟨aw, some (⟨pre.length⟩, ())⟩, some (.ElementCount ((ws.map Int.ofNat).length : Nat))⟩)) = _ :=
      encode_slicePtr rfl (by have := f0'.2.1; omega) (by have := f0'.2.2; omega) (by rw [ew]; omega)
    have e2 : (Ty.encode (P := BasicProvenance) sliceRefTy (.Ptr ⟨⟨av, some (⟨pre.length + 1⟩, ())⟩, some (.ElementCount ((vs.map Int.ofNat).length : Nat))⟩)) = _ :=
      encode_slicePtr rfl (by have := f1'.2.1; omega) (by have := f1'.2.2; omega) (by rw [ev]; omega)
    have e3 := u64_ret cap (by omega)
    rw [ew] at e1
    rw [ev, ← hlen] at e2
    have b1 := encBytes_of_ok e1
    have b2 := encBytes_of_ok e2
    have b3 := encBytes_of_ok e3
    have ea : (VG.Rust.sliceImage (specs (ws, vs, cap))).args (cellPtrs pre.length [aw, av]) =
        [.Ptr ⟨⟨aw, some (⟨pre.length⟩, ())⟩, some (.ElementCount ((ws.map Int.ofNat).length : Nat))⟩,
         .Ptr ⟨⟨av, some (⟨pre.length + 1⟩, ())⟩, some (.ElementCount ((vs.map Int.ofNat).length : Nat))⟩, .Int (cap : Int)] := rfl
    rw [ea, ew, ev, ← hlen]
    show [Allocation.mk (encBytes sliceRefTy _).toArray x1 8 .Stack true (), Allocation.mk (encBytes sliceRefTy _).toArray x2 8 .Stack true (), Allocation.mk (encBytes u64Ty _).toArray x3 8 .Stack true ()] = _
    rw [b1, b2, b3]
  rw [hargs]
  have hg : ∃ (a : Int) (k : Nat), List.lookup program.IsZeroInt_names.g0 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < U64_MOD := by
    have hm : (program.globals.any fun x => decide (x.1 = program.IsZeroInt_names.g0)) = true := by decide +kernel
    obtain ⟨x, hx, hx1⟩ := List.any_eq_true.1 hm
    obtain ⟨a, k, h1, -, h2⟩ := hgl x hx
    have h3 := AddrFit.bounds h2
    refine ⟨a, k, ?_, h3.2.1, by have := h3.2.2; omega⟩
    rw [← of_decide_eq_true hx1]; exact h1
  have hT : TypedBytes (.Int ⟨.Unsigned, 8⟩) (.Int 0) (u64Bytes 0).toList := TypedBytes.int (encodeInt_u64 (by omega) (by decide)) (by decide)
  have hz := isZeroInt_refCall o program gp fp vp program.IsZeroInt_names .Unsigned 8 program.IsZeroInt_body (IsZeroInt.ptrs_of_fns program.IsZeroInt_body hfn) hg
    (by omega) (by omega) (by unfold ElemAlign; omega) rfl 0 (u64Bytes 0).toList (u64Bytes_toList_length _) hT
  have hs : _root_.AV0029.SliceNop o program gp fp vp program.Knap_names.DropVec.ptr_drop_in_place_103 := fun pre' p cap' m d hB h1 h2 =>
    dropSliceNop o program gp fp vp program.DropSliceNop_names (.Int ⟨.Unsigned, 8⟩) 8 8 program.DropSliceNop_body
      (DropSliceNop.ptrs_of_fns program.DropSliceNop_body hfn) rfl (by omega) rfl (by unfold ElemAlign; omega) pre' p cap' m d hB h1 h2
  refine _root_.AV0029.knap o program gp fp vp program.Knap_names program.Knap_body (_root_.AV0029.Knap.ptrs_of_fns program.Knap_body hfn) _
    (A ++ [⟨Array.replicate 8 .Uninit, raddr, 8, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 x2 x3 acc cf callers nb ub c out (by simp)
    (AddrFit.of_cell h0 rfl rfl) (AddrFit.of_cell h1 rfl rfl) (AddrFit.of_cell h2 rfl rfl) (AddrFit.of_cell h3 rfl rfl)
    pre.length (pre.length + 1) aw av hI hcap hw1 (by omega) (by rw [hA']; simp) f0' (by rw [hA']; simp) f1' hT hz hs
    ⟨Array.replicate 8 .Uninit, by simp, by simp⟩ (AddrFit.of_cell hra rfl rfl) (by omega) ?_
  intro D hD M' acc' ch hTab hkeep hlM hlive hret
  have hv := (hTab.done cap hD (by omega)).1.le hI
  refine ⟨.Int (D[cap] : Int), (u64Bytes (D[cap] : Int)).toList, M'.take A.length, M'.drop (A.length + 1), acc', out, ch, ?_, ?_, ⟨⟨D[cap], rfl, fun hp' => hTab.post hD hp'⟩, ?_⟩,
    u64_ret _ (by omega), ?_⟩
  · rw [List.length_take]; omega
  · intro i hi
    rw [List.getElem?_take_of_lt (by omega), hkeep i (by omega) (by omega), List.getElem?_append_left (by omega)]
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have h' := hlive (A.length + 1 + j) (M'.drop (A.length + 1))[j] (by rw [← List.getElem?_drop]; exact List.getElem?_eq_getElem hj)
    cases hx : (M'.drop (A.length + 1))[j].live with
    | false => rfl
    | true => have := h' hx; omega
  · have e : M' = M'.take A.length ++ (⟨u64Bytes (D[cap] : Int), raddr, 8, .Stack, true, ()⟩ :: M'.drop (A.length + 1)) := by
      have hr' : M'[A.length]'(by omega) = ⟨u64Bytes (D[cap] : Int), raddr, 8, .Stack, true, ()⟩ := by
        have := List.getElem?_eq_getElem (l := M') (i := A.length) (by omega)
        exact Option.some.inj (this.symm.trans hret)
      rw [← hr', ← List.drop_eq_getElem_cons, List.take_append_drop]
    conv_lhs => rw [e]
    rfl

/-- The translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  intro x hp ha
  obtain ⟨info, hS⟩ := setup x hp ha
  refine VG.Rust.total_of_summary_int_slices impl x _ hS.shared (by decide +kernel) .u64 rfl (by decide +kernel) ?_
  have hsz := hS.size
  refine (summary x hp ?_).mono ?_
  · obtain ⟨ws, vs, cap⟩ := x
    have e : impl.binding.binding.sliceBytes (problem.args.toVals (ws, vs, cap)) = 8 * (ws.map fun n : Nat => Val.int n).length + (8 * (vs.map fun n : Nat => Val.int n).length + (0 + 0)) := rfl
    rw [e, List.length_map, List.length_map] at hsz
    omega
  rintro ps v cells n junk ⟨⟨r, rfl, hpost⟩, hj⟩
  refine ⟨r, fun _ => .unit, rfl, ?_, VG.Rust.ArgsOk.of_dead (fids := fun _ => []) (by simp [specs, VG.Rust.MutOk]) hj _, ?_⟩
  · show Val.hasTy _ _ .nat = true
    simp [Val.hasTy]
  · rw [finals_eq]
    refine ⟨r, x, ?_, problem.args.ofVals_toVals x, ?_, hpost hp⟩
    · show (if (0 : Int) ≤ r then some (r : Int).toNat else none) = some r
      simp
    · intro k p _ _ _ _
      rfl

end MiniRust.VGTest.AV0029
#print axioms MiniRust.VGTest.AV0029.correct
