import Problems.CL0159.Problem
import Problems.CL0159.rust.Impl
import VGRustAdapterEntry
import MiniRustEntry
import MiniRustLean.Frontend.TypesElab
import MiniRustCore.Start.Program
import MiniRustStd.Int.Ops
import MiniRustTools.Calls.Basic
import MiniRustTools.Calls.Walk
import Mathlib.Tactic.Linarith

/-! CL-0159's `Impl.Correct` for `rust/multiply.rs`, as a test that the entry lemma and the library
compose on a real problem (`vg-tests/README.md`).

The program and type table are copies of VerificationGym's committed
`Problems/CL0159/rust/{program,types}.json` (`check_rust.py --write`). The proof is the summary of the
entry function `multiply` (`multiply_summary`), the entry lemma `total_of_summary_int` (`total`) and
the specification (`spec_ok`). -/

namespace MiniRust.VGTest.CL0159
open MiniRust MiniRust.Entry MiniRust.Library Problems.CL0159 Problems.CL0159.rust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The translation as `minimize` produced it, and the entry function's types.
minirust_program program from "program.json"
minirust_types types from "types.json"
-- `multiply` and what it calls: `rem_euclid` and `abs` are the library's bundles.
minirust_library Multiply from "program.json" fn 3 uses I64RemEuclid, I64Abs
minirust_library_in program fn 3 is Multiply

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := []

/-- The frame in which `multiply` starts. -/
def mulFrame (ns : Multiply.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := Multiply.translation_multiply ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- **The summary of `multiply`**: in any program with the bodies of its bundle, for any caller, it returns `(a % 10) * (b % 10)`.
The two remainders are variables `p` and `q` with their bounds during the execution, and the bound of the product is proved before it. -/
theorem multiply_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Multiply.Names) (hb : Multiply.Body prog ns) (hp : Multiply.Ptrs fp ns)
    (a b : Int) (ha : I64 a) (hb2 : I64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes ((a % 10) * (b % 10))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes b).toArray, x2, 8, .Stack, true, ()⟩])
          acc (mulFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR2⟩ := RetSlot.elim8 hslot
  minirust_facts
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨hb0, hb1⟩ := I64.bounds hb2
  have R1 := i64RemEuclid_summary o prog gp fp vp ns.I64RemEuclid h_I64RemEuclid p_I64RemEuclid a 10 ha (by omega) (by omega)
  have R2 := i64RemEuclid_summary o prog gp fp vp ns.I64RemEuclid h_I64RemEuclid p_I64RemEuclid b 10 hb2 (by omega) (by omega)
  have hp0 : 0 ≤ a % 10 := by omega
  have hp1 : a % 10 < 10 := by omega
  have hq0 : 0 ≤ b % 10 := by omega
  have hq1 : b % 10 < 10 := by omega
  generalize a % 10 = p at *
  generalize b % 10 = q at *
  have A1 := i64Abs_summary o prog gp fp vp ns.I64Abs h_I64Abs p_I64Abs p (by rw [I64_iff]; omega) (by omega)
  have A2 := i64Abs_summary o prog gp fp vp ns.I64Abs h_I64Abs p_I64Abs q (by rw [I64_iff]; omega) (by omega)
  rw [abs_of_nonneg hp0] at A1
  rw [abs_of_nonneg hq0] at A2
  have hm0 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hm1 : p * q ≤ 81 := by nlinarith
  rw [i64Bytes_lt256 hp0 (by omega)] at A1 R1
  rw [i64Bytes_lt256 hq0 (by omega)] at A2 R2
  have e10 : i64Bytes 10 = [.Init 10 none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by
    rw [i64Bytes_lt256 (by omega) (by omega)]; rfl
  rw [e10] at R1 R2
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at R1 R2
  simp only [soloMachine, mulFrame, Array.replicate, List.replicate_succ,
    List.replicate_zero, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_walk_at [I64RemEuclid.num_rem_euclid] R1 entering 3
  minirust_walk_at [I64Abs.num_abs] A1 entering 2
  minirust_walk_at [I64RemEuclid.num_rem_euclid] R2 entering 3
  minirust_walk_at [I64Abs.num_abs] A2 entering 2
  clear R1 R2 A1 A2
  minirust_run
  minirust_return_any

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, i64T), (⟨2⟩, i64T)]

/-- What the entry lemma needs of the program: computations. -/
theorem facts : EntryFacts program types.entry (Multiply.translation_multiply program.Multiply_names) i64T lts where
  wf := program.check_wf_eq
  gs := by decide
  ng := by decide
  abiS := by
    intro f hf rty hr
    cases hf; cases hr; simp only [check_abi_tuple_nil, unit_type]; rfl
  start := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  entryFn := rfl
  ret := rfl
  args := rfl
  argTys := by
    intro q hq
    simp only [lts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  nd := by decide
  loc := by
    intro c hc
    simp only [localCells, lts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  abi := by
    intro c hc
    simp only [localCells, lts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [i64T, check_abi_compatibility]

/-- The specification holds of the value. -/
theorem spec_ok (a b : Int) : problem_spec (fun a b => (a % 10) * (b % 10)) a b := by
  unfold problem_spec
  have h1 : 0 ≤ a % 10 := by omega
  have h2 : a % 10 < 10 := by omega
  have h3 : 0 ≤ b % 10 := by omega
  have h4 : b % 10 < 10 := by omega
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (mul_nonneg h1 h3)]; nlinarith
  · exact (Int.mul_emod a b 10).symm
  · intro h
    refine ⟨Int.mul_emod_left _ _, ?_⟩
    rw [Int.mul_ediv_cancel _ h]; omega
  · intro h
    refine ⟨Int.mul_emod_right _ _, ?_⟩
    rw [Int.mul_ediv_cancel_left _ h]; omega
  · rintro (h | h) <;> simp [h]

/-- The run on every admitted input ends with the value: the summary, in the form that `total_of_summary_int` takes. -/
theorem total (x : Int × Int) (hx : impl.Admits x) :
    impl.Total x (impl.Ok x fun v _ => v = (x.1 % 10) * (x.2 % 10)) := by
  have f1 := VG.Rust.fits_of_admits impl x hx (k := 0) (t := .i64) (n := x.1) rfl rfl rfl rfl
  have f2 := VG.Rust.fits_of_admits impl x hx (k := 1) (t := .i64) (n := x.2) rfl rfl rfl rfl
  refine VG.Rust.total_of_summary_int impl x _ facts ?_ rfl ?_ .i64 _ rfl rfl rfl rfl (by decide +kernel) (by decide) ?_
  · exact .cons ⟨rfl, .inl ⟨_, _, rfl, rfl⟩⟩ (.cons ⟨rfl, .inl ⟨_, _, rfl, rfl⟩⟩ .nil)
  · exact .cons (.inl ⟨_, _, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 _ f1⟩)
      (.cons (.inl ⟨_, _, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 _ f2⟩) .nil)
  · apply ArgsSummary.entry
    apply ArgsSummary.of_call
    intro o gp fp vp pre r raddr acc cf callers out c x0 xs nb ub hfn hgl hslot hret h0 hxs
    have hp := Multiply.ptrs_of_fns program.Multiply_body hfn
    have hr := AddrFit.of_cell (n := 8) (a := 8) hret rfl rfl
    have h0 := AddrFit.of_cell (n := 8) (a := 8) h0 rfl rfl
    obtain _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ := hxs
    have h1 := AddrFit.of_cell (n := 8) (a := 8) h1 rfl rfl
    have h2 := AddrFit.of_cell (n := 8) (a := 8) h2 rfl rfl
    have s := multiply_summary o program gp fp vp program.Multiply_names program.Multiply_body hp x.1 x.2
      f1 f2
      pre _ r raddr x0 _ _ acc cf callers nb ub c out rfl hslot hr h0 h1 h2
    have enc1 : ∀ v : Int, I64 v → encBytes i64T (.Int v) = i64Bytes v := by
      intro v hv
      simp only [encBytes, i64T, Ty.encode, encodeInt_i64 hv]
    have hcs : cellSize i64T = 8 := rfl
    have hca : cellAlign i64T = 8 := rfl
    have hm : ∀ u w : Int, argLocals lts [u, w] (List.map VG.Rust.scalarValue (problem.args.toVals x)) =
        [⟨(i64Bytes x.1).toArray, u, 8, .Stack, true, ()⟩, ⟨(i64Bytes x.2).toArray, w, 8, .Stack, true, ()⟩] := by
      intro u w
      rw [← enc1 x.1 f1, ← enc1 x.2 f2]; rfl
    rw [hm]
    refine Reaches.mono s (fun m hm => ?_) (fun _ _ h => h)
    refine ⟨.Int ((x.1 % 10) * (x.2 % 10)), i64Bytes ((x.1 % 10) * (x.2 % 10)), ⟨_, rfl, rfl, ?_⟩, ?_, hm⟩
    · refine ⟨_, x, rfl, problem.args.ofVals_toVals x, ?_, rfl⟩
      intro k p _ _ _ _
      rfl
    · have hr : I64 ((x.1 % 10) * (x.2 % 10)) := by
        have h1 : 0 ≤ x.1 % 10 := by omega
        have h2 : x.1 % 10 < 10 := by omega
        have h3 : 0 ≤ x.2 % 10 := by omega
        have h4 : x.2 % 10 < 10 := by omega
        have h5 := mul_nonneg h1 h3
        have h6 : (x.1 % 10) * (x.2 % 10) ≤ 81 := by nlinarith
        rw [I64_iff]; omega
      simp only [Ty.encode, encodeInt_i64 hr]

/-- The translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  refine ⟨fun x => (x.1 % 10) * (x.2 % 10), fun x _ hx => total x hx, fun x _ _ => ?_⟩
  exact spec_ok x.1 x.2

end MiniRust.VGTest.CL0159
#print axioms MiniRust.VGTest.CL0159.correct
