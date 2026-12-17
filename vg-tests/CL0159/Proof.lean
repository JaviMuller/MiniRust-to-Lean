import Problems.CL0159.Problem
import Problems.CL0159.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Library.IntOps
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! A test of the VerificationGym entry lemma (plan C6), not part of VerificationGym: CL-0159's
`Impl.Correct` for `rust/multiply.rs`. VerificationGym is a benchmark, so problem proofs stay out
of it (Javier, 2026-12-17); this one only checks that the tools compose on a real problem.

The program and type table are copies of VerificationGym's committed
`Problems/CL0159/rust/{program,types}.json` (`check_rust.py --write`). Check it from the Rust
adapter's folder of a VerificationGym checkout next to this repository:
`scripts/capped.sh lake env lean <this repository>/vg-tests/CL0159/Proof.lean`. The proof is the
summary of the entry function `multiply` (`multiply_summary`, generic over every program with
the bodies of its bundle), the entry lemma `total_of_summary_int`, and the specification half
(`spec_ok`). -/

namespace MiniRust.VGTest.CL0159
open MiniRust MiniRust.Entry MiniRust.Library Problems.CL0159 Problems.CL0159.rust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `multiply` and what it calls: `rem_euclid` and `abs` are the library's bundles (their
-- `rust/int.json` is found through the symlink `rust`, see C6-STATUS).
minirust_library Multiply from "program.json" fn 3 uses I64RemEuclid, I64Abs
-- The translation as `minimize` produced it (`rust/program.json`).
minirust_program program from "program.json"
-- The entry function's types (`rust/types.json`).
minirust_types types from "types.json"
minirust_library_in program fn 3 is Multiply

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

theorem cellSize_i64 : cellSize (.Int ⟨.Signed, 8⟩) = 8 := by rfl
theorem cellAlign_i64 : cellAlign (.Int ⟨.Signed, 8⟩) = 8 := by rfl

/-- **The summary of `multiply`**: for any program with the bodies of its bundle, any caller,
it returns `(a mod 10) * (b mod 10)` (`rem_euclid` and `abs` by their library summaries). -/
theorem multiply_summary (a b : Int) (ha : I64 a) (hb : I64 b) :
    ArgsSummaryG Multiply.Body Multiply.translation_multiply (.Int ⟨.Signed, 8⟩)
      [(⟨1⟩, .Int ⟨.Signed, 8⟩), (⟨2⟩, .Int ⟨.Signed, 8⟩)]
      [.Int a, .Int b] (fun v => v = .Int (a % 10 * (b % 10))) := by
  intro prog ns hB o gp fp vp pre r raddr acc cf callers out c laddrs nb ub hfn _ hslot hret hlocs
  obtain ⟨x0, x1, x2, rfl, f0, f1, f2⟩ :
      ∃ x0 x1 x2, laddrs = [x0, x1, x2] ∧ Init.AddrFit 8 8 x0 ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hlocs with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, h⟩⟩⟩
    cases h
    exact ⟨_, _, _, rfl, h0, h1, h2⟩
  obtain ⟨hra, hr0, hrb⟩ := AddrFit.bounds hret
  simp only [cellSize_i64, cellAlign_i64, Nat.cast_ofNat] at hra hrb
  obtain ⟨h0a, h0, h0b⟩ := AddrFit.bounds f0
  obtain ⟨h1a, h1, h1b⟩ := AddrFit.bounds f1
  obtain ⟨h2a, h2, h2b⟩ := AddrFit.bounds f2
  have hR := hB.I64RemEuclid
  have hA := hB.I64Abs
  have pR : I64RemEuclid.Ptrs fp ns.I64RemEuclid := ⟨FnIn.ptr hR.num_rem_euclid hfn, FnIn.ptr hR.num_wrapping_abs hfn,
    FnIn.ptr hR.num_wrapping_add hfn, FnIn.ptr hR.num_is_negative hfn, FnIn.ptr hR.num_wrapping_neg hfn,
    FnIn.ptr hR.num_wrapping_sub hfn⟩
  have pA : I64Abs.Ptrs fp ns.I64Abs := ⟨FnIn.ptr hA.num_abs hfn, FnIn.ptr hA.num_is_negative hfn⟩
  have p1 := FnIn.ptr hB.translation_multiply hfn
  have := hR.num_rem_euclid; have := hA.num_abs
  have := pR.num_rem_euclid; have := pA.num_abs
  revert hR hA pR pA
  cases hB
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hR hA pR pA
  simp only [cellSize_i64, cellAlign_i64] at hslot
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR', hR''⟩ := RetSlot.elim8 hslot
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨hb0, hb1⟩ := I64.bounds hb
  simp only [List.take, List.tail, cellAllocs, placedCells, List.map_cons, List.map_nil, filledAlloc,
    encBytes, Ty.encode, encodeInt_i64 ha, encodeInt_i64 hb, cellSize_i64, cellAlign_i64,
    entryFrame, cellPtrs, List.zip_cons_cons, List.zip_nil_right, soloMachine, Array.replicate,
    List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc,
    i64Bytes, i64LE, List.length_cons, List.length_nil] at ⊢
  minirust_steps_to [I64RemEuclid.num_rem_euclid]
  minirust_call (i64RemEuclid_summary o prog gp fp vp ns.I64RemEuclid hR pR a 10 ha (by decide) (by decide)) entering 3 as j1 hj1
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_steps_to [I64Abs.num_abs]
  have hsA := i64Abs_summary o prog gp fp vp ns.I64Abs hA pA (a % 10) ⟨by omega, by omega⟩ (by omega)
  rw [abs_of_nonneg (by omega), i64Bytes_lt256 (by omega) (by omega)] at hsA
  minirust_call hsA entering 2 as j2 hj2
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_steps_to [I64RemEuclid.num_rem_euclid]
  minirust_call (i64RemEuclid_summary o prog gp fp vp ns.I64RemEuclid hR pR b 10 hb (by decide) (by decide)) entering 3 as j3 hj3
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_steps_to [I64Abs.num_abs]
  have hsB := i64Abs_summary o prog gp fp vp ns.I64Abs hA pA (b % 10) ⟨by omega, by omega⟩ (by omega)
  rw [abs_of_nonneg (by omega), i64Bytes_lt256 (by omega) (by omega)] at hsB
  minirust_call hsB entering 2 as j4 hj4
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  have hpq : 0 ≤ a % 10 * (b % 10) ∧ a % 10 * (b % 10) ≤ 81 := by
    have := Int.emod_nonneg a (by decide : (10 : Int) ≠ 0)
    have := Int.emod_lt_of_pos a (by decide : (0 : Int) < 10)
    have := Int.emod_nonneg b (by decide : (10 : Int) ≠ 0)
    have := Int.emod_lt_of_pos b (by decide : (0 : Int) < 10)
    constructor <;> nlinarith
  obtain ⟨hpq0, hpq1⟩ := hpq
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨.Int (a % 10 * (b % 10)), [.Init (UInt8.ofNat (a % 10 * (b % 10)).toNat) none, .Init 0 none,
    .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none], rfl, ?_, ?_⟩
  · rw [← i64Bytes_lt256 (by omega) (by omega)]
    have hI : I64 (a % 10 * (b % 10)) := by unfold I64; constructor <;> omega
    simp only [Ty.encode, encodeInt_i64 hI]
  · unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    simp only [List.forall_mem_append, List.forall_mem_cons]
    repeat' constructor
    all_goals first | exact hj1 | exact hj2 | exact hj3 | exact hj4 | simp

/-- What `multiply` computes. -/
def f (x : Int × Int) : Int := x.1 % 10 * (x.2 % 10)

/-- `f` meets CLEVER's specification. -/
theorem spec_ok (a b : Int) : problem_spec (fun a0 a1 => f (a0, a1)) a b := by
  refine ⟨_, rfl, ?_⟩
  simp only [f]
  rw [Int.mul_emod a b 10]
  have h0 := Int.emod_nonneg a (by decide : (10 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos a (by decide : (0 : Int) < 10)
  have h2 := Int.emod_nonneg b (by decide : (10 : Int) ≠ 0)
  have h3 := Int.emod_lt_of_pos b (by decide : (0 : Int) < 10)
  generalize a % 10 = p at *
  generalize b % 10 = q at *
  interval_cases p <;> interval_cases q <;> decide


/-- The `Admits` of the binding: both arguments are `i64`s (`fits_of_admits`). -/
theorem admits_i64 {a b : Int} (hx : impl.Admits (a, b)) : I64 a ∧ I64 b := by
  have h0 := VG.Rust.fits_of_admits impl (a, b) hx (k := 0) rfl rfl rfl rfl
  have h1 := VG.Rust.fits_of_admits impl (a, b) hx (k := 1) rfl rfl rfl rfl
  simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] at h0 h1
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program impl.prog.types.entry (Multiply.translation_multiply program.Multiply_names)
    (.Int ⟨.Signed, 8⟩) [(⟨1⟩, .Int ⟨.Signed, 8⟩), (⟨2⟩, .Int ⟨.Signed, 8⟩)] := by
  refine ⟨by rfl, by decide, by decide, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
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
    rcases hc with rfl | rfl | rfl <;> simp [check_abi_compatibility]

theorem fits_of_I64 {a : Int} (h : I64 a) : VG.Rust.IntTy.i64.Fits a := by
  simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range]; exact h

/-- **CL-0159**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  unfold VG.Impl.Correct
  refine ⟨f, fun x _ hx => ?_, fun x _ _ => spec_ok x.1 x.2⟩
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, hb⟩ := admits_i64 hx
  refine VG.Rust.total_of_summary_int impl (a, b) _ facts
    (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ .nil)) rfl
    (.cons (Or.inl ⟨_, a, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 a (fits_of_I64 ha)⟩)
      (.cons (Or.inl ⟨_, b, rfl, rfl, VG.Rust.IntTy.fits_mr .i64 b (fits_of_I64 hb)⟩) .nil))
    .i64 _ rfl rfl rfl rfl (by simp [impl, types]) (by decide) ?_
  refine EntrySummary.mono (ArgsSummary.entry (multiply_summary a b ha hb program _ program.Multiply_body)) ?_
  rintro - v - rfl
  refine ⟨_, rfl, by rfl, _, (a, b), rfl, rfl, ?_, rfl⟩
  intro k p hk _ hobs _
  match k with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | k + 2 => simp [problem] at hk

end MiniRust.VGTest.CL0159
#print axioms MiniRust.VGTest.CL0159.correct
