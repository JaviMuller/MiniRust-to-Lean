import Problems.SB0032.Problem
import Problems.SB0032.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Library.IntOps2
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab

/-! SB-0032's `Impl.Correct` for `rust/ceil_div.rs` (plan A8, a test of the proof tools, as
`vg-tests/CL0159/Proof.lean`, which says how to check it): `(b + a).saturating_sub(1)
.checked_div(a).unwrap_or(0)` is Lean's `(b + a - 1) / a` on naturals. The three `std` calls are
summaries of `Library/IntOps2.lean`; the overflow check of `b + a` is the binding's restriction. -/

namespace MiniRust.VGTest.SB0032
open MiniRust MiniRust.Entry MiniRust.Library Problems.SB0032 Problems.SB0032.rust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_library CeilDiv from "program.json" fn 3 uses U64SaturatingSub, U64CheckedDiv, OptU64UnwrapOr
minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_library_in program fn 3 is CeilDiv

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions

/-- What `ceil_div` computes: `(b + a - 1) / a`, 0 for `a = 0`. -/
def f (x : Nat × Nat) : Nat := (x.1 + x.2 - 1) / x.2

theorem f_eq (b a : Nat) :
    ((if (a : Int) = 0 then none else some (max ((b : Int) + a - 1) 0 / a)).getD 0) = (f (b, a) : Int) := by
  unfold f
  by_cases h : a = 0
  · subst h; simp
  · rw [if_neg (by omega), Option.getD_some, Int.natCast_ediv, Int.max_eq_left (by omega)]
    congr 1; omega

/-- After `checked_div` or `checked_rem` returned the `Option<u64>` `oq` (`hq`: its value fits): the call of
`unwrap_or` (summary `hU`, function `f`) in both cases of `oq`, and the return. -/
macro "unwrap_option " oq:ident hq:ident hU:ident " [" f:ident "]" : tactic => `(tactic| (
  rcases $oq:ident with _ | v
  · simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
      List.nil_append] at $hU:ident ⊢
    minirust_call_at [$f] $hU entering 3
    minirust_run 24 then minirust_return_any
  · obtain ⟨v0, v1⟩ := u64_bounds ($hq v rfl)
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
      List.nil_append] at $hU:ident ⊢
    minirust_call_at [$f] $hU entering 3
    minirust_run 24 then minirust_return_any))

/-- **Summary of `ceil_div`**, for any program with the bodies of its bundle and any caller, where `b + a`
does not overflow. -/
theorem ceil_div_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CeilDiv.Names) (hb : CeilDiv.Body prog ns) (hp : CeilDiv.Ptrs fp ns)
    (b a : Nat) (hba : MiniRust.U64 (b + a : Nat)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (f (b, a))) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (CeilDiv.translation_ceil_div ns) 5 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  have hf := f_eq b a
  rw [U64_iff] at hba
  have ha0 : (0 : Int) ≤ a := by omega
  have hb0 : (0 : Int) ≤ b := by omega
  have hab : (b : Int) + a ≤ 18446744073709551615 := by have := hba.2; push_cast at this; exact this
  have hq0 : (0 : Int) ≤ f (b, a) := by omega
  have hq1 : (f (b, a) : Int) < 18446744073709551616 := by
    have : f (b, a) ≤ b + a := (Nat.div_le_self _ _).trans (by simp)
    omega
  clear hba hslot
  generalize (f (b, a) : Int) = q at *
  generalize (a : Int) = a at *
  generalize (b : Int) = b at *
  have hS := u64SaturatingSub_summary o prog gp fp vp ns.U64SaturatingSub h_U64SaturatingSub p_U64SaturatingSub (b + a) 1
    ((U64_iff _).mpr ⟨by omega, by omega⟩) (by decide)
  have hm0 : 0 ≤ max (b + a - 1) 0 := by omega
  have hm1 : max (b + a - 1) 0 < 18446744073709551616 := by omega
  generalize max (b + a - 1) 0 = m at *
  have hD := u64CheckedDiv_summary o prog gp fp vp ns.U64CheckedDiv h_U64CheckedDiv p_U64CheckedDiv m a
    ((U64_iff _).mpr ⟨by omega, by omega⟩) ((U64_iff _).mpr ⟨by omega, by omega⟩)
  have hq : ∀ v, (if a = 0 then none else some (m / a)) = some v → U64 v := by
    intro v h
    split at h
    · cases h
    · cases h
      exact (U64_iff _).mpr ⟨Int.ediv_nonneg hm0 ha0, by have := Int.ediv_le_self a hm0; omega⟩
  have hU := optU64UnwrapOr_summary o prog gp fp vp ns.OptU64UnwrapOr h_OptU64UnwrapOr p_OptU64UnwrapOr
    (if a = 0 then none else some (m / a)) 0 hq (by decide)
  rw [hf] at hU
  clear hf
  generalize (if a = 0 then none else some (m / a) : Option Int) = oq at *
  simp only [intFrame2, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [U64SaturatingSub.num_saturating_sub] hS entering 3
  simp only [u64Bytes] at ⊢
  minirust_call_at [U64CheckedDiv.num_checked_div] hD entering 3
  unwrap_option oq hq hU [OptU64UnwrapOr.Option_unwrap_or]

/-! ## The entry function on the adapter's image -/

abbrev u64T : Ty := .Int ⟨.Unsigned, 8⟩
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, u64T), (⟨2⟩, u64T)]

theorem ceil_div_entry (b a : Nat) (hba : MiniRust.U64 (b + a : Nat)) :
    ArgsSummary program (CeilDiv.translation_ceil_div program.CeilDiv_names) u64T lts [.Int b, .Int a]
      (fun v => v = .Int (f (b, a))) := by
  refine ArgsSummary.of_call ?_
  intro o gp fp vp pre r raddr acc cf callers out c x0 xs nb ub hfn _ hslot hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  rw [U64_iff] at hba
  have hs := hba.2
  push_cast at hs
  have e : ∀ x : Int, 0 ≤ x → x < 18446744073709551616 → (u64T).encode (P := BasicProvenance) (.Int x) = .ok (u64Bytes x).toList :=
    fun x h h' => by simpa only [Ty.encode] using encodeInt_u64 h h'
  have hm : argLocals lts [x1, x2] [.Int b, .Int a] =
      [⟨u64Bytes b, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes a, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, e b (by omega) (by omega), e a (by omega) (by omega)]; rfl
  rw [hm]
  have hB := program.CeilDiv_body
  have hq : (f (b, a) : Int) < 18446744073709551616 := by
    have : f (b, a) ≤ b + a := (Nat.div_le_self _ _).trans (by simp)
    omega
  exact Reaches.mono (ceil_div_summary o program gp fp vp _ hB (CeilDiv.ptrs_of_fns hB hfn) b a ((U64_iff _).mpr hba) pre _ r raddr x0 x1 x2 acc cf callers nb ub c out rfl
    hslot (AddrFit.of_cell (ty := u64T) hret rfl rfl) (AddrFit.of_cell (ty := u64T) h0 rfl rfl) (AddrFit.bounds f1) (AddrFit.bounds f2))
    (fun m h => ⟨_, _, rfl, e _ (by omega) hq, h⟩) (fun _ _ h => h)

/-! ## The specification -/

/-- `f` meets the class fields of `CeilDiv ℕ ℕ`. -/
theorem spec_ok (x : Nat × Nat) : spec f x := by
  obtain ⟨b, a⟩ := x
  refine ⟨fun ha b c => ?_, fun ha b => ?_, ?_⟩
  · show (b + a - 1) / a ≤ c ↔ b ≤ a * c
    have ha : 0 < a := ha
    rw [Nat.div_le_iff_le_mul_add_pred ha]; omega
  · obtain rfl : a = 0 := Nat.le_zero.mp ha
    exact Nat.div_zero _
  · show (0 + a - 1) / a = 0
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rfl
    · exact Nat.div_eq_of_lt (by omega)

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program impl.prog.types.entry (CeilDiv.translation_ceil_div program.CeilDiv_names) u64T lts := by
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
    rcases hc with rfl | rfl | rfl <;> decide +kernel

/-- The `Admits` of the binding: `b + a` fits in a `u64` (its restriction). -/
theorem admits_sum {b a : Nat} (hx : impl.Admits (b, a)) : MiniRust.U64 (b + a : Nat) :=
  hx.2 _ (List.mem_singleton_self _)

/-- **SB-0032**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  unfold VG.Impl.Correct
  refine ⟨f, fun x _ hx => ?_, fun x _ _ => spec_ok x⟩
  obtain ⟨b, a⟩ := x
  have hba := admits_sum hx
  have hs := ((U64_iff _).mp hba).2
  push_cast at hs
  have fit : ∀ n : Nat, (n : Int) ≤ 18446744073709551615 → VG.Rust.IntTy.u64.Fits n := fun n h => by
    simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range]; omega
  refine VG.Rust.total_of_summary_int impl (b, a) _ facts
    (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ .nil)) rfl
    (.cons (Or.inl ⟨_, (b : Int), rfl, rfl, VG.Rust.IntTy.fits_mr .u64 b (fit b (by omega))⟩)
      (.cons (Or.inl ⟨_, (a : Int), rfl, rfl, VG.Rust.IntTy.fits_mr .u64 a (fit a (by omega))⟩) .nil))
    .u64 _ rfl rfl rfl rfl (by simp [impl, types]) (by decide) ?_
  refine EntrySummary.mono (ArgsSummary.entry (ceil_div_entry b a hba)) ?_
  rintro - v - rfl
  refine ⟨_, rfl, ?_, _, (b, a), rfl, rfl, ?_, rfl⟩
  · simp [impl, problem, VG.Val.hasTy]
  intro k p hk _ hobs _
  match k with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | k + 2 => simp [problem] at hk

end MiniRust.VGTest.SB0032
#print axioms MiniRust.VGTest.SB0032.correct
