import Problems.SB0027.Problem
import Problems.SB0027.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Library.IntOps2
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.EntryVec
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab

/-! SB-0027's `Impl.Correct` for `rust/divide_modulo_int.rs` (plan A8, a test of the proof tools, as
`vg-tests/CL0159/Proof.lean`, which says how to check it): Isabelle/HOL's `div` and `mod` on
integers, by their defining formulas. The result is the pair `(k.fdiv l, k.fmod l)`; the `std` calls
are summaries of `Library/IntOps2.lean`, and the program's own helpers (`nat_div`, `nat_mod`, `dvd`)
have summaries here. -/

namespace MiniRust.VGTest.SB0027
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SB0027 Problems.SB0027.rust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_library NatDiv from "program.json" fn 6 uses U64CheckedDiv, OptU64UnwrapOr
minirust_library NatMod from "program.json" fn 8 uses U64CheckedRem, OptU64UnwrapOr
minirust_library Dvd from "program.json" fn 7
minirust_library DivMod from "program.json" fn 3 uses I64Signum, I64UnsignedAbs, NatDiv, NatMod, Dvd

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_library_in program fn 3 is DivMod

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions

/-! ## The helpers -/

theorem getD_div (a b : Int) : (if b = 0 then none else some (a / b)).getD 0 = a / b := by
  split
  · next h => simp [h]
  · rfl

theorem getD_mod (a b : Int) : (if b = 0 then none else some (a % b)).getD a = a % b := by
  split
  · next h => simp [h]
  · rfl

theorem u64_div {a b : Int} (ha : U64 a) (hb : U64 b) : U64 (a / b) := by
  rw [U64_iff] at *
  exact ⟨Int.ediv_nonneg ha.1 hb.1, Int.le_trans (Int.ediv_le_self b ha.1) ha.2⟩

theorem u64_mod {a b : Int} (ha : U64 a) (hb : U64 b) : U64 (a % b) := by
  rw [U64_iff] at *
  refine ⟨by by_cases h : b = 0; · simp [h, ha.1]
             exact Int.emod_nonneg a h, ?_⟩
  have h1 := Int.mul_nonneg hb.1 (Int.ediv_nonneg ha.1 hb.1)
  have h2 := Int.mul_ediv_add_emod a b
  have := ha.2
  omega

/-- After `checked_div` or `checked_rem` returned the `Option<u64>` `oq` (`hq`: its value fits): the call of
`unwrap_or` (summary `hU`, function `f`) in both cases of `oq`, and the return. -/
macro "unwrap_option " oq:ident hq:ident hU:ident " [" f:ident "]" : tactic => `(tactic| (
  rcases $oq:ident with _ | v
  · simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
      List.nil_append] at $hU:ident ⊢
    minirust_walk_at [$f] $hU entering 3
    minirust_run 24 then minirust_return_any
  · obtain ⟨v0, v1⟩ := u64_bounds ($hq v rfl)
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
      List.nil_append] at $hU:ident ⊢
    minirust_walk_at [$f] $hU entering 3
    minirust_run 24 then minirust_return_any))

/-- `nat_div(m, n)`: HOL's `m div n` on naturals, `m div 0 = 0`. -/
theorem natDiv_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : NatDiv.Names) (hb : NatDiv.Body prog ns) (hp : NatDiv.Ptrs fp ns)
    (a b : Int) (ha : U64 a) (hb0 : U64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (a / b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (NatDiv.translation_nat_div ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  minirust_only [NatDiv.translation_nat_div]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨ha0, ha1⟩ := u64_bounds ha
  obtain ⟨hb1, hb2⟩ := u64_bounds hb0
  have hq : ∀ v, (if b = 0 then none else some (a / b)) = some v → U64 v := by
    intro v h
    split at h
    · cases h
    · cases h; exact u64_div ha hb0
  have hD := u64CheckedDiv_summary o prog gp fp vp ns.U64CheckedDiv h_U64CheckedDiv p_U64CheckedDiv a b ha hb0
  have hU := optU64UnwrapOr_summary o prog gp fp vp ns.OptU64UnwrapOr h_OptU64UnwrapOr p_OptU64UnwrapOr
    (if b = 0 then none else some (a / b)) 0 hq (by decide)
  rw [getD_div] at hU
  obtain ⟨q0, q1⟩ := u64_bounds (u64_div ha hb0)
  generalize a / b = q at *
  generalize (if b = 0 then none else some q : Option Int) = oq at *
  simp only [intFrame2, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [U64CheckedDiv.num_checked_div] hD entering 3
  unwrap_option oq hq hU [OptU64UnwrapOr.Option_unwrap_or]

/-- `nat_mod(m, n)`: HOL's `m mod n` on naturals, `m mod 0 = m`. -/
theorem natMod_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : NatMod.Names) (hb : NatMod.Body prog ns) (hp : NatMod.Ptrs fp ns)
    (a b : Int) (ha : U64 a) (hb0 : U64 b) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (a % b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes a, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes b, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (NatMod.translation_nat_mod ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  minirust_only [NatMod.translation_nat_mod]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  obtain ⟨ha0, ha1⟩ := u64_bounds ha
  obtain ⟨hb1, hb2⟩ := u64_bounds hb0
  have hq : ∀ v, (if b = 0 then none else some (a % b)) = some v → U64 v := by
    intro v h
    split at h
    · cases h
    · cases h; exact u64_mod ha hb0
  have hD := u64CheckedRem_summary o prog gp fp vp ns.U64CheckedRem h_U64CheckedRem p_U64CheckedRem a b ha hb0
  have hU := optU64UnwrapOr_summary o prog gp fp vp ns.OptU64UnwrapOr h_OptU64UnwrapOr p_OptU64UnwrapOr
    (if b = 0 then none else some (a % b)) a hq ha
  rw [getD_mod] at hU
  obtain ⟨q0, q1⟩ := u64_bounds (u64_mod ha hb0)
  generalize a % b = q at *
  generalize (if b = 0 then none else some q : Option Int) = oq at *
  simp only [intFrame2, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_walk_at [U64CheckedRem.num_checked_rem] hD entering 3
  unwrap_option oq hq hU [OptU64UnwrapOr.Option_unwrap_or]

/-- The byte of a `bool`. -/
def boolByte (b : Bool) : AbstractByte BasicProvenance := .Init (if b then 1 else 0) none

/-- `dvd(l, k)`: `l ∣ k`, except where `k % l` overflows (`i64::MIN % -1`). -/
theorem dvd_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Dvd.Names) (hb : Dvd.Body prog ns) (hp : Dvd.Ptrs fp ns)
    (l k : Int) (hl : MiniRust.I64 l) (hk : MiniRust.I64 k) (hlk : l = -1 → k ≠ -9223372036854775808) :
    ∀ (pre : List Allocation) (n r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = n → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[boolByte (decide (l ∣ k))] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(i64Bytes l).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes k).toArray, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (Dvd.translation_dvd ns) 6 n x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre n r raddr x0 x1 x2 acc cf callers nb ub c out hn hslot hr h0 h1 h2
  subst hn
  minirust_open hb hp
  minirust_only [Dvd.translation_dvd]
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  minirust_facts
  obtain ⟨hl0, hl1⟩ := I64.bounds hl
  obtain ⟨hk0, hk1⟩ := I64.bounds hk
  simp only [soloMachine, intFrame2, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate,
    List.replicate_succ, List.replicate_zero] at ⊢
  by_cases h : l = 0
  · subst h
    by_cases h' : k = 0
    · subst h'
      rw [show decide ((0 : Int) ∣ 0) = true by decide]
      simp only [boolByte, ite_true]
      minirust_run 24 then minirust_return_any
    · rw [show decide ((0 : Int) ∣ k) = false by simpa using h']
      simp only [boolByte, Bool.false_eq_true, ite_false]
      minirust_run 24 then minirust_return_any
  · have hq : k.tdiv l < 9223372036854775808 := by
      by_cases h1 : l = -1
      · subst h1; have := hlk rfl; rw [Int.tdiv_neg, Int.tdiv_one]; omega
      · have h2 : 2 * (k.tdiv l).natAbs ≤ k.natAbs ∨ l = 1 := by
          by_cases h3 : l = 1
          · exact .inr h3
          · left; rw [Int.natAbs_tdiv]
            have : 2 ≤ l.natAbs := by omega
            calc 2 * (k.natAbs / l.natAbs) ≤ l.natAbs * (k.natAbs / l.natAbs) := Nat.mul_le_mul_right _ this
              _ ≤ k.natAbs := Nat.mul_div_le _ _
        rcases h2 with h2 | rfl
        · omega
        · rw [Int.tdiv_one]; exact hk1
    have hq' : -9223372036854775808 ≤ k.tdiv l := by
      have : (k.tdiv l).natAbs ≤ k.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
      omega
    have hm : (k.tmod l).natAbs < l.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
    have hc : l = -1 ∧ k ≠ -9223372036854775808 ∨ l ≠ -1 ∧ k = -9223372036854775808 ∨ l ≠ -1 ∧ k ≠ -9223372036854775808 := by
      by_cases h1 : l = -1
      · exact .inl ⟨h1, hlk h1⟩
      · by_cases h2 : k = -9223372036854775808
        · exact .inr (.inl ⟨h1, h2⟩)
        · exact .inr (.inr ⟨h1, h2⟩)
    clear hlk hl hk
    by_cases h' : l ∣ k
    · have hz : k.tmod l = 0 := Int.tmod_eq_zero_of_dvd h'
      rw [show decide (l ∣ k) = true by simpa using h']
      simp only [boolByte, ite_true]
      rcases hc with ⟨rfl, hk2⟩ | ⟨hl2, rfl⟩ | ⟨hl2, hk2⟩ <;> (minirust_walk_to []; minirust_return_any)
    · have hz : k.tmod l ≠ 0 := fun e => h' (Int.dvd_of_tmod_eq_zero e)
      rw [show decide (l ∣ k) = false by simpa using h']
      simp only [boolByte, Bool.false_eq_true, ite_false]
      rcases hc with ⟨rfl, -⟩ | ⟨hl2, rfl⟩ | ⟨hl2, hk2⟩
      · exact absurd ⟨-k, by omega⟩ h'
      all_goals (minirust_walk_to []; minirust_return_any)

/-! ## The arithmetic -/

/-- `fdiv_formula` for a positive divisor. -/
theorem fdiv_formula_pos (k l : Int) (hl : 0 < l) :
    k.sign * (|k| / l) - (if k.sign ≠ 1 ∧ ¬ l ∣ k then 1 else 0) = k.fdiv l := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  rcases Int.lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = -j := ⟨-k, by omega⟩
    rw [Int.sign_eq_neg_one_of_neg hk, abs_of_neg hk, Int.neg_neg, Int.neg_ediv, Int.sign_eq_one_of_pos hl]
    by_cases hd : l ∣ j
    · simp [hd]
    · simp [hd]
  · simp
  · rw [Int.sign_eq_one_of_pos hk, abs_of_pos hk]; simp

/-- What the program computes, HOL's defining formula of `div`. -/
theorem fdiv_formula (k l : Int) :
    k.sign * l.sign * (|k| / |l|) - (if l ≠ 0 ∧ k.sign ≠ l.sign ∧ ¬ l ∣ k then 1 else 0) = k.fdiv l := by
  rcases Int.lt_trichotomy l 0 with hl | rfl | hl
  · have h := fdiv_formula_pos (-k) (-l) (by omega)
    rw [Int.neg_fdiv_neg] at h
    rw [← h, Int.sign_eq_neg_one_of_neg hl, abs_of_neg hl, abs_neg, Int.sign_neg]
    simp only [neg_dvd, dvd_neg]
    have e : (k.sign ≠ -1) ↔ (-k.sign ≠ 1) := by omega
    have e' : (l ≠ 0 ∧ k.sign ≠ -1 ∧ ¬ l ∣ k) ↔ (-k.sign ≠ 1 ∧ ¬ l ∣ k) :=
      ⟨fun h => ⟨e.1 h.2.1, h.2.2⟩, fun h => ⟨Int.ne_of_lt hl, e.2 h.1, h.2⟩⟩
    rw [if_congr e' rfl rfl]; ring
  · simp
  · rw [← fdiv_formula_pos k l hl, Int.sign_eq_one_of_pos hl, abs_of_pos hl]
    simp [Int.ne_of_gt hl]

/-- HOL's defining formula of `mod`. -/
theorem fmod_formula (k l : Int) :
    k.sign * (|k| % |l|) + l * (if k.sign ≠ l.sign ∧ ¬ l ∣ k then 1 else 0) = k.fmod l := by
  have h1 := fdiv_formula k l
  have h2 : l * k.fdiv l + k.fmod l = k := Int.mul_fdiv_add_fmod k l
  have h3 : |l| * (|k| / |l|) + |k| % |l| = |k| := Int.mul_ediv_add_emod _ _
  have h4 : k.sign * |k| = k := Int.sign_mul_abs k
  have h5 : l.sign * |l| = l := Int.sign_mul_abs l
  have h6 : l.sign * l = |l| := Int.sign_mul_self_eq_abs l
  have e : l * (if l ≠ 0 ∧ k.sign ≠ l.sign ∧ ¬ l ∣ k then 1 else 0) = l * (if k.sign ≠ l.sign ∧ ¬ l ∣ k then 1 else 0 : Int) := by
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl]
  rw [← e]
  generalize (if l ≠ 0 ∧ k.sign ≠ l.sign ∧ ¬ l ∣ k then 1 else 0 : Int) = b at *
  generalize |k| / |l| = q at *
  generalize |k| % |l| = r at *
  have h7 : k.sign * (|l| * q + r) = k := by rw [h3, h4]
  rw [← h6] at h7
  rw [← h1] at h2
  linear_combination h7 - h2

/-- The specification half: `(k.fdiv l, k.fmod l)` meets Isabelle's lemmas. -/
theorem spec_ok (k l : Int) : divide_modulo_int_postcond k l (k.fdiv l, k.fmod l) trivial := by
  have h2 : l * k.fdiv l + k.fmod l = k := Int.mul_fdiv_add_fmod k l
  have hpos : 0 < l → 0 ≤ k.fmod l ∧ k.fmod l < l := fun h => ⟨Int.fmod_nonneg_of_pos k h, Int.fmod_lt_of_pos k h⟩
  have hneg : l < 0 → k.fmod l ≤ 0 ∧ l < k.fmod l := fun h => by
    have h1 := Int.fmod_nonneg_of_pos (-k) (b := -l) (by omega)
    have h2 := Int.fmod_lt_of_pos (-k) (b := -l) (by omega)
    rw [Int.neg_fmod_neg] at h1 h2
    omega
  refine ⟨fun h => by subst h; simp, by linarith [mul_comm l (k.fdiv l)], ?_, fun h => (hpos h).2, fun h => (hneg h).2,
    fun h => (hpos h).1, fun h => (hneg h).1⟩
  intro q r h0 hd hn
  have key : ∀ q r : Int, l ≠ 0 → k = q * l + r → |k.fmod l - r| < |l| → (k.fdiv l, k.fmod l) = (q, r) := by
    intro q r hl hk hlt
    have h3 : k.fmod l - r = l * (q - k.fdiv l) := by linear_combination h2 + hk
    have h4 : k.fmod l - r = 0 := Int.eq_zero_of_abs_lt_dvd (m := |l|) ((abs_dvd _ _).mpr ⟨_, h3⟩) hlt
    have h5 : q - k.fdiv l = 0 := by
      rw [h4] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left hl
    ext <;> simp <;> omega
  by_cases hl : l = 0
  · obtain ⟨rfl, rfl⟩ := h0 hl
    subst hl; simp
  by_cases hk : l ∣ k
  · obtain ⟨rfl, hk'⟩ := hd hl hk
    refine key q 0 hl (by omega) ?_
    rcases Int.lt_or_gt_of_ne hl with h | h
    · have := hneg h; rw [abs_of_neg h, abs_lt]; omega
    · have := hpos h; rw [abs_of_pos h, abs_lt]; omega
  · obtain ⟨hs, hr, hk'⟩ := hn hl hk
    refine key q r hl hk' ?_
    rcases Int.lt_or_gt_of_ne hl with h | h
    · have := hneg h
      rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_iff_neg] at hs
      rw [abs_of_neg h, abs_lt] at hr ⊢; omega
    · have := hpos h
      rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_iff_pos] at hs
      rw [abs_of_pos h, abs_lt] at hr ⊢; omega

/-- The ranges of what the program computes on the way. -/
theorem ranges (k l : Int) (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) (hr : MiniRust.I64 |k| ∨ 2 ≤ |l|) :
    (-1 ≤ k.sign ∧ k.sign ≤ 1) ∧ (-1 ≤ l.sign ∧ l.sign ≤ 1) ∧ (-1 ≤ k.sign * l.sign ∧ k.sign * l.sign ≤ 1) ∧
    (0 ≤ |k| / |l| ∧ |k| / |l| < 9223372036854775808) ∧ (0 ≤ |k| % |l| ∧ |k| % |l| < 9223372036854775808) ∧
    (-(|k| / |l|) ≤ k.sign * l.sign * (|k| / |l|) ∧ k.sign * l.sign * (|k| / |l|) ≤ |k| / |l|) ∧
    (-(|k| % |l|) ≤ k.sign * (|k| % |l|) ∧ k.sign * (|k| % |l|) ≤ |k| % |l|) := by
  have s : ∀ x : Int, x.sign = -1 ∨ x.sign = 0 ∨ x.sign = 1 := fun x => by
    rcases Int.lt_trichotomy x 0 with h | rfl | h
    · exact .inl (Int.sign_eq_neg_one_of_neg h)
    · simp
    · exact .inr (.inr (Int.sign_eq_one_of_pos h))
  simp only [I64_iff] at hk hl hr
  have hak : 0 ≤ |k| := abs_nonneg k
  have hal : 0 ≤ |l| := abs_nonneg l
  have hak' : |k| ≤ 9223372036854775808 := abs_le.mpr ⟨by omega, by omega⟩
  have hal' : |l| ≤ 9223372036854775808 := abs_le.mpr ⟨by omega, by omega⟩
  generalize |k| = a at *
  generalize |l| = b at *
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg hak hal
  have hq1 : a / b < 9223372036854775808 := by
    rcases hr with hr | hr
    · exact Int.lt_of_le_of_lt (Int.ediv_le_self b hak) (by omega)
    · have h1 := Int.mul_le_mul_of_nonneg_right hr hq0
      have h2 := Int.mul_ediv_add_emod a b
      have h3 := Int.emod_nonneg a (by omega : b ≠ 0)
      omega
  have hr0 : 0 ≤ a % b := by
    by_cases h : b = 0
    · simp [h, hak]
    · exact Int.emod_nonneg a h
  have hr1 : a % b < 9223372036854775808 := by
    rcases hr with hr | hr
    · have h1 := Int.mul_nonneg hal (Int.ediv_nonneg hak hal)
      have h2 := Int.mul_ediv_add_emod a b
      omega
    · have := Int.emod_lt_of_pos a (by omega : 0 < b); omega
  refine ⟨?_, ?_, ?_, ⟨hq0, hq1⟩, ⟨hr0, hr1⟩, ?_, ?_⟩
  · rcases s k with h | h | h <;> rw [h] <;> decide
  · rcases s l with h | h | h <;> rw [h] <;> decide
  · rcases s k with h | h | h <;> rcases s l with h' | h' | h' <;> rw [h, h'] <;> decide
  · rcases s k with h | h | h <;> rcases s l with h' | h' | h' <;> rw [h, h'] <;> omega
  · rcases s k with h | h | h <;> rw [h] <;> omega

/-- `|k mod l| ≤ max |k| |l|`: it is an `i64`. -/
theorem fmod_i64 {k l : Int} (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) : MiniRust.I64 (k.fmod l) := by
  simp only [I64_iff] at *
  rcases Int.lt_trichotomy l 0 with h | rfl | h
  · have h1 := Int.fmod_nonneg_of_pos (-k) (b := -l) (by omega)
    have h2 := Int.fmod_lt_of_pos (-k) (b := -l) (by omega)
    rw [Int.neg_fmod_neg] at h1 h2
    omega
  · simpa using hk
  · have h1 := Int.fmod_nonneg_of_pos k h
    have h2 := Int.fmod_lt_of_pos k h
    omega

/-! ## The program -/

/-- After a call that returns an integer: its bytes unfolded for the steps that read it. -/
macro "call_int " "[" f:ident "] " h:term " entering " n:num : tactic => `(tactic| (
  minirust_walk_at [$f] $h entering $n
  try simp only [i64Bytes, i64LE, u64Bytes, List.map_cons, List.map_nil] at ⊢
  minirust_tidy))

/-- The second half of `divide_modulo_int`, its result `mod`, up to the test whether the signs differ. -/
macro "mod_half " sk:ident ", " sl:ident ", " ak:ident ", " al:ident ", " m:ident : tactic => `(tactic| (
  call_int [I64Signum.num_signum] $sk entering 2
  call_int [I64UnsignedAbs.num_unsigned_abs] $ak entering 2
  call_int [I64UnsignedAbs.num_unsigned_abs] $al entering 2
  call_int [NatMod.translation_nat_mod] $m entering 3
  call_int [I64Signum.num_signum] $sk entering 2
  call_int [I64Signum.num_signum] $sl entering 2))

/-- **`divide_modulo_int(k, l)`** returns `(k div l, k mod l)`, for any program with the bodies of its
bundle and any caller, where its `i64` computations do not overflow (`hr`). -/
theorem divmod_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DivMod.Names) (hb : DivMod.Body prog ns) (hp : DivMod.Ptrs fp ns)
    (k l : Int) (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) (hr : MiniRust.I64 |k| ∨ 2 ≤ |l|) :
    ∀ (pre : List Allocation) (n r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = n → RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (k.fdiv l) ++ i64Bytes (k.fmod l)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes k).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes l).toArray, x2, 8, .Stack, true, ()⟩])
          acc (intFrame2 (DivMod.translation_divide_modulo_int ns) 31 n x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre n r raddr x0 x1 x2 acc cf callers nb ub c out hn hslot hra h0 h1 h2
  subst hn
  minirust_open hb hp
  minirust_only [DivMod.translation_divide_modulo_int]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  minirust_facts
  have hU : ∀ {x : Int}, MiniRust.I64 x → U64 |x| := fun {x} h => by
    simp only [I64_iff, U64_iff] at *; exact ⟨abs_nonneg x, abs_le.mpr ⟨by omega, by omega⟩⟩
  have hSk := i64Signum_summary o prog gp fp vp ns.I64Signum h_I64Signum p_I64Signum k hk
  have hSl := i64Signum_summary o prog gp fp vp ns.I64Signum h_I64Signum p_I64Signum l hl
  have hAk := i64UnsignedAbs_summary o prog gp fp vp ns.I64UnsignedAbs h_I64UnsignedAbs p_I64UnsignedAbs k hk
  have hAl := i64UnsignedAbs_summary o prog gp fp vp ns.I64UnsignedAbs h_I64UnsignedAbs p_I64UnsignedAbs l hl
  have hQ := natDiv_summary o prog gp fp vp ns.NatDiv h_NatDiv p_NatDiv |k| |l| (hU hk) (hU hl)
  have hM := natMod_summary o prog gp fp vp ns.NatMod h_NatMod p_NatMod |k| |l| (hU hk) (hU hl)
  have hD := dvd_summary o prog gp fp vp ns.Dvd h_Dvd p_Dvd l k hl hk (by
    rintro rfl rfl
    rcases hr with hr | hr <;> revert hr <;> decide)
  have fD := fdiv_formula k l
  have fM := fmod_formula k l
  have s0 : l = 0 → l.sign = 0 := fun h => by rw [h]; rfl
  have n0 : l = 0 → k.sign ≠ l.sign → ¬ l ∣ k := fun h hs hd => by
    subst h; exact hs (by rw [Int.zero_dvd.mp hd])
  obtain ⟨⟨r0, r1⟩, ⟨r2, r3⟩, ⟨r4, r5⟩, ⟨r6, r7⟩, ⟨r8, r9⟩, ⟨r10, r11⟩, ⟨r12, r13⟩⟩ := ranges k l hk hl hr
  obtain ⟨m0, m1⟩ := I64.bounds (fmod_i64 hk hl)
  obtain ⟨a0, a1⟩ := u64_bounds (hU hk)
  obtain ⟨a2, a3⟩ := u64_bounds (hU hl)
  obtain ⟨k0, k1⟩ := I64.bounds hk
  obtain ⟨l0, l1⟩ := I64.bounds hl
  clear hU hk hl hr hslot
  generalize k.fdiv l = D at *
  generalize k.fmod l = M at *
  generalize |k| / |l| = q at *
  generalize |k| % |l| = e at *
  generalize |k| = ak at *
  generalize |l| = al at *
  generalize k.sign = sk at *
  generalize l.sign = sl at *
  simp only [intFrame2, i64Bytes, i64LE, List.map_cons, List.map_nil, Array.replicate, List.replicate_succ, List.replicate_zero,
    List.cons_append, List.nil_append] at ⊢
  call_int [I64Signum.num_signum] hSk entering 2
  call_int [I64Signum.num_signum] hSl entering 2
  call_int [I64UnsignedAbs.num_unsigned_abs] hAk entering 2
  call_int [I64UnsignedAbs.num_unsigned_abs] hAl entering 2
  call_int [NatDiv.translation_nat_div] hQ entering 3
  by_cases hl0 : l = 0
  · have e0 := s0 hl0
    have n1 := n0 hl0
    clear s0 n0
    subst hl0 e0
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, Int.sub_zero] at fD
    by_cases hs : sk = 0
    · subst hs
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, Int.mul_zero, Int.add_zero] at fM
      subst fD fM
      clear hD n1
      mod_half hSk, hSl, hAk, hAl, hM
      minirust_walk_to []
      minirust_return_any
    · have hd := n1 hs
      rw [show decide ((0 : Int) ∣ k) = false from decide_eq_false hd] at hD
      simp only [boolByte, Bool.false_eq_true, ite_false] at hD
      simp only [ne_eq, hs, hd, not_false_eq_true, and_self, ite_true, Int.mul_one, Int.add_zero] at fM
      simp only [Int.mul_zero, Int.zero_mul] at fD
      subst fD fM
      clear hd n1
      mod_half hSk, hSl, hAk, hAl, hM
      call_int [Dvd.translation_dvd] hD entering 3
      minirust_walk_to []
      minirust_return_any
  · clear s0 n0
    call_int [I64Signum.num_signum] hSk entering 2
    call_int [I64Signum.num_signum] hSl entering 2
    by_cases hs : sk = sl
    · subst hs
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, Int.mul_zero, Int.add_zero, Int.sub_zero] at fD fM
      subst fD fM
      clear hD
      mod_half hSk, hSl, hAk, hAl, hM
      minirust_walk_to []
      minirust_return_any
    · by_cases hd : l ∣ k
      · rw [show decide (l ∣ k) = true from decide_eq_true hd] at hD
        simp only [boolByte, ite_true] at hD
        simp only [hd, not_true_eq_false, and_false, ite_false, Int.mul_zero, Int.add_zero, Int.sub_zero] at fD fM
        subst fD fM
        clear hd
        call_int [Dvd.translation_dvd] hD entering 3
        mod_half hSk, hSl, hAk, hAl, hM
        call_int [Dvd.translation_dvd] hD entering 3
        minirust_walk_to []
        minirust_return_any
      · rw [show decide (l ∣ k) = false from decide_eq_false hd] at hD
        simp only [boolByte, Bool.false_eq_true, ite_false] at hD
        simp only [ne_eq, hl0, hs, hd, not_false_eq_true, and_self, ite_true, Int.mul_one] at fD fM
        subst fD fM
        clear hd
        call_int [Dvd.translation_dvd] hD entering 3
        mod_half hSk, hSl, hAk, hAl, hM
        call_int [Dvd.translation_dvd] hD entering 3
        minirust_walk_to []
        minirust_return_any

/-! ## The entry function on the adapter's arguments -/

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩
abbrev pairT : Ty := .Tuple [(0, i64T), (8, i64T)] (headL 16 8) none
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, i64T), (⟨2⟩, i64T)]

theorem pair_encode {a b : Int} (ha : MiniRust.I64 a) (hb : MiniRust.I64 b) :
    (pairT).encode (P := BasicProvenance) (.Tuple [.Int a, .Int b]) = .ok (i64Bytes a ++ i64Bytes b) := by
  simp [Ty.encode, encodeInt_i64 ha, encodeInt_i64 hb, headL, TupleHeadLayout.head_size_and_align,
    writeSubsliceAtIndex, i64Bytes, i64LE]
  rfl

theorem divmod_entry (k l : Int) (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) (hr : MiniRust.I64 |k| ∨ 2 ≤ |l|)
    (hD : MiniRust.I64 (k.fdiv l)) :
    ArgsSummary program (DivMod.translation_divide_modulo_int program.DivMod_names) pairT lts [.Int k, .Int l]
      (fun v => v = .Tuple [.Int (k.fdiv l), .Int (k.fmod l)]) := by
  refine ArgsSummary.of_call ?_
  intro o gp fp vp pre r raddr acc cf callers out c x0 xs nb ub hfn _ hslot hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have e : ∀ x : Int, MiniRust.I64 x → (i64T).encode (P := BasicProvenance) (.Int x) = .ok (i64Bytes x) :=
    fun x h => by simpa only [Ty.encode] using encodeInt_i64 h
  have hm : argLocals lts [x1, x2] [.Int k, .Int l] =
      [⟨(i64Bytes k).toArray, x1, 8, .Stack, true, ()⟩, ⟨(i64Bytes l).toArray, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, e k hk, e l hl]; rfl
  rw [hm]
  have hB := program.DivMod_body
  exact Reaches.mono (divmod_summary o program gp fp vp _ hB (DivMod.ptrs_of_fns hB hfn) k l hk hl hr pre _ r raddr x0 x1 x2 acc cf callers nb ub c out rfl
    hslot (AddrFit.of_cell (ty := pairT) hret rfl rfl) (AddrFit.of_cell (ty := pairT) h0 rfl rfl) (AddrFit.bounds f1) (AddrFit.bounds f2))
    (fun m h => ⟨_, _, rfl, pair_encode hD (fmod_i64 hk hl), h⟩) (fun _ _ h => h)

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program impl.prog.types.entry (DivMod.translation_divide_modulo_int program.DivMod_names) pairT lts := by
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

/-- The arguments as the adapter passes them. -/
abbrev es (k l : Int) : List SliceSpec := [.scalar (.int k), .scalar (.int l)]

theorem setup (k l : Int) (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) :
    EntrySetup impl (k, l) (es k l) (DivMod.translation_divide_modulo_int program.DivMod_names) pairT lts
      { ty := pairT, fields := ["i64", "i64"] } where
  facts := facts
  args_len := rfl
  tys_len := rfl
  es_len := rfl
  args_match := by
    intro j p v e s hp hv he hs
    match j with
    | 0 =>
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩
    | 1 =>
      obtain rfl := Option.some.inj hp; obtain rfl := Option.some.inj hv
      obtain rfl := Option.some.inj he; obtain rfl := Option.some.inj hs
      exact ⟨rfl, rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩
    | j + 2 => simp [impl, binding] at hp
  locals := .cons (Or.inl ⟨_, k, rfl, rfl, IntTy.fits_mr .i64 k (by simp only [IntTy.Fits, IntTy.range]; rw [I64_iff] at hk; omega)⟩)
    (.cons (Or.inl ⟨_, l, rfl, rfl, IntTy.fits_mr .i64 l (by simp only [IntTy.Fits, IntTy.range]; rw [I64_iff] at hl; omega)⟩) .nil)
  fits := by
    simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, trivial⟩
  size := by show (0 + (0 + 0) : Nat) ≤ 2 ^ 63 - 1; decide
  delivery := rfl
  ret_info := rfl
  ret_ty := rfl

theorem roundTrips_pair : RoundTrips pairT 16 := by
  have hi : RoundTrips i64T 8 := roundTrips_int (by decide)
  apply roundTrips_tuple
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact ⟨rfl, by decide, hi⟩
    · exact ⟨rfl, by decide, hi⟩
  · decide

theorem i64_of_fits {v : Int} (h : IntTy.i64.Fits v) : MiniRust.I64 v := by
  simp only [IntTy.Fits, IntTy.range] at h; rw [I64_iff]; omega

/-- The quotient fits an `i64` under the binding's restriction. -/
theorem fdiv_i64 {k l : Int} (hk : MiniRust.I64 k) (hl : MiniRust.I64 l) (hr : MiniRust.I64 |k| ∨ 2 ≤ |l|) : MiniRust.I64 (k.fdiv l) := by
  have h1 := Int.mul_fdiv_add_fmod k l
  have h := fdiv_formula k l
  obtain ⟨-, -, -, ⟨q0, q1⟩, -, ⟨p0, p1⟩, -⟩ := ranges k l hk hl hr
  rw [I64_iff] at *
  split at h <;> omega

/-- **SB-0027**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨k, l⟩ _ hx
  have hk : MiniRust.I64 k := i64_of_fits (fits_of_admits impl (k, l) hx (k := 0) rfl rfl rfl rfl)
  have hl : MiniRust.I64 l := i64_of_fits (fits_of_admits impl (k, l) hx (k := 1) rfl rfl rfl rfl)
  have hr : MiniRust.I64 |k| ∨ 2 ≤ |l| := hx.2 _ (List.mem_singleton_self _)
  refine total_of_summary_tuple_slices impl (k, l) _ (setup k l hk hl).shared (by decide +kernel) [.int .i64, .int .i64] rfl rfl
    (by decide +kernel) roundTrips_pair ((divmod_entry k l hk hl hr (fdiv_i64 hk hl hr)).entry.toH.mono ?_)
  rintro ps v cells n junk ⟨rfl, hj⟩
  refine ⟨[.int .i64 (k.fdiv l), .int .i64 (k.fmod l)], fun _ => .unit, rfl, rfl, rfl,
    ArgsOk.of_dead (fids := fun _ => []) (by simp only [MutOk]) hj [], ?_⟩
  refine ⟨(k.fdiv l, k.fmod l), (k, l), rfl, rfl, ?_, spec_ok k l⟩
  intro j p hj' _ hobs _
  match j with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | j + 2 => simp [problem] at hj'

end MiniRust.VGTest.SB0027
#print axioms MiniRust.VGTest.SB0027.correct
