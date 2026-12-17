import MiniRustLean.Proof.EntrySummary
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Layout
import MiniRustLean.Proof.IntRange

/-!
# Summaries of `i64` methods (plan C4)

`i64::rem_euclid` for a positive divisor and `i64::abs` for a value other than `i64::MIN`, with
the bundles they run in (`minirust_library`, `Frontend/Function.lean`), taken from `rust/int.rs`
(`rust/int.json`, `rust/int.names`: `scripts/minimize.sh --minimize-dump=json` with
`MINIMIZE_FN_NAMES`). A program's own bundle names them with `uses I64RemEuclid, I64Abs`, matched
by Rust name.

Both summaries return the result's bytes in the `i64Bytes` form. The executor writes a small
nonnegative value without its `% 2^64`, so a caller that passes such a value rewrites the
instance with `i64Bytes_lt256` before `minirust_call`.
-/

namespace MiniRust.Library
open MiniRust MiniRust.Entry

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- `core::num::<impl i64>::rem_euclid` and what it calls (`rust/int.json`, function 2).
minirust_library I64RemEuclid from "rust/int.json" fn 2
-- `core::num::<impl i64>::abs` and what it calls (`rust/int.json`, function 3).
minirust_library I64Abs from "rust/int.json" fn 3

/-- `%` (Euclidean) from `Int.tmod`, the remainder `rem_euclid`'s body computes first. -/
theorem emod_of_tmod (a m : Int) (hm : 0 < m) :
    a % m = if a.tmod m < 0 then a.tmod m + m else a.tmod m := by
  have h1 := Int.emod_nonneg a (ne_of_gt hm)
  have h2 := Int.emod_lt_of_pos a hm
  have h3 : (m.natAbs : Int) = m := Int.natAbs_of_nonneg (le_of_lt hm)
  rw [Int.tmod_eq_emod]
  split_ifs <;> omega
/-- `Int.tdiv` keeps an `i64` dividend in the `i64` range. -/
theorem tdiv_bounds (a m : Int) (hm : 0 < m) (h0 : -9223372036854775808 ≤ a) (h1 : a ≤ 9223372036854775807) :
    -9223372036854775808 ≤ a.tdiv m ∧ a.tdiv m ≤ 9223372036854775807 := by
  have h := Int.natAbs_tdiv a m
  have h2 : (a.tdiv m).natAbs ≤ a.natAbs := by rw [h]; exact Nat.div_le_self _ _
  have hs : a < 0 → a.tdiv m ≤ 0 := fun ha => by
    have := Int.tdiv_nonneg (a := -a) (b := m) (by omega) (by omega)
    rw [Int.neg_tdiv] at this; omega
  have hs' : 0 ≤ a → 0 ≤ a.tdiv m := fun ha => Int.tdiv_nonneg ha (by omega)
  rcases Int.natAbs_eq (a.tdiv m) with h3 | h3 <;> omega


/-- An `i64` in `[0, 256)` as the executor writes it: its low byte, then seven zero bytes. -/
theorem i64Bytes_lt256 {v : Int} (h0 : 0 ≤ v) (h1 : v < 256) :
    i64Bytes v = [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none,
      .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by
  have hn : v.toNat < 256 := by omega
  simp only [i64Bytes, i64LE, Int.emod_eq_of_lt h0 (by omega : v < 18446744073709551616),
    List.map_cons, List.map_nil, Nat.mod_eq_of_lt hn,
    Nat.div_eq_of_lt (by omega : v.toNat < 256), Nat.div_eq_of_lt (by omega : v.toNat < 65536),
    Nat.div_eq_of_lt (by omega : v.toNat < 16777216), Nat.div_eq_of_lt (by omega : v.toNat < 4294967296),
    Nat.div_eq_of_lt (by omega : v.toNat < 1099511627776),
    Nat.div_eq_of_lt (by omega : v.toNat < 281474976710656),
    Nat.div_eq_of_lt (by omega : v.toNat < 72057594037927936), Nat.zero_mod]
  rfl

/-- The frame `rem_euclid` starts in (spec `StackFrame`): return place and two arguments. -/
def i64RemEuclidFrame (ns : I64RemEuclid.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := I64RemEuclid.num_rem_euclid ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨8⟩
    next_stmt := 0
    extra := () }

/-- `i64::rem_euclid(a, m)` for `0 < m` returns `a % m` (Euclidean, so in `[0, m)`). -/
theorem i64RemEuclid_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64RemEuclid.Names) (hb : I64RemEuclid.Body prog ns) (hp : I64RemEuclid.Ptrs fp ns)
    (a m : Int) (ha : I64 a) (hm : 0 < m) (hm1 : m ≤ 9223372036854775807) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (a % m)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes m).toArray, x2, 8, .Stack, true, ()⟩])
          acc (i64RemEuclidFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' h2 h2' h2''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨ht0, ht1⟩ := tdiv_bounds a m hm (by omega) (by omega)
  have hr0 := Int.lt_tmod_of_pos a hm
  have hr1 := Int.tmod_lt_of_pos a hm
  simp only [soloMachine, i64RemEuclidFrame, Array.replicate, List.replicate_succ,
    List.replicate_zero, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  by_cases hamin : a = -9223372036854775808
  case' pos => subst hamin
  all_goals minirust_run 24
  all_goals
    rw [emod_of_tmod _ m hm]
    split_ifs
    all_goals (try (exfalso; omega))
    all_goals
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      refine Reaches.here (M := BasicMemory) ?_
      apply CallExit.of_bytes
      · unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        simpa using ‹∀ a ∈ _, Allocation.live a = false ∧ Allocation.kind a = AllocationKind.Stack›
      all_goals first
        | rfl
        | ((try simp only [i64Bytes, i64LE, List.map_cons, List.map_nil])
           first | apply congrArg List.toArray | apply congrArg Array.mk
           simp only [List.cons.injEq, AbstractByte.Init.injEq, and_true]
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega))


/-- The frame `abs` starts in (spec `StackFrame`): return place and its argument. -/
def i64AbsFrame (ns : I64Abs.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := I64Abs.num_abs ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- `i64::abs(a)` for `a ≠ i64::MIN` returns `|a|`. -/
theorem i64Abs_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Abs.Names) (hb : I64Abs.Body prog ns) (hp : I64Abs.Ptrs fp ns)
    (a : Int) (ha : I64 a) (hmin : a ≠ -9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes |a|).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩])
          acc (i64AbsFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  simp only [soloMachine, i64AbsFrame, Array.replicate, List.replicate_succ,
    List.replicate_zero, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  by_cases hs : a < 0
  · rw [abs_of_neg hs]
    simp only [show -a % 18446744073709551616 = -a by omega]
    minirust_run 24
    all_goals
      rw [show -((a % 18446744073709551616 - 18446744073709551616) % 18446744073709551616 -
        18446744073709551616) = -a by omega]
      minirust_return
  · rw [abs_of_nonneg (by omega)]
    simp only [show a % 18446744073709551616 = a by omega]
    minirust_run 24 then minirust_return
end MiniRust.Library
