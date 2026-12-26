import MiniRustStd.Iter.RevStepNextFirst
import MiniRustStd.Iter.RevStepNextSome
import MiniRustStd.Iter.RevStepNextLast
import MiniRustStd.Iter.RevStepNextNone
/-!
# `next` of `(lo..=hi).rev().step_by(k)`

The calls of `next` in `RevStepNextFirst`, `…Some`, `…Last` and `…None`, one summary per case; `revRest` is the row of calls up to the end.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_simps] toNat_field_field

-- `partial_cmp`'s `Rel Cmp` is decided from the hypotheses

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

attribute [local minirust_simps ↓] decode_signed64_unsigned

attribute [local minirust_simps ↓] decode_signed64_natCast

attribute [local minirust_simps] emod_sub_self

attribute [local minirust_simps] emod_emod_self

/-- `StepBy<Rev<RangeInclusive<i64>>>` in every state is a valid value. -/
theorem revTyped {pre : List Allocation} {lo hi : Int} (hlo : I64 lo) (hhi : I64 hi) {d : Nat} (hd : d < U64_MOD) (x b : Bool) :
    ∃ v, TypedAt pre (mapV revF 40).ty v (revBytes lo hi x d b) := by
  have h2 : TypedAt pre (.Int ⟨.Unsigned, 8⟩) (.Int d) (u64Bytes d).toList :=
    TypedAt.int pre (Entry.encodeInt_u64 (by omega) (by exact_mod_cast hd)) (by decide)
  have i1 : TypedAt pre (.Int ⟨.Signed, 8⟩) (.Int lo) (i64Bytes lo) := TypedAt.int pre (encodeInt_i64 hlo) (by decide)
  have i2 : TypedAt pre (.Int ⟨.Signed, 8⟩) (.Int hi) (i64Bytes hi) := TypedAt.int pre (encodeInt_i64 hhi) (by decide)
  have pad : ∀ (l : Bytes) (b : Bool) (n j : Nat), n < j → j < n + 8 → l.length = n → (l ++ (.Init (if b then 1 else 0) none :: List.replicate 7 .Uninit))[j]? = some .Uninit := by
    intro l b n j h1 h2 h3
    rw [List.getElem?_append_right (by omega), h3]
    obtain ⟨m, hm⟩ : ∃ m, j - n = m + 1 := ⟨j - n - 1, by omega⟩
    rw [hm, List.getElem?_cons_succ, List.getElem?_replicate_of_lt (by omega)]
  have h1 : TypedAt pre (.Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩), (16, .Bool)] ⟨24, 8, none⟩ none) (.Tuple [.Int lo, .Int hi, .Bool x])
      (i64Bytes lo ++ (i64Bytes hi ++ (.Init (if x then 1 else 0) none :: List.replicate 7 .Uninit))) := by
    refine TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons i1 (n := 8) rfl (by simp [i64Bytes, i64LE]) rfl
      (FieldsAt.cons i2 (n := 8) rfl (by simp [i64Bytes, i64LE]) rfl
        (FieldsAt.cons (TypedAt.bool pre x) (n := 1) rfl (by simp [i64Bytes, i64LE]) rfl (show FieldsAt pre _ [] [] from trivial)))) (hpad := ?_)
    intro i hi hf
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
    have e2 : (Ty.Int ⟨.Signed, 8⟩).sizeN = 8 := rfl
    have e3 : Ty.Bool.sizeN = 1 := rfl
    rw [e2, e3] at hf
    have h5 : i < 24 := by simpa [i64Bytes, i64LE] using hi
    rw [← List.append_assoc]
    exact pad _ x 16 i (by omega) (by omega) (by simp [i64Bytes, i64LE])
  have h3 := h1.tuple1 (sz := 24) (al := 8) rfl (by decide) (by decide) (by simp [i64Bytes, i64LE])
  refine ⟨.Tuple [.Tuple [.Tuple [.Int lo, .Int hi, .Bool x]], .Int d, .Bool b], ?_⟩
  refine TypedAt.tuple (hl := by simp [revBytes, i64Bytes, i64LE, u64Bytes]; rfl) (hf := FieldsAt.cons h3 (n := 24) rfl (by simp [revBytes, i64Bytes, i64LE, u64Bytes]) rfl
    (FieldsAt.cons h2 (n := 8) rfl (by simp [revBytes, i64Bytes, i64LE, u64Bytes]) rfl
      (FieldsAt.cons (TypedAt.bool pre b) (n := 1) rfl (by simp [revBytes, i64Bytes, i64LE, u64Bytes]) rfl (show FieldsAt pre _ [] [] from trivial)))) (hpad := ?_)
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have e1 : (Ty.Tuple [(0, .Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩), (16, .Bool)] ⟨24, 8, none⟩ none)] ⟨24, 8, none⟩ none).sizeN = 24 := rfl
  have e2 : (Ty.Int ⟨.Unsigned, 8⟩).sizeN = 8 := rfl
  have e3 : Ty.Bool.sizeN = 1 := rfl
  rw [e1, e2, e3] at hf
  have h5 : i < 40 := by simpa [revBytes, i64Bytes, i64LE, u64Bytes] using hi
  rw [revBytes, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  exact pad _ b 32 i (by omega) (by omega) (by simp [i64Bytes, i64LE, u64Bytes])

/-- **The elements of `(lo..=hi).rev().step_by(d + 1)` after the first ones**: of `y 0 = hi`, `y 1`, …, `y (cnt - 1)`, `d + 1` apart and not below `lo`,
those from `y i`, `0 < i`. The end of the range is the last element less one, or the range is exhausted. -/
theorem revRest (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RevStepNext.Names) (hb : RevStepNext.Body prog ns) (hp : RevStepNext.Ptrs fp ns)
    (lo hi : Int) (hlo : I64 lo) (hhi : I64 hi) (d : Nat) (hd : d + 1 < U64_MOD) (y : Nat → Int) (cnt : Nat) (hy : ∀ i, y (i + 1) = y i - (d + 1))
    (hy0 : y 0 = hi) (hin : ∀ i, i < cnt → lo ≤ y i) (hout : y cnt < lo) (pre : List Allocation) :
    ∀ j i, i + j = cnt → 0 < i → (∀ h : Int, h = y (i - 1) - 1 → lo ≤ h → NextRow .Signed o prog gp fp vp ns.StepBy_next 40 8 (mapV revF 40).ty y pre j i (revBytes lo h false d false)) ∧
      (y (i - 1) = lo → NextRow .Signed o prog gp fp vp ns.StepBy_next 40 8 (mapV revF 40).ty y pre j i (revBytes lo lo true d false)) := by
  have hle : ∀ i, y i ≤ hi := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => rw [hy]; omega
  have hb1 := I64.bounds hlo
  have hb2 := I64.bounds hhi
  have hI : ∀ i, i < cnt → I64 (y i) := fun i h => by have := hin i h; have := hle i; simp only [I64_iff]; omega
  have rest : ∀ j i, i + j = cnt → 0 < i → (∀ h : Int, h = y (i - 1) - 1 → lo ≤ h → NextRow .Signed o prog gp fp vp ns.StepBy_next 40 8 (mapV revF 40).ty y pre j i (revBytes lo h false d false)) ∧
      (y (i - 1) = lo → NextRow .Signed o prog gp fp vp ns.StepBy_next 40 8 (mapV revF 40).ty y pre j i (revBytes lo lo true d false)) := by
    intro j
    induction j with
    | zero =>
      intro i hij hi0
      obtain rfl : i = cnt := by omega
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have h1 := hy m
      have h2 := hle m
      simp only [Nat.add_sub_cancel]
      refine ⟨fun h hh hl => ⟨_, revNext_none o prog gp fp vp ns hb hp lo h hlo (by simp only [I64_iff]; omega) d hd (by omega) hl pre⟩, fun _ =>
        ⟨_, revNext_exhausted o prog gp fp vp ns hb hp lo lo hlo hlo d hd false pre⟩⟩
    | succ j ih =>
      intro i hij hi0
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have h1 := hy m
      have h2 := hle m
      have h3 := hin (m + 1) (by omega)
      have ih' := ih (m + 1 + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      refine ⟨fun h hh hl => ?_, fun he => absurd h3 (by omega)⟩
      have hhI : I64 h := by simp only [I64_iff]; omega
      have he : y (m + 1) = h - d := by omega
      rcases Int.lt_or_eq_of_le h3 with h4 | h4
      · refine ⟨_, he ▸ revNext_some o prog gp fp vp ns hb hp lo h hlo hhI d hd (by omega) pre, hI _ (by omega),
          revTyped (hi := h - d - 1) hlo (by simp only [I64_iff]; omega) (by omega) _ _, ih'.1 _ (by omega) (by omega)⟩
      · refine ⟨_, he ▸ revNext_last o prog gp fp vp ns hb hp lo h hlo hhI d hd (by omega) pre, hI _ (by omega),
          revTyped hlo hlo (by omega) _ _, ih'.2 (by omega)⟩
  exact rest

end MiniRust.Library
