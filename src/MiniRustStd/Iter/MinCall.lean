import MiniRustStd.Bundles.Fold
import MiniRustStd.Bundles.Iter
import MiniRustStd.Common
import MiniRustTools.Closures.RefCallIn
import MiniRustTools.Types.SliceRef
import MiniRustStd.Int64
/-!
# The closure of `Iterator::min` on references to `i64`s

It gives the smaller one; of equal ones the first.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

/-- **The closure of `Iterator::min` on `&i64`s**: the pointer to the lesser element, the earlier one if they are equal. -/
theorem minCallI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MinByCall.Names) (hb : MinByCall.Body prog ns 8 .Signed) (hp : MinByCall.Ptrs fp ns)
    (pre : List Allocation) (x y : Int) (hx : I64 x) (hy : I64 y) (k1 k2 : Nat) (a1 a2 : Int) (b1 b2 : Nat) (kd1 kd2 : AllocationKind) (dl1 dr1 dl2 dr2 : Bytes)
    (h1 : EnvIn pre k1 a1 b1 kd1 dl1 (i64Bytes x) dr1 8) (h2 : EnvIn pre k2 a2 b2 kd2 dl2 (i64Bytes y) dr2 8) :
    FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩ [] (ptrBytes k1 (a1 + dl1.length)) (ptrBytes k2 (a2 + dl2.length)) pre (if x ≤ y then ptrBytes k1 (a1 + dl1.length) else ptrBytes k2 (a2 + dl2.length)) [] pre := by
  minirust_open hb hp
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := h1
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩ := h2
  have hP0 := hP1
  have hQ0 := hQ1
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, MinByCall.cmp___closure_0_ ns 8 .Signed, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (([] : Bytes) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_of_getElem?_eq hE1
  rw [hset]
  replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
  have hrke : ke ≠ r := hrl0.2
  have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
  replace hP1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hP1)
  replace hQ1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hQ1)
  have hP6 : k1 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hP0)).1; have := hrl0.1; simp at *; omega
  have hQ6 : k2 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hQ0)).1; have := hrl0.1; simp at *; omega
  clear hset hkel hke hP0 hQ0
  generalize pre ++ L ++ L2 = A0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  simp only [List.length_nil, List.nil_append] at *
  obtain ⟨hx1, hx2⟩ := I64.bounds hx
  obtain ⟨hy1, hy2⟩ := I64.bounds hy
  rcases Int.lt_trichotomy x y with hxy | hxy | hxy
  all_goals
    (try subst hxy)
    first
    | rw [ite_eq_left (by omega)]
    | rw [ite_eq_right (by omega)]
    minirust_facts
    simp only [callFrame3, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **The closure of `Iterator::min` on `&u64`s**: the pointer to the lesser element, the earlier one if they are equal. -/
theorem minCallU64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MinByCall.Names) (hb : MinByCall.Body prog ns 8 .Unsigned) (hp : MinByCall.Ptrs fp ns)
    (pre : List Allocation) (x y : Int) (hx : 0 ≤ x ∧ x < U64_MOD) (hy : 0 ≤ y ∧ y < U64_MOD) (k1 k2 : Nat) (a1 a2 : Int) (b1 b2 : Nat) (kd1 kd2 : AllocationKind) (dl1 dr1 dl2 dr2 : Bytes)
    (h1 : EnvIn pre k1 a1 b1 kd1 dl1 (u64Bytes x).toList dr1 8) (h2 : EnvIn pre k2 a2 b2 kd2 dl2 (u64Bytes y).toList dr2 8) :
    FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩ [] (ptrBytes k1 (a1 + dl1.length)) (ptrBytes k2 (a2 + dl2.length)) pre (if x ≤ y then ptrBytes k1 (a1 + dl1.length) else ptrBytes k2 (a2 + dl2.length)) [] pre := by
  minirust_open hb hp
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := h1
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩ := h2
  have hP0 := hP1
  have hQ0 := hQ1
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, MinByCall.cmp___closure_0_ ns 8 .Unsigned, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (([] : Bytes) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_of_getElem?_eq hE1
  rw [hset]
  replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
  have hrke : ke ≠ r := hrl0.2
  have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
  replace hP1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hP1)
  replace hQ1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hQ1)
  have hP6 : k1 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hP0)).1; have := hrl0.1; simp at *; omega
  have hQ6 : k2 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hQ0)).1; have := hrl0.1; simp at *; omega
  clear hset hkel hke hP0 hQ0
  generalize pre ++ L ++ L2 = A0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  simp only [List.length_nil, List.nil_append] at *
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rcases Int.lt_trichotomy x y with hxy | hxy | hxy
  all_goals
    (try subst hxy)
    first
    | rw [ite_eq_left (by omega)]
    | rw [ite_eq_right (by omega)]
    minirust_facts
    simp only [callFrame3, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **The closure of `Iterator::min` on `&T`s**, `T` = `i64` or `u64` (`usize`): the pointer to the lesser element, the earlier one if they are equal. -/
theorem minCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (sg : Signedness) (ns : MinByCall.Names) (hb : MinByCall.Body prog ns 8 sg) (hp : MinByCall.Ptrs fp ns)
    (pre : List Allocation) (x y : Int) (hx : IntIn sg x) (hy : IntIn sg y) (k1 k2 : Nat) (a1 a2 : Int) (b1 b2 : Nat) (kd1 kd2 : AllocationKind) (dl1 dr1 dl2 dr2 : Bytes)
    (h1 : EnvIn pre k1 a1 b1 kd1 dl1 (intBytes sg x) dr1 8) (h2 : EnvIn pre k2 a2 b2 kd2 dl2 (intBytes sg y) dr2 8) :
    FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩ [] (ptrBytes k1 (a1 + dl1.length)) (ptrBytes k2 (a2 + dl2.length)) pre (if x ≤ y then ptrBytes k1 (a1 + dl1.length) else ptrBytes k2 (a2 + dl2.length)) [] pre := by
  cases sg with
  | Signed => exact minCallI64 o prog gp fp vp ns hb hp pre x y hx hy k1 k2 a1 a2 b1 b2 kd1 kd2 dl1 dr1 dl2 dr2 h1 h2
  | Unsigned => exact minCallU64 o prog gp fp vp ns hb hp pre x y hx hy k1 k2 a1 a2 b1 b2 kd1 kd2 dl1 dr1 dl2 dr2 h1 h2

end MiniRust.Library
