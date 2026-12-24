import MiniRustLean.Library.BundlesFold
import MiniRustLean.Library.MapAdaptor
import MiniRustLean.Library.MapForEach
import MiniRustLean.Proof.RefCallIn
/-!
# The closure of `Iterator::sum`, and the sum

`sumFrom g i j` is `g i + … + g (i + j - 1)`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure `|a, x| a + x` of `Iterator::sum`**, for `u64` and `usize`, without overflow. -/
theorem sumCallU64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SumCall.Names) (hb : SumCall.Body prog ns .Unsigned) (hp : SumCall.Ptrs fp ns) (a x : Int) (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : a + x < 18446744073709551616) (pre : List Allocation) :
    FoldClosureTo o prog gp fp vp ns.sum__closure_0_ 0 1 ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ [] (u64Bytes a).toList (u64Bytes x).toList pre (u64Bytes (a + x)).toList [] pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, SumCall.sum__closure_0_ ns .Unsigned, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (([] : Bytes) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_eq_self_of_getElem? hE1
  rw [hset]
  replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
  have hrke : ke ≠ r := hrl0.2
  have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
  clear hset hkel hke
  generalize pre ++ L ++ L2 = A0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  simp only [List.length_nil, List.nil_append] at *
  minirust_facts
  simp only [callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- **The closure `|a, x| a + x` of `Iterator::sum`**, for `i64`, without overflow. -/
theorem sumCallI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SumCall.Names) (hb : SumCall.Body prog ns .Signed) (hp : SumCall.Ptrs fp ns) (a x : Int) (ha : I64 a) (hx : I64 x) (hs : I64 (a + x)) (pre : List Allocation) :
    FoldClosureTo o prog gp fp vp ns.sum__closure_0_ 0 1 ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ [] (i64Bytes a) (i64Bytes x) pre (i64Bytes (a + x)) [] pre := by
  obtain ⟨ha0, ha1⟩ := I64.bounds ha
  obtain ⟨hx0, hx1⟩ := I64.bounds hx
  obtain ⟨hs0, hs1⟩ := I64.bounds hs
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, SumCall.sum__closure_0_ ns .Signed, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (([] : Bytes) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_eq_self_of_getElem? hE1
  rw [hset]
  replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
  have hrke : ke ≠ r := hrl0.2
  have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
  clear hset hkel hke
  generalize pre ++ L ++ L2 = A0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  simp only [List.length_nil, List.nil_append] at *
  minirust_facts
  simp only [callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

/-- `g i + g (i + 1) + …`, `j` terms. -/
def sumFrom (g : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | i, j + 1 => g i + sumFrom g (i + 1) j

theorem sumFrom_nonneg {g : Nat → Int} (h : ∀ i, 0 ≤ g i) : ∀ j i, 0 ≤ sumFrom g i j
  | 0, _ => Int.le_refl _
  | j + 1, i => Int.add_nonneg (h i) (sumFrom_nonneg h j (i + 1))

/-- `sumFrom` as the sum of a list. -/
theorem sumFrom_eq (g : Nat → Int) : ∀ j i, sumFrom g i j = ((List.range j).map fun t => g (i + t)).sum
  | 0, _ => rfl
  | j + 1, i => by
    rw [sumFrom, sumFrom_eq g j (i + 1), List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    congr 2
    exact List.map_congr_left fun t _ => by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega

/-- **The calls of `sum`'s closure** over a range: from `a`, the sum of the `j` numbers `i`, `i + 1`, …. -/
theorem sumRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SumCall.Names) (hb : SumCall.Body prog ns .Unsigned) (hp : SumCall.Ptrs fp ns) (pre : List Allocation) :
    ∀ (j i : Nat) (a : Int), 0 ≤ a → a + sumFrom (fun t => (t : Int)) i j < 18446744073709551616 →
      FoldRow o prog gp fp vp (fun _ => True) ns.sum__closure_0_ 0 1 ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ (fun i => (u64Bytes i).toList)
        (u64Bytes (a + sumFrom (fun t => (t : Int)) i j)).toList [] pre j i (u64Bytes a).toList [] pre
  | 0, i, a, _, _ => ⟨by simp only [sumFrom, Int.add_zero], rfl, rfl⟩
  | j + 1, i, a, h0, h => by
    have hn := sumFrom_nonneg (g := fun t => (t : Int)) (fun t => Int.natCast_nonneg t) j (i + 1)
    simp only [sumFrom, ← Int.add_assoc] at h ⊢
    refine ⟨trivial, ⟨_, TypedAt.int pre (Entry.encodeInt_u64 (Int.natCast_nonneg i) (by omega)) (by decide)⟩, _, _, pre, sumCallU64 o prog gp fp vp ns hb hp a i h0 (Int.natCast_nonneg i) (by omega) pre,
      ⟨_, TypedAt.int pre (Entry.encodeInt_u64 (by omega) (by omega)) (by decide)⟩, rfl, ?_⟩
    exact sumRow o prog gp fp vp ns hb hp pre j (i + 1) (a + i) (by omega) h

/-- The 8 bytes of a zero. -/
def zero8 : Bytes := [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none]

/-- `v` is a value of `i64` or of `u64` (`usize`). -/
def IntIn : Signedness → Int → Prop
  | .Unsigned, v => 0 ≤ v ∧ v < 18446744073709551616
  | .Signed, v => I64 v

/-- Its 8 bytes. -/
def intBytes : Signedness → Int → Bytes
  | .Unsigned, v => (u64Bytes v).toList
  | .Signed, v => i64Bytes v

theorem intBytes_length : ∀ (sg : Signedness) (v : Int), (intBytes sg v).length = 8
  | .Unsigned, _ => rfl
  | .Signed, _ => rfl

theorem intBytes_zero : ∀ sg : Signedness, intBytes sg 0 = zero8
  | .Unsigned => rfl
  | .Signed => rfl

theorem IntIn.typed {v : Int} (pre : List Allocation) : ∀ {sg : Signedness}, IntIn sg v → TypedAt pre (.Int ⟨sg, 8⟩) (.Int v) (intBytes sg v)
  | .Unsigned, h => TypedAt.int pre (Entry.encodeInt_u64 h.1 h.2) (by decide)
  | .Signed, h => TypedAt.int pre (encodeInt_i64 h) (by decide)

/-- `g i + g (i + 1) + …`, `j` terms, from the end. -/
theorem sumFrom_succ (g : Nat → Int) : ∀ (j i : Nat), sumFrom g i (j + 1) = sumFrom g i j + g (i + j)
  | 0, i => by simp only [sumFrom, Nat.add_zero]; omega
  | j + 1, i => by
    have h := sumFrom_succ g j (i + 1)
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e] at h
    calc sumFrom g i (j + 1 + 1) = g i + sumFrom g (i + 1) (j + 1) := rfl
      _ = g i + sumFrom g (i + 1) j + g (i + (j + 1)) := by rw [h]; omega
      _ = sumFrom g i (j + 1) + g (i + (j + 1)) := rfl

/-- The closure of `sum`, for every integer type of 8 bytes. -/
theorem sumCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SumCall.Names) : ∀ (sg : Signedness) (_ : SumCall.Body prog ns sg) (_ : SumCall.Ptrs fp ns) (a x : Int) (_ : IntIn sg a) (_ : IntIn sg x)
    (_ : IntIn sg (a + x)) (pre : List Allocation),
    FoldClosureTo o prog gp fp vp ns.sum__closure_0_ 0 1 ⟨.Int ⟨sg, 8⟩, 8, 8⟩ ⟨.Int ⟨sg, 8⟩, 8, 8⟩ [] (intBytes sg a) (intBytes sg x) pre (intBytes sg (a + x)) [] pre
  | .Unsigned, hb, hp, a, x, ha, hx, hs, pre => sumCallU64 o prog gp fp vp ns hb hp a x ha.1 hx.1 hs.2 pre
  | .Signed, hb, hp, a, x, ha, hx, hs, pre => sumCallI64 o prog gp fp vp ns hb hp a x ha hx hs pre

end MiniRust.Library
