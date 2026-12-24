import MiniRustLean.Proof.Tidy
import MiniRustLean.Library.BundlesFold
import MiniRustLean.Library.IntOps2
import MiniRustLean.Proof.RefCallIn
/-!
# The closure of `Iterator::max` on `i64`s

It gives the greater one.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

/-- **The closure of `Iterator::max` on `i64`s**: the greater of the two. -/
theorem maxValCallI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MaxByValCall.Names) (hb : MaxByValCall.Body prog ns) (hp : MaxByValCall.Ptrs fp ns) (pre : List Allocation) (x y : Int) (hx : I64 x) (hy : I64 y) :
    FoldClosureTo o prog gp fp vp ns.cmp___closure_0_ 0 1 ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ [] (i64Bytes x) (i64Bytes y) pre (i64Bytes (if y < x then x else y)) [] pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, MaxByValCall.cmp___closure_0_ ns, _, _, _, rfl, by assumption, ?_⟩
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
  obtain ⟨hx1, hx2⟩ := I64.bounds hx
  obtain ⟨hy1, hy2⟩ := I64.bounds hy
  rcases Int.lt_trichotomy x y with hxy | hxy | hxy
  all_goals
    (try subst hxy)
    first
    | rw [if_pos (by omega)]
    | rw [if_neg (by omega)]
    minirust_facts
    simp only [callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
    minirust_walk_to []
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

end MiniRust.Library
