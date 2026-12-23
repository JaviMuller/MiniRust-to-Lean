import MiniRustLean.Library.BundlesInt

/-!
# `==` and `!=` of `Option`s of integers

`<Option<u64> as PartialEq>::{eq, ne}`, for `Option<usize>` too: the options at any offsets of any allocations, which may be the same.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- **`<Option<u64> as PartialEq>::eq(&self, other)`**. -/
theorem optU64Eq_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64Eq.Names) (hb : OptU64Eq.Body prog ns) (hp : OptU64Eq.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (x y : Option Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ (optU64Bytes x).toList ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 16 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ (optU64Bytes y).toList ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 16 + dry.length) →
      ky ≠ r →
      (∀ v, x = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      (∀ v, y = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if x = y then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (OptU64Eq.Option_eq ns) 10 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry x y hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases x with _ | v <;> rcases y with _ | w
  · clear g0
    clear g1
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.some.injEq, reduceCtorEq, if_true, if_false] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · clear g0
    obtain ⟨g4, g5⟩ := g1 w rfl
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.some.injEq, reduceCtorEq, if_true, if_false] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · obtain ⟨g2, g3⟩ := g0 v rfl
    clear g1
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.some.injEq, reduceCtorEq, if_true, if_false] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · obtain ⟨g2, g3⟩ := g0 v rfl
    obtain ⟨g4, g5⟩ := g1 w rfl
    by_cases h : v = w
    · subst h
      simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.some.injEq, reduceCtorEq, if_true, if_false] at *
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24 then (first | minirust_return_eq | minirust_exit)
    · simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.some.injEq, reduceCtorEq, if_true, if_false] at *
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<Option<u64> as PartialEq>::ne(&self, other)`**. -/
theorem optU64Ne_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64Ne.Names) (hb : OptU64Ne.Body prog ns) (hp : OptU64Ne.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (x y : Option Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ (optU64Bytes x).toList ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 16 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ (optU64Bytes y).toList ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 16 + dry.length) →
      ky ≠ r →
      (∀ v, x = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      (∀ v, y = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if x ≠ y then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (OptU64Ne.Option_ne ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry x y hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hlx : (optU64Bytes x).toList.length = 16 := by cases x <;> rfl
  have hly : (optU64Bytes y).toList.length = 16 := by cases y <;> rfl
  have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 =>
    optU64Eq_summary o prog gp fp vp ns.OptU64Eq h_OptU64Eq p_OptU64Eq pre k r raddr x0 x1 x2 acc cf callers nb ub c out
      kx ax alx kdx dlx drx ky ay aly kdy dly dry x y e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 g0 g1
  generalize (optU64Bytes x).toList = X at *
  generalize (optU64Bytes y).toList = Y at *
  by_cases h : x = y
  · have hr0 : (if x = y then (1 : UInt8) else 0) = 1 := if_pos h
    have hr1 : (if x ≠ y then (1 : UInt8) else 0) = 0 := by simp [h]
    rw [hr1]
    rw [hr0] at hC
    clear h hr0 hr1 g0 g1
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_call_at [OptU64Eq.Option_eq] hC entering 3
    minirust_run 24 then minirust_return_eq
  · have hr0 : (if x = y then (1 : UInt8) else 0) = 0 := if_neg h
    have hr1 : (if x ≠ y then (1 : UInt8) else 0) = 1 := by simp [h]
    rw [hr1]
    rw [hr0] at hC
    clear h hr0 hr1 g0 g1
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_call_at [OptU64Eq.Option_eq] hC entering 3
    minirust_run 24 then minirust_return_eq

end MiniRust.Library
