import MiniRustLean.Library.BundlesInt

/-!
# Comparisons of integers, `clone` and `default`

`Ord::{max, min, cmp}`, `PartialEq::eq` of `i64` and `&i64`, `PartialOrd::{lt, le}` of `&i64`, `Clone::clone` and
`Default::default` of `i64`. The integers behind references are at any offset of any allocations, which may be the same.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt

/-- **`<i64 as Ord>::max(a, b)`**. -/
theorem i64Max_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Max.Names) (hb : I64Max.Body prog ns) (hp : I64Max.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (max a b)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes b).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64Max.i64_max ns) 13 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a b hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  by_cases h : b < a
  · rw [Int.max_eq_left (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [Int.max_eq_right (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<u64 as Ord>::max(a, b)`**. -/
theorem u64Max_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64Max.Names) (hb : U64Max.Body prog ns) (hp : U64Max.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      0 ≤ a →
      a < 18446744073709551616 →
      0 ≤ b →
      b < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (max a b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes b), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (U64Max.u64_max ns) 13 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a b hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  by_cases h : b < a
  · rw [Int.max_eq_left (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [Int.max_eq_right (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<u64 as Ord>::min(a, b)`**. -/
theorem u64Min_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64Min.Names) (hb : U64Min.Body prog ns) (hp : U64Min.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      0 ≤ a →
      a < 18446744073709551616 →
      0 ≤ b →
      b < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (min a b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes b), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (U64Min.u64_min ns) 13 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a b hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  by_cases h : b < a
  · rw [Int.min_eq_right (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [Int.min_eq_left (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<i64 as Ord>::cmp(&self, other)`**: `Less` is the byte -1 (255), `Equal` 0, `Greater` 1. -/
theorem i64Cmp_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Cmp.Names) (hb : I64Cmp.Body prog ns) (hp : I64Cmp.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a < b then 255 else if a = b then 0 else 1) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64Cmp.impls_cmp ns) 1 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases Int.lt_trichotomy a b with h | h | h
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg (by omega), if_pos h]
    subst h
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg (by omega), if_neg (by omega)]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<i64 as Clone>::clone(&self)`**, the integer at any offset of any allocation. -/
theorem i64Clone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Clone.Names) (hb : I64Clone.Body prog ns) (hp : I64Clone.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes a).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (I64Clone.impls_clone ns) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax alx kdx dlx drx a hk hslot hr h0 h1 hXx hdlx haxx hrx g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<i64 as Default>::default()`** is 0. -/
theorem i64Default_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Default.Names) (hb : I64Default.Body prog ns) (hp : I64Default.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩])
          acc (callFrame0 (I64Default.i64_default ns) 1 k x0 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 acc cf callers nb ub c out hk hslot hr h0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<i64 as PartialEq>::eq(&self, other)`**. -/
theorem i64Eq_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64Eq.Names) (hb : I64Eq.Body prog ns) (hp : I64Eq.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a = b then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64Eq.impls_eq ns) 1 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  by_cases h : a = b
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<&i64 as PartialEq>::eq(&self, other)`**: the arguments point to references, to `a` and `b`. -/
theorem i64RefEq_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64RefEq.Names) (hb : I64RefEq.Body prog ns) (hp : I64RefEq.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (ku : Nat) (au : Int) (alu : Align) (kdu : AllocationKind) (dlu dru : List (AbstractByte BasicProvenance))
      (kv : Nat) (av : Int) (alv : Align) (kdv : AllocationKind) (dlv drv : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      pre[ku]? = some ⟨(dlu ++ ptrBytes kx (ax + dlx.length) ++ dru).toArray, au, alu, kdu, true, ()⟩ →
      dlu.length % 8 = 0 →
      BoxAddr au (dlu.length + 8 + dru.length) →
      ku ≠ r →
      pre[kv]? = some ⟨(dlv ++ ptrBytes ky (ay + dly.length) ++ drv).toArray, av, alv, kdv, true, ()⟩ →
      dlv.length % 8 = 0 →
      BoxAddr av (dlv.length + 8 + drv.length) →
      kv ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a = b then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ku (au + dlu.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kv (av + dlv.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64RefEq.impls_eq ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry ku au alu kdu dlu dru kv av alv kdv dlv drv a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry hXu hdlu haxu hru hXv hdlv haxv hrv g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  by_cases h : a = b
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<&i64 as PartialOrd>::lt(&self, other)`**: the arguments point to references, to `a` and `b`. -/
theorem i64RefLt_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64RefLt.Names) (hb : I64RefLt.Body prog ns) (hp : I64RefLt.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (ku : Nat) (au : Int) (alu : Align) (kdu : AllocationKind) (dlu dru : List (AbstractByte BasicProvenance))
      (kv : Nat) (av : Int) (alv : Align) (kdv : AllocationKind) (dlv drv : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      pre[ku]? = some ⟨(dlu ++ ptrBytes kx (ax + dlx.length) ++ dru).toArray, au, alu, kdu, true, ()⟩ →
      dlu.length % 8 = 0 →
      BoxAddr au (dlu.length + 8 + dru.length) →
      ku ≠ r →
      pre[kv]? = some ⟨(dlv ++ ptrBytes ky (ay + dly.length) ++ drv).toArray, av, alv, kdv, true, ()⟩ →
      dlv.length % 8 = 0 →
      BoxAddr av (dlv.length + 8 + drv.length) →
      kv ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a < b then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ku (au + dlu.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kv (av + dlv.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64RefLt.impls_lt ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry ku au alu kdu dlu dru kv av alv kdv dlv drv a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry hXu hdlu haxu hru hXv hdlv haxv hrv g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  by_cases h : a < b
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<&i64 as PartialOrd>::le(&self, other)`**: the arguments point to references, to `a` and `b`. -/
theorem i64RefLe_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64RefLe.Names) (hb : I64RefLe.Body prog ns) (hp : I64RefLe.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (ku : Nat) (au : Int) (alu : Align) (kdu : AllocationKind) (dlu dru : List (AbstractByte BasicProvenance))
      (kv : Nat) (av : Int) (alv : Align) (kdv : AllocationKind) (dlv drv : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ i64Bytes a ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      pre[ku]? = some ⟨(dlu ++ ptrBytes kx (ax + dlx.length) ++ dru).toArray, au, alu, kdu, true, ()⟩ →
      dlu.length % 8 = 0 →
      BoxAddr au (dlu.length + 8 + dru.length) →
      ku ≠ r →
      pre[kv]? = some ⟨(dlv ++ ptrBytes ky (ay + dly.length) ++ drv).toArray, av, alv, kdv, true, ()⟩ →
      dlv.length % 8 = 0 →
      BoxAddr av (dlv.length + 8 + drv.length) →
      kv ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if a ≤ b then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ku (au + dlu.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kv (av + dlv.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64RefLe.impls_le ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry ku au alu kdu dlu dru kv av alv kdv dlv drv a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry hXu hdlu haxu hru hXv hdlv haxv hrv g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  by_cases h : a ≤ b
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

end MiniRust.Library
