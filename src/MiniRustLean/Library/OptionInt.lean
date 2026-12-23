import MiniRustLean.Library.BundlesInt

/-!
# `Option`s of integers

`unwrap` of a `Some` (`u64`, `i64`), `is_some`, `is_none` of `Option<u64>`, which is `Option<usize>` too. An
option is `optU64Bytes` (`IntOps2.lean`) or `optI64Bytes` (`BundlesInt.lean`); a function that takes a reference finds it at
any offset `dlx.length` of any allocation `kx`: a local, a field, an element. `unwrap_or` is in `IntOps2.lean`; `Option<&i64>::unwrap`
is `optRefUnwrap_summary` (`Option.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- **`Option::<u64>::unwrap(Some(v))`** returns `v`. `None` panics and has no summary. -/
theorem optU64Unwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64Unwrap.Names) (hb : OptU64Unwrap.Body prog ns) (hp : OptU64Unwrap.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (v : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      0 ≤ v →
      v < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes v) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨optU64Bytes (some v), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptU64Unwrap.Option_unwrap ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out v hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`Option::<i64>::unwrap(Some(v))`** returns `v`. `None` panics and has no summary. -/
theorem optI64Unwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptI64Unwrap.Names) (hb : OptI64Unwrap.Body prog ns) (hp : OptI64Unwrap.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (v : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 16 →
      -9223372036854775808 ≤ v →
      v < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes v).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨optI64Bytes (some v), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptI64Unwrap.Option_unwrap ns) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out v hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`Option::<u64>::is_some(&self)`**, the option at any offset of any allocation. -/
theorem optU64IsSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64IsSome.Names) (hb : OptU64IsSome.Body prog ns) (hp : OptU64IsSome.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (x : Option Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dlx ++ (optU64Bytes x).toList ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 16 + drx.length) →
      kx ≠ r →
      (∀ v, x = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if x.isSome then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptU64IsSome.Option_is_some ns) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax alx kdx dlx drx x hk hslot hr h0 h1 hXx hdlx haxx hrx g0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases x with _ | v
  · clear g0
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.isSome] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · obtain ⟨g1, g2⟩ := g0 v rfl
    clear g0
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.isSome] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`Option::<u64>::is_none(&self)`**. -/
theorem optU64IsNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptU64IsNone.Names) (hb : OptU64IsNone.Body prog ns) (hp : OptU64IsNone.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (x : Option Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dlx ++ (optU64Bytes x).toList ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 16 + drx.length) →
      kx ≠ r →
      (∀ v, x = some v → 0 ≤ v ∧ v < 18446744073709551616) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if x.isNone then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptU64IsNone.Option_is_none ns) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax alx kdx dlx drx x hk hslot hr h0 h1 hXx hdlx haxx hrx g0
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases x with _ | v
  · clear g0
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.isSome] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · obtain ⟨g1, g2⟩ := g0 v rfl
    clear g0
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Option.isSome] at *
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)

end MiniRust.Library
