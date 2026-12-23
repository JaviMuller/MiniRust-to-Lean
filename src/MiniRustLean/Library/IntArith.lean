import MiniRustLean.Library.BundlesInt

/-!
# Arithmetic through references, `div_euclid`, `div_ceil`

The operators of `core` whose arguments are references (`a + &b`, `a += &b`, `&a % b`, `&a + b` and `&a + &b` of `u8`), for
arguments that neither overflow nor divide by 0 (those panic and have no summary), `i64::div_euclid` for a positive
divisor (Lean's `/`), and `u64::div_ceil`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- **`<i64 as Add<&i64>>::add(a, &b)`** without overflow. -/
theorem i64AddRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64AddRef.Names) (hb : I64AddRef.Body prog ns) (hp : I64AddRef.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[ky]? = some ⟨(dly ++ i64Bytes b ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      dly.length % 8 = 0 →
      BoxAddr ay (dly.length + 8 + dry.length) →
      ky ≠ r →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      -9223372036854775808 ≤ b →
      b < 9223372036854775808 →
      -9223372036854775808 ≤ a + b →
      a + b < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (a + b)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64AddRef.i64_add ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ky ay aly kdy dly dry a b hk hslot hr h0 h1 h2 hXy hdly haxy hry g0 g1 g2 g3 g4 g5
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<i64 as AddAssign<&i64>>::add_assign(&mut a, &b)`** without overflow; the two in different allocations. -/
theorem i64AddAssignRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64AddAssignRef.Names) (hb : I64AddAssignRef.Body prog ns) (hp : I64AddAssignRef.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (ky : Nat) (ay : Int) (aly : Align) (kdy : AllocationKind) (dly dry : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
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
      -9223372036854775808 ≤ a + b →
      a + b < 9223372036854775808 →
      kx ≠ ky →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dlx ++ i64Bytes (a + b) ++ drx).toArray, ax, alx, kdx, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 0 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64AddAssignRef.i64_add_assign ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx hXy hdly haxy hry g0 g1 g2 g3 g4 g5 g6
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then minirust_exit

/-- **`<&u64 as Rem<u64>>::rem(&a, b)`** for `b ≠ 0`. -/
theorem u64RefRem_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64RefRem.Names) (hb : U64RefRem.Body prog ns) (hp : U64RefRem.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dlx ++ (u64Bytes a).toList ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      dlx.length % 8 = 0 →
      BoxAddr ax (dlx.length + 8 + drx.length) →
      kx ≠ r →
      0 ≤ a →
      a < 18446744073709551616 →
      0 < b →
      b < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (a % b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes b), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (U64RefRem._u64_rem ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx a b hk hslot hr h0 h1 h2 hXx hdlx haxx hrx g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hq1 : a % b < b := Int.emod_lt_of_pos a (by omega)
  have hq0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hqt : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg (by omega)
  have hd0 : 0 ≤ a.tdiv b := Int.tdiv_nonneg (by omega) (by omega)
  have hd1 : a.tdiv b ≤ a := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; exact Int.ediv_le_self b (by omega)
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24
  all_goals (try rw [hqt]); minirust_return_eq

/-- **`<&u8 as Add<u8>>::add(&a, b)`** without overflow. -/
theorem u8RefAdd_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U8RefAdd.Names) (hb : U8RefAdd.Body prog ns) (hp : U8RefAdd.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance))
      (a b : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 8 →
      LocalAddr x2 1 1 →
      pre[kx]? = some ⟨(dlx ++ [byteOf a] ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      LocalAddr ax 1 (dlx.length + 1 + drx.length) →
      kx ≠ r →
      0 ≤ a →
      0 ≤ b →
      a + b < 256 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[byteOf (a + b)] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[byteOf b], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (U8RefAdd._u8_add ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx a b hk hslot hr h0 h1 h2 hXx haxx hrx g0 g1 g2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  simp only [byteOf] at *
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<&u8 as Add>::add(&a, &b)`** without overflow. -/
theorem u8RefAddRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U8RefAddRef.Names) (hb : U8RefAddRef.Body prog ns) (hp : U8RefAddRef.Ptrs fp ns) :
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
      pre[kx]? = some ⟨(dlx ++ [byteOf a] ++ drx).toArray, ax, alx, kdx, true, ()⟩ →
      LocalAddr ax 1 (dlx.length + 1 + drx.length) →
      kx ≠ r →
      pre[ky]? = some ⟨(dly ++ [byteOf b] ++ dry).toArray, ay, aly, kdy, true, ()⟩ →
      LocalAddr ay 1 (dly.length + 1 + dry.length) →
      ky ≠ r →
      0 ≤ a →
      0 ≤ b →
      a + b < 256 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[byteOf (a + b)] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dly.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (U8RefAddRef._u8_add ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax alx kdx dlx drx ky ay aly kdy dly dry a b hk hslot hr h0 h1 h2 hXx haxx hrx hXy haxy hry g0 g1 g2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  simp only [byteOf] at *
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`u64::div_ceil(a, b)`** for `b ≠ 0`: `a / b` rounded up. -/
theorem u64DivCeil_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U64DivCeil.Names) (hb : U64DivCeil.Body prog ns) (hp : U64DivCeil.Ptrs fp ns) :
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
      0 < b →
      b < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (a / b + if a % b = 0 then 0 else 1)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes b), x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (U64DivCeil.num_div_ceil ns) 6 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a b hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg (by omega) (by omega)
  have hm0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hm1 : a % b < b := Int.emod_lt_of_pos a (by omega)
  have hq1 : a / b ≤ a := Int.ediv_le_self b (by omega)
  have hdt : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hmt : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg (by omega)
  have hq2 : a % b ≠ 0 → a / b < a := by
    intro hne
    have hs := Int.emod_add_mul_ediv a b
    by_cases hb1 : b = 1
    · subst hb1; simp at hne
    · have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ b by omega) hq0; omega
  by_cases h : a % b = 0
  · rw [if_pos h]
    clear hq2
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    simp only [← hdt, ← hmt] at *
    minirust_run 24
    all_goals minirust_return_eq
  · rw [if_neg h]
    have hq3 := hq2 h
    clear hq2
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    simp only [← hdt, ← hmt] at *
    minirust_run 24
    all_goals minirust_return_eq

/-- **`i64::div_euclid(a, m)`** for `0 < m` is `a / m`, rounded down. -/
theorem i64DivEuclid_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : I64DivEuclid.Names) (hb : I64DivEuclid.Body prog ns) (hp : I64DivEuclid.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a m : Int),
      pre.length = k →
      RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 →
      LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      -9223372036854775808 ≤ a →
      a < 9223372036854775808 →
      0 < m →
      m < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (i64Bytes (a / m)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes m).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (I64DivEuclid.num_div_euclid ns) 11 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out a m hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨ht0, ht1⟩ := tdiv_bounds a m (by omega) (by omega) (by omega)
  have hr0 := Int.lt_tmod_of_pos a (show 0 < m by omega)
  have hr1 := Int.tmod_lt_of_pos a (show 0 < m by omega)
  have hq := ediv_of_tdiv a m (by omega)
  have ht2 := tdiv_sub_one_bounds a m (by omega) (by omega)
  by_cases h : a.tmod m < 0
  · rw [if_pos h] at hq
    have ht3 := ht2 h
    clear ht2
    rw [hq]
    by_cases hamin : a = -9223372036854775808
    case' pos => subst hamin
    all_goals
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24
    all_goals minirust_return_eq
  · rw [if_neg h] at hq
    clear ht2
    rw [hq]
    by_cases hamin : a = -9223372036854775808
    case' pos => subst hamin
    all_goals
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24
    all_goals minirust_return_eq

end MiniRust.Library
