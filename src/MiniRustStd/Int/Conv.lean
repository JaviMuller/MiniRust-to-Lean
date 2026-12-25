import MiniRustStd.Bundles.Int
import MiniRustStd.Common
import MiniRustTools.Types.Literals

/-!
# Conversions between integer types

`u16::from(u8)`, `char::from(u8)`, `u8::try_from(i64)`, `u32::try_from(u64)`, and the `unwrap` of the two `Result`s. A `u8` is
`byteOf`, a `char` the four bytes of its code. A `Result<u8, TryFromIntError>` is two bytes, the tag (0 for `Ok`) and the value;
a `Result<u32, _>` the tag, three bytes of padding and the value.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

/-- **`<u16 as From<u8>>::from`**. -/
theorem u16FromU8_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U16FromU8.Names) (hb : U16FromU8.Body prog ns) (hp : U16FromU8.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 2 2 →
      LocalAddr raddr 2 2 →
      LocalAddr x0 2 2 →
      LocalAddr x1 1 1 →
      0 ≤ a →
      a < 256 →
      Reaches o (CallExit prog gp fp vp pre r raddr 2 #[byteOf a, .Init 0 none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 2 .Uninit, x0, 2, .Stack, true, ()⟩,
                   ⟨#[byteOf a], x1, 1, .Stack, true, ()⟩])
          acc (callFrame1 (U16FromU8.num_from ns) 11 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, hrl, hR, hR'⟩ := hslot.elim2
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<char as From<u8>>::from`**: the character of the code, as its four bytes. -/
theorem charFromU8_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CharFromU8.Names) (hb : CharFromU8.Body prog ns) (hp : CharFromU8.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 4 4 →
      LocalAddr raddr 4 4 →
      LocalAddr x0 4 4 →
      LocalAddr x1 1 1 →
      0 ≤ a →
      a < 256 →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (i32Bytes a) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨#[byteOf a], x1, 1, .Stack, true, ()⟩])
          acc (callFrame1 (CharFromU8.convert_from ns) 1 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<u8 as TryFrom<i64>>::try_from(a)`**: `Ok(a)` for a byte, else `Err` (its kind 3 for a negative `a`, 2 for one too large). -/
theorem u8TryFromI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U8TryFromI64.Names) (hb : U8TryFromI64.Body prog ns) (hp : U8TryFromI64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 2 1 →
      LocalAddr raddr 1 2 →
      LocalAddr x0 1 2 →
      LocalAddr x1 8 8 →
      I64_MIN ≤ a →
      a < TWO_POW_63 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (if a < 0 then #[.Init 1 none, .Init 3 none] else if 255 < a then #[.Init 1 none, .Init 2 none] else #[.Init 0 none, byteOf a]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 2 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(i64Bytes a).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (U8TryFromI64.num_try_from ns) 7 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, hrl, hR, hR'⟩ := hslot.elim2
  by_cases h : a < 0
  · rw [if_pos h]
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24 then (first | minirust_return_eq | minirust_exit)
  · rw [if_neg h]
    by_cases h' : 255 < a
    · rw [if_pos h']
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24 then (first | minirust_return_eq | minirust_exit)
    · rw [if_neg h']
      minirust_facts
      simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`<u32 as TryFrom<u64>>::try_from(a)`** for `a < 2^32`: `Ok(a)`. -/
theorem u32TryFromU64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : U32TryFromU64.Names) (hb : U32TryFromU64.Body prog ns) (hp : U32TryFromU64.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 8 4 →
      LocalAddr raddr 4 8 →
      LocalAddr x0 4 8 →
      LocalAddr x1 8 8 →
      0 ≤ a →
      a < U32_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (#[.Init 0 none, .Uninit, .Uninit, .Uninit] ++ i32Bytes a) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (U32TryFromU64.num_try_from ns) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`Result::<u8, TryFromIntError>::unwrap(Ok(a))`** returns `a`. `Err` panics and has no summary. -/
theorem resU8Unwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ResU8Unwrap.Names) (hb : ResU8Unwrap.Body prog ns) (hp : ResU8Unwrap.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 1 2 →
      0 ≤ a →
      a < 256 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[byteOf a] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨#[.Init 0 none, byteOf a], x1, 1, .Stack, true, ()⟩])
          acc (callFrame1 (ResU8Unwrap.Result_unwrap ns) 6 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

/-- **`Result::<u32, TryFromIntError>::unwrap(Ok(a))`** returns `a`. -/
theorem resU32Unwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ResU32Unwrap.Names) (hb : ResU32Unwrap.Body prog ns) (hp : ResU32Unwrap.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (a : Int),
      pre.length = k →
      RetSlot pre r raddr 4 4 →
      LocalAddr raddr 4 4 →
      LocalAddr x0 4 4 →
      LocalAddr x1 4 8 →
      0 ≤ a →
      a < U32_MOD →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (i32Bytes a) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩,
                   ⟨(#[.Init 0 none, .Uninit, .Uninit, .Uninit] ++ i32Bytes a), x1, 4, .Stack, true, ()⟩])
          acc (callFrame1 (ResU32Unwrap.Result_unwrap ns) 6 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out a hk hslot hr h0 h1 g0 g1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  minirust_facts
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
  minirust_run 24 then (first | minirust_return_eq | minirust_exit)

end MiniRust.Library
