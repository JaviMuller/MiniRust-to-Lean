import MiniRustLean.Library.CopyShim

/-!
# `ptr::copy_nonoverlapping::<T>` and `<*const T>::copy_to_nonoverlapping`, for every `T`

`ptr::copy_nonoverlapping::<T>(src, dst, count)` (generic bundle `CopyNonoverlapping`, `rust/vec3.json` fn 418, 427,
436) skips its precondition check and calls the shim. `src.copy_to_nonoverlapping(dst, count)` (generic bundle `CopyToNonoverlapping`, `rust/vec3.json` fn 362, 370, 377)
calls `ptr::copy_nonoverlapping::<T>`, whose precondition check is skipped (`check_language_ub` returns `false` in
MiniRust's `minimize`), and that calls the `copy_nonoverlapping` shim (`copyShim_summary`, `Library/CopyShim.lean`).
`slice::to_vec` copies the slice with it.
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.ElemAlign

-- `ptr::copy_nonoverlapping::<T>(src, dst, count)`: the precondition check (skipped), then the shim.
minirust_generic_library CopyNonoverlapping from "rust/vec3.json" fn 418 also 427, 436 uses CopyShim

/-- `copy_nonoverlapping`'s frame right after the `Call` (block 8 is its start block): the
return place (`()`) and the arguments `self`, `dest`, `count` at `x0` to `x3`. -/
def copyNonoverlappingFrame (ns : CopyNonoverlapping.Names) (sz al : Nat) (M : Int) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CopyNonoverlapping.ptr_copy_nonoverlapping ns sz al M
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨8⟩
    next_stmt := 0
    extra := () }

/-- **`ptr::copy_nonoverlapping::<T>(src, dst, cnt)`**, `0 < cnt ≤ M`: as
`copyShim_summary`, the `sz * cnt` bytes `S` at `src` copied over the `sz * cnt` bytes `T` at `dst`
(non-overlapping ranges of different allocations), the result `()` in the return slot `r`. -/
theorem copyNonoverlapping_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyNonoverlapping.Body prog ns sz al M)
    (hp : CopyNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      (sa + sl.length) % al = 0 → LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      (ad + tl.length) % al = 0 → LocalAddr ad 1 (tl.length + T.length + tr.length) →
      ks ≠ kd → r ≠ kd →
      (ad + tl.length + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad + tl.length) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyNonoverlappingFrame ns sz al M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl hsl has hT hTl htl had hsd hrd hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  minirust_facts
  simp only [soloMachine, copyNonoverlappingFrame, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyShim.shim_CopyNonOverlapping_i64_]
  minirust_call' (copyShim_summary o prog gp fp vp ns.CopyShim M sz al h_CopyShim p_CopyShim hsz hal cnt hc hc' hcs) entering 4
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_exit


-- `<*const T>::copy_to_nonoverlapping(self, dest, count)`, with `ptr::copy_nonoverlapping::<T>`.
minirust_generic_library CopyToNonoverlapping from "rust/vec3.json" fn 362 also 370, 377 uses CopyNonoverlapping

/-- `copy_to_nonoverlapping`'s frame right after the `Call` (block 2 is its start block): the
return place (`()`) and the arguments `self`, `dest`, `count` at `x0` to `x3`. -/
def copyToNonoverlappingFrame (ns : CopyToNonoverlapping.Names) (sz al : Nat) (M : Int) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CopyToNonoverlapping.const_ptr_copy_to_nonoverlapping ns sz al M
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<*const T>::copy_to_nonoverlapping(src, dst, cnt)`**, `0 < cnt ≤ M`: as
`copyShim_summary`, the `sz * cnt` bytes `S` at `src` copied over the `sz * cnt` bytes `T` at `dst`
(non-overlapping ranges of different allocations), the result `()` in the return slot `r`. -/
theorem copyToNonoverlapping_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyToNonoverlapping.Names) (sz al : Nat) (M : Int) (hb : CopyToNonoverlapping.Body prog ns sz al M)
    (hp : CopyToNonoverlapping.Ptrs fp ns) (hsz : 0 < sz) (hal : ElemAlign al)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ M) (hcs : sz * cnt < 9223372036854775808) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (ald : Nat) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ → S.length = sz * cnt →
      (sa + sl.length) % al = 0 → LocalAddr sa 1 (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, ald, kkd, true, ()⟩ → T.length = sz * cnt →
      (ad + tl.length) % al = 0 → LocalAddr ad 1 (tl.length + T.length + tr.length) →
      ks ≠ kd → r ≠ kd →
      (ad + tl.length + sz * cnt ≤ sa + sl.length ∨ sa + sl.length + sz * cnt ≤ ad + tl.length) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, ald, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyToNonoverlappingFrame ns sz al M k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa als kks sl S sr kd ad ald kkd tl T tr
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl hsl has hT hTl htl had hsd hrd hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hcs0 : 0 < cnt * (sz : Int) := Int.mul_pos (by omega) (by omega)
  have hcomm : cnt * (sz : Int) = sz * cnt := Int.mul_comm _ _
  have hc64 : cnt < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ cnt by omega)
    omega
  minirust_facts
  simp only [soloMachine, copyToNonoverlappingFrame, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyNonoverlapping.ptr_copy_nonoverlapping]
  minirust_call' (copyNonoverlapping_summary o prog gp fp vp ns.CopyNonoverlapping sz al M h_CopyNonoverlapping p_CopyNonoverlapping hsz hal cnt hc hc' hcs) entering 4
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_exit

end MiniRust.Library
