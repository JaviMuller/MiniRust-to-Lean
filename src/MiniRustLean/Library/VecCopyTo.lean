import MiniRustLean.Library.VecCopy

/-!
# `<*const i64>::copy_to_nonoverlapping`, in every program

`src.copy_to_nonoverlapping(dst, count)` (bundle `CopyToNonoverlappingI64`, fn 210 of
`rust/vec2.json`) calls `ptr::copy_nonoverlapping::<i64>`, whose precondition check is skipped
(`check_language_ub` returns `false` in MiniRust's `minimize`), and that calls the
`copy_nonoverlapping` shim (`copyI64_summary`, `Library/VecCopy.lean`). `slice::to_vec` copies the
slice with it.
-/

namespace MiniRust.Library
open MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Field MiniRust.Simps.Sublist

minirust_library CopyToNonoverlappingI64 from "rust/vec2.json" fn 210 uses CopyI64

/-- `copy_to_nonoverlapping`'s frame right after the `Call` (block 2 is its start block): the
return place (`()`) and the arguments `self`, `dest`, `count` at `x0` to `x3`. -/
def copyToNonoverlappingI64Frame (ns : CopyToNonoverlappingI64.Names) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := CopyToNonoverlappingI64.const_ptr_copy_to_nonoverlapping ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<*const i64>::copy_to_nonoverlapping(src, dst, cnt)`**, `0 < cnt < 2^60`: as
`copyI64_summary`, the `8 * cnt` bytes `S` at `src` copied over the `8 * cnt` bytes `T` at `dst`
(non-overlapping ranges of different allocations), the result `()` in the return slot `r`. -/
theorem copyToNonoverlappingI64_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CopyToNonoverlappingI64.Names) (hb : CopyToNonoverlappingI64.Body prog ns)
    (hp : CopyToNonoverlappingI64.Ptrs fp ns)
    (cnt : Int) (hc : 0 < cnt) (hc' : cnt ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (kks : AllocationKind) (sl S sr : List (AbstractByte BasicProvenance))
      (kd : Nat) (ad : Int) (kkd : AllocationKind) (tl T tr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 → 0 < x0 → x0 < 18446744073709551616 →
      LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, 8, kks, true, ()⟩ → S.length = 8 * cnt →
      sl.length % 8 = 0 → BoxAddr sa (sl.length + S.length + sr.length) →
      pre[kd]? = some ⟨(tl ++ T ++ tr).toArray, ad, 8, kkd, true, ()⟩ → T.length = 8 * cnt →
      tl.length % 8 = 0 → BoxAddr ad (tl.length + T.length + tr.length) →
      ks ≠ kd → r ≠ kd →
      (ad + tl.length + 8 * cnt ≤ sa + sl.length ∨ sa + sl.length + 8 * cnt ≤ ad + tl.length) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kd ⟨(tl ++ (S ++ tr)).toArray, ad, 8, kkd, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks (sa + sl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kd (ad + tl.length)).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes cnt, x3, 8, .Stack, true, ()⟩])
          acc (copyToNonoverlappingI64Frame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out
          c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ks sa kks sl S sr kd ad kkd tl T tr
    hk hslot hr hr' h0 h0' h1 h2 h3 hS hSl hsl has hT hTl htl had hsd hrd hov
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [soloMachine, copyToNonoverlappingI64Frame, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [CopyI64.shim_CopyNonOverlapping_i64_]
  minirust_call' (copyI64_summary o prog gp fp vp ns.CopyI64 h_CopyI64 p_CopyI64 cnt hc hc') entering 4
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_exit

end MiniRust.Library
