import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Bytes

/-!
# `<Range<usize> as Iterator>::next`, in every program

The summaries of `Range::<usize>::next` (bundle `RangeNext`, fn 20 of `rust/lib.json`): the
call that every `for i in a..b` loop over `usize` makes once per iteration. They hold in every
program `prog` whose functions contain the bundle (`RangeNext.Body prog ns`) and whose function
pointers are the bundle's (`RangeNext.Ptrs fp ns`), for any caller (the summary form of
`Proof/Call.lean`, composed by `minirust_call`).

`self : &mut Range<usize>` points to allocation `kx` (of any kind) at offset 0, which holds the
range `start..end` as two `usize` (`start` at 0, `end` at 8). The result `Option<usize>` is 16
bytes: the tag (`0` for `None`, `1` for `Some`) at 0, the value at 8.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `Range::<usize>::next`'s frame right after the `Call` (block 2 is the function's start
block): the return place `x0` (16 bytes) and the argument `self` at `x1`, allocations `k` and
`k + 1`. -/
def rangeNextFrame (ns : RangeNext.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RangeNext.range_next ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`Range::<usize>::next` on a non-empty range** (`start < end`): the call returns
`Some(start)` in the caller's return place `r`, the range becomes `start + 1..end`, every other
allocation of the caller is unchanged, and the callee's own allocations are dead. -/
theorem rangeNext_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNext.Names) (hb : RangeNext.Body prog ns) (hp : RangeNext.Ptrs fp ns)
    (s e : Int) (hs : 0 ≤ s) (he' : e < 18446744073709551616) (hse : s < e) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ →
      ax % 8 = 0 → 0 < ax → ax + 16 < 18446744073709551616 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx ⟨u64Bytes (s + 1) ++ u64Bytes e, ax, 8, kd, true, ()⟩) r raddr 8
          (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rangeNextFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hx0 hx1 hx2 hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, rangeNextFrame, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append] at hX hX' ⊢
  repeat minirust_step
  minirust_return

/-- **`Range::<usize>::next` on an empty range** (`end ≤ start`): the call returns `None` (tag
`0`, the other 8 bytes uninitialized) in the caller's return place `r`, every other allocation
of the caller is unchanged (the range too), and the callee's own allocations are dead. -/
theorem rangeNext_none (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeNext.Names) (hb : RangeNext.Body prog ns) (hp : RangeNext.Ptrs fp ns)
    (s e : Int) (hs' : s < 18446744073709551616) (he : 0 ≤ e) (hse : e ≤ s) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 16 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 16 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 16 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ →
      ax % 8 = 0 → 0 < ax → ax + 16 < 18446744073709551616 → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (rangeNextFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hx0 hx1 hx2 hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨u64Bytes s ++ u64Bytes e, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ :=
    RetSlot.elim16 hslot
  simp only [soloMachine, rangeNextFrame, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append, Array.replicate, List.replicate_succ,
    List.replicate_zero] at hX hX' ⊢
  repeat minirust_step
  minirust_return

end MiniRust.Library
