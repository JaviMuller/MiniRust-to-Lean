import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.CallHeap
import MiniRustLean.Proof.Bytes

/-!
# `<Global as Allocator>::deallocate`, in every program

The free path of `Box` and `Vec`: `Global::deallocate` → `deallocate_impl` →
`deallocate_impl_runtime` → `dealloc_nonnull` → `__rust_dealloc`, which `minimize` turns into
MiniRust's `Deallocate` intrinsic (patch 11). Executed whole (≈90 steps, about 9 minutes): the
callees are short and each runs once.

The allocation `kh` must be a live heap allocation of the layout's size and alignment 8 (`Box`
and `Vec` of `i64`-aligned data); afterwards it is dead and the rest of memory is unchanged.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `<Global as Allocator>::deallocate`'s frame right after the `Call` (block 2 is its start
block): the return place `x0` (`()`), the arguments `self` at `x1`, `ptr` at `x2` and `layout`
at `x3`, allocations `k` to `k + 3`. -/
def globalDeallocateFrame (ns : GlobalDeallocate.Names) (k : Nat) (x0 x1 x2 x3 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := GlobalDeallocate.Global_deallocate ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`<Global as Allocator>::deallocate(&Global, ptr, layout)`** with `ptr` to the start of the
live heap allocation `kh` (data `d`, alignment 8) and `layout = (8, sz)`, `sz = d.length`: returns `()` with
`kh` dead; the callee's frame leaves only dead stack allocations. `&Global` is any non-null
pointer (a reference to a zero-sized type: `Box::drop` passes its own allocator field). -/
theorem globalDeallocate_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalDeallocate.Names) (hb : GlobalDeallocate.Body prog ns)
    (hp : GlobalDeallocate.Ptrs fp ns) (kh : Nat) (ah : Int)
    (d : List (AbstractByte BasicProvenance)) (sz : Nat) (hsz : d.length = sz) (hd0 : 0 < sz)
    (hd1 : sz < 4611686018427387904) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < ag → ag < 18446744073709551616 →
      pre[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩ →
      ah % 8 = 0 → 0 < ah → ah + d.length < 18446744073709551616 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 16 < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp (pre.set kh ⟨d.toArray, ah, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x3, 8, .Stack, true, ()⟩])
          acc (globalDeallocateFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kg ag hk hslot hag hag' hH
    ha0 ha1 ha2 hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3''
  subst hk hsz
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hrk : r ≠ kh := by rintro rfl; rw [hR] at hH; simp at hH
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hH).1
  have hH' : ∀ hh : kh < pre.length, pre[kh] = ⟨d.toArray, ah, 8, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hH)
  simp only [soloMachine, globalDeallocateFrame, ptrBytes, u64Bytes, List.append_toArray,
    List.cons_append, List.nil_append] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ hrk hR]
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

end MiniRust.Library
