import MiniRustStd.Memory.UncheckedLayout

/-!
# `<Global as Allocator>::deallocate`

The free path of `Box` and `Vec`, for any alignment: `Global::deallocate`, `deallocate_impl`, `deallocate_impl_runtime`, `dealloc_nonnull`,
`__rust_dealloc`, which `minimize` turns into MiniRust's `Deallocate` intrinsic (patch 11). Executed whole: the callees are short and each runs once.
`globalDeallocate_summary` is the case of alignment 8.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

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

/-- **`<Global as Allocator>::deallocate(&self, ptr, layout)`** of the live heap allocation `kh` (data `d`, alignment `al`),
the layout its size and alignment: `kh` is dead afterwards, nothing else changes. -/
theorem globalDealloc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GlobalDeallocate.Names) (hb : GlobalDeallocate.Body prog ns) (hp : GlobalDeallocate.Ptrs fp ns) (al : Nat) (hal : ElemAlign al) (s : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kg : Nat) (ag : Int) (kh : Nat) (ah : Int) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 16 →
      0 < ag →
      ag < U64_MOD →
      pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩ →
      LocalAddr ah al d.length →
      0 < d.length →
      d.length ≤ I64_MAX →
      s = d.length →
      Reaches o (CallExit prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al s).toArray, x3, 8, .Stack, true, ()⟩])
          acc ({ func := GlobalDeallocate.Global_deallocate ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kg ag kh ah d hk hslot hr h0 h1 h2 h3 hag hag2 hH hah hd0 hd1 hsd
  subst hk
  minirust_open hb hp
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hrk : r ≠ kh := by rintro rfl; rw [hR] at hH; simp at hH
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24 then (
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    rw [List.set_set_of_getElem? _ _ _ _ _ hrk hR]
    refine ⟨_, _, _, ?_, rfl⟩
    simp)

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
    (hd1 : sz < OBJECT_BYTES_SUP) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kg : Nat) (ag : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < ag → ag < U64_MOD →
      pre[kh]? = some ⟨d.toArray, ah, 8, .Heap, true, ()⟩ →
      ah % 8 = 0 → 0 < ah → ah + d.length < U64_MOD →
      LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 16 →
      Reaches o (CallExit prog gp fp vp (pre.set kh ⟨d.toArray, ah, 8, .Heap, false, ()⟩) r raddr 1
          #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes 8 ++ u64Bytes sz, x3, 8, .Stack, true, ()⟩])
          acc (globalDeallocateFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kg ag hk hslot hag hag' hH ha0 ha1 ha2 hr h0 h1 h2 h3
  rw [layoutBytes_eight]
  exact globalDealloc_summary o prog gp fp vp ns hb hp 8 (.inr (.inr (.inr rfl))) sz pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kg ag kh ah d hk hslot hr
    h0 h1 h2 h3 hag hag' hH ⟨ha0, ha1, ha2⟩ (by omega) (by omega) (by omega)

end MiniRust.Library
