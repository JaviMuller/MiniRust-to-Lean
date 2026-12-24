import MiniRustLean.Library.UncheckedLayout
import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.Bytes
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.CallHeap

/-!
# `__rust_realloc`, in every program

`Global::grow` reallocates a `Vec`'s buffer through `alloc::realloc` and `__rust_realloc`, which
`minimize` provides (patch 11) as MiniRust code: allocate the new size, copy the old bytes one at
a time (as `MaybeUninit<u8>`, so provenance and `Uninit` are kept), deallocate the old
allocation. `realloc_summary` states it for any live heap allocation growing (`old < new`).
The copy loop is proved by the loop rule (`Reaches.cycleEx`) with the invariant `ReallocInv`
(after `i` bytes, the new allocation holds `d.take i` and then `Uninit`), split into one
iteration (`realloc_loop_step`) and the exit (`realloc_loop_exit`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

open scoped MiniRust.Simps.Prefix

-- `__rust_realloc(ptr, old_size, align, new_size)` (patch 11).
minirust_library RustRealloc from "rust/lib.json" fn 238

/-- `__rust_realloc`'s frame right after the `Call` (block 0 is its start block). -/
def reallocFrame (ns : RustRealloc.Names) (k : Nat) (x0 x1 x2 x3 x4 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RustRealloc.alloc___rust_realloc ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨0⟩
    next_stmt := 0
    extra := () }

/-- `__rust_realloc`'s frame at its copy loop's head (block 5), locals 5 and 6 (the bound and
the counter) at `a5` and `a6`. -/
def reallocLoopFrame (ns : RustRealloc.Names) (k : Nat) (x0 x1 x2 x3 x4 a5 a6 : Int)
    (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RustRealloc.alloc___rust_realloc ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 6⟩, ())⟩),
      (⟨6⟩, ⟨a6, some (⟨k + 7⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- The copy loop's invariant after `i` bytes: the new allocation (`pre.length + 5`, at `an`)
holds the first `i` bytes of `d`, then `Uninit`; the counter is `i`. -/
def ReallocInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : RustRealloc.Names)
    (pre : List Allocation) (al : Nat) (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance))
    (nsz : Int) (x0 x1 x2 x3 x4 an a5 a6 : Int) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat)
    (raddr : Int) (out : String) (i : Nat) (m : Machine BasicMemory) : Prop :=
  ∃ (acc : List Access) (c : Nat), i ≤ d.length ∧
    m = soloMachine prog gp fp vp
      (pre ++ [⟨(ptrBytes (pre.length + 5) an).toArray, x0, 8, .Stack, true, ()⟩,
               ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩,
               ⟨u64Bytes d.length, x2, 8, .Stack, true, ()⟩,
               ⟨(alignBytes al).toArray, x3, 8, .Stack, true, ()⟩,
               ⟨u64Bytes nsz, x4, 8, .Stack, true, ()⟩,
               ⟨(d.take i ++ List.replicate (nsz.toNat - i) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, al, .Heap, true, ()⟩,
               ⟨u64Bytes d.length, a5, 8, .Stack, true, ()⟩,
               ⟨u64Bytes i, a6, 8, .Stack, true, ()⟩])
      acc (reallocLoopFrame ns pre.length x0 x1 x2 x3 x4 a5 a6 nb ub r raddr :: cf :: callers)
      out c

/-- Copying byte `i` into a buffer that holds `d.take i`, then `Uninit`. -/
theorem take_replicate_set {α} (d : List α) (u : α) (n i : Nat) (hi : i < d.length)
    (hn : d.length ≤ n) :
    (d.take i ++ List.replicate (n - i) u).set i d[i] = d.take (i + 1) ++ List.replicate (n - (i + 1)) u := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.replicate_succ,
    List.set_append_right _ _ (by simp only [List.length_take]; omega)]
  simp only [List.length_take, Nat.min_eq_left (by omega : i ≤ d.length), Nat.sub_self,
    List.set_cons_zero]
  rw [List.take_succ_eq_append_getElem hi, List.append_assoc, List.singleton_append]

/-- `d.take i` followed by `d[i]` is `d.take (i + 1)`. -/
theorem take_append_getElem_cons {α} (d : List α) (i : Nat) (hi : i < d.length) (R : List α) :
    d.take i ++ d[i] :: R = d.take (i + 1) ++ R := by
  rw [List.take_succ_eq_append_getElem hi, List.append_assoc, List.singleton_append]

/-- One iteration of the copy loop. -/
theorem realloc_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustRealloc.Names) (hb : RustRealloc.Body prog ns) (hp : RustRealloc.Ptrs fp ns)
    (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800)
    (pre : List Allocation) (x0 x1 x2 x3 x4 an a5 a6 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hK : pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩)
    (hh0 : ah % al = 0) (hh1 : 0 < ah) (hh2 : ah + d.length < 18446744073709551616)
    (hn0 : an % al = 0) (hn1 : 0 < an) (hn2 : an + nsz < 18446744073709551616)
    (i : Nat) (hi : i < d.length) (m : Machine BasicMemory)
    (hm : ReallocInv prog gp fp vp ns pre al kh ah d nsz x0 x1 x2 x3 x4 an a5 a6 cf callers nb ub r
      raddr out i m) :
    Reaches o (fun (m' : Machine BasicMemory) => ∃ j, ReallocInv prog gp fp vp ns pre al kh ah d nsz x0 x1 x2 x3 x4 an a5 a6
        cf callers nb ub r raddr out j m' ∧ d.length - j < d.length - i)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hK' : ∀ hh : kh < pre.length, pre[kh] = ⟨d.toArray, ah, al, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hK)
  simp only [reallocLoopFrame, soloMachine, ptrBytes, alignBytes, u64Bytes] at ⊢
  iterate 4 minirust_step
  -- back at the loop head: byte `i` copied, the counter `i + 1`
  simp only [List.take_take, Nat.min_self, List.getElem_take, List.getElem_drop, Nat.add_zero]
  rw [show nsz.toNat - i = (nsz.toNat - (i + 1)) + 1 by omega, List.replicate_succ,
    List.set_cons_zero, take_append_getElem_cons d i hi]
  exact Reaches.here ⟨i + 1, ⟨_, _, by omega, rfl⟩, by omega⟩

/-- The copy loop's exit: the old allocation freed, the new pointer returned. -/
theorem realloc_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustRealloc.Names) (hb : RustRealloc.Body prog ns) (hp : RustRealloc.Ptrs fp ns)
    (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800)
    (pre : List Allocation) (x0 x1 x2 x3 x4 an a5 a6 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hslot : RetSlot pre r raddr 8 8) (hrk : r ≠ kh) (hr : raddr % 8 = 0) (h0 : x0 % 8 = 0)
    (hK : pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩)
    (hh0 : ah % al = 0) (hh1 : 0 < ah) (hh2 : ah + d.length < 18446744073709551616)
    (hn0 : an % al = 0) (hn1 : 0 < an) (hn2 : an + nsz < 18446744073709551616)
    (m : Machine BasicMemory)
    (hm : ReallocInv prog gp fp vp ns pre al kh ah d nsz x0 x1 x2 x3 x4 an a5 a6 cf callers nb ub r
      raddr out d.length m) :
    Reaches o (CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 8
        (ptrBytes (pre.length + 5) an).toArray [pre.length + 5]
        (fun allocs => allocs[pre.length + 5]? = some
          ⟨(d ++ List.replicate (nsz.toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
            an, al, .Heap, true, ()⟩)
        cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨acc, c, -, rfl⟩ := hm
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hK' : ∀ hh : kh < pre.length, pre[kh] = ⟨d.toArray, ah, al, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hK)
  simp only [reallocLoopFrame, soloMachine, ptrBytes, alignBytes, u64Bytes, List.take_length] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · -- the leak condition: the new allocation is `pre.length + 5`, the locals are dead
    simp only [CallJunk.cons_iff, CallJunk.nil, List.length_set, List.mem_singleton]
    simp
  · -- the new allocation holds the old bytes, then `Uninit`
    show (_ ++ _)[_]? = _
    rw [getElem?_append_of_eq (j := 5) (by simp only [List.length_set])]
    rfl

/-- **`__rust_realloc(ptr, old_size, al, new_size)`** (patch 11: allocate, copy byte by byte,
deallocate) with `ptr` the start of the live heap allocation `kh` (data `d`, `0 < old_size =
d.length < new_size`): returns a pointer to a new live heap allocation `k + 5` holding `d`, then
`Uninit`; `kh` is dead; every other allocation the call made is a dead stack slot. -/
theorem realloc_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RustRealloc.Names) (hb : RustRealloc.Body prog ns) (hp : RustRealloc.Ptrs fp ns)
    (al : Nat) (hal : ElemAlign al) (kh : Nat) (ah : Int) (d : List (AbstractByte BasicProvenance)) (nsz : Int)
    (hd0 : 0 < d.length) (hdn : d.length < nsz) (hn : nsz ≤ 9223372036854775800) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → r ≠ kh →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      pre[kh]? = some ⟨d.toArray, ah, al, .Heap, true, ()⟩ →
      ah % al = 0 → 0 < ah → ah + d.length < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      x4 % 8 = 0 → 0 < x4 → x4 + 8 < 18446744073709551616 →
      Reaches o (fun m => ∃ (an : Int), (an % al = 0 ∧ 0 < an ∧ an + nsz < 18446744073709551616 ∧
            Fresh pre an nsz) ∧
          CallExitH prog gp fp vp (pre.set kh ⟨d.toArray, ah, al, .Heap, false, ()⟩) r raddr 8
            (ptrBytes (k + 5) an).toArray [k + 5]
            (fun allocs => allocs[k + 5]? = some
              ⟨(d ++ List.replicate (nsz.toNat - d.length)
                (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray, an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ah).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes d.length, x2, 8, .Stack, true, ()⟩,
                   ⟨(alignBytes al).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes nsz, x4, 8, .Stack, true, ()⟩])
          acc (reallocFrame ns k x0 x1 x2 x3 x4 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hrk hr hr' hr'' hK hh0 hh1
    hh2 h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' h4 h4' h4''
  subst hk
  have hb' := hb; have hp' := hp
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  have hkh : kh < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hK' : ∀ hh : kh < pre.length, pre[kh] = ⟨d.toArray, ah, al, .Heap, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hK)
  simp only [reallocFrame, soloMachine, ptrBytes, alignBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero] at ⊢
  -- `Allocate`, then the loop's bound and counter: at the loop head, nothing copied
  iterate 8 minirust_step
  have hfr : Fresh pre a_c_1 nsz := Fresh.of_noOverlap (by assumption) (by first | omega | assumption)
  -- the copy loop (`ReallocInv`, variant: the bytes left), then the exit
  refine Reaches.cycleEx (ReallocInv prog gp fp vp ns pre al kh ah d nsz x0 x1 x2 x3 x4 a_c_1 a_c_3 a_c_8
    cf callers nb ub r raddr out) (fun j => d.length - j) ?_ (by minirust_inv_depth ReallocInv)
    0 _ ?_
  · intro j m hm
    by_cases hj : j < d.length
    · exact (realloc_loop_step o prog gp fp vp ns hb' hp' al hal kh ah d nsz hd0 hdn hn pre x0 x1 x2 x3 x4
        a_c_1 a_c_3 a_c_8 cf callers nb ub r raddr out hK hh0 hh1 hh2 (by first | omega | assumption) (by first | omega | assumption)
        (by first | omega | assumption) j hj m hm).mono (fun _ h => .inl h) (fun _ _ h => h)
    · have hjd : j = d.length := by obtain ⟨_, _, h, _⟩ := hm; omega
      subst hjd
      exact (realloc_loop_exit o prog gp fp vp ns hb' hp' al hal kh ah d nsz hd0 hdn hn pre x0 x1 x2 x3 x4
        a_c_1 a_c_3 a_c_8 cf callers nb ub r raddr out hslot hrk hr h0 hK hh0 hh1 hh2 (by first | omega | assumption)
        (by first | omega | assumption) (by first | omega | assumption) _ hm).mono
        (fun _ h => .inr ⟨a_c_1, ⟨by first | omega | assumption, by omega, by omega, hfr⟩, h⟩) (fun _ _ h => h)
  · exact ⟨_, _, Nat.zero_le _, rfl⟩

end MiniRust.Library
