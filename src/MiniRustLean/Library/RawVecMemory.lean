import MiniRustLean.Library.Bundles
import MiniRustLean.Proof.Bytes
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.CallHeap

/-!
# `RawVecInner::current_memory` of a `Vec<i64>`, in every program

`current_memory` (fn 135 of `rust/lib.json`) gives a `RawVec`'s buffer and its layout, or
`None` for capacity 0. The growth path (`Library/FinishGrow.lean`) and the drop
(`Library/VecDrop.lean`) both call it.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `RawVecInner::current_memory(&self, elem_layout)`.
minirust_library RawVecCurrentMemory from "rust/lib.json" fn 135

/-- `current_memory`'s frame right after the `Call` (block 15 is its start block). -/
def curMemFrame (ns : RawVecCurrentMemory.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RawVecCurrentMemory.RawVecInner_current_memory ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨15⟩
    next_stmt := 0
    extra := () }

/-- **`RawVecInner::current_memory(Layout::new::<i64>())`** with capacity `0 < cap < 2^60`:
`Some((ptr, Layout { size: 8 * cap, align: 8 }))`: 24 bytes, the pointer, the alignment, the size. -/
theorem rawVecCurrentMemory_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RawVecCurrentMemory.Names) (hb : RawVecCurrentMemory.Body prog ns)
    (hp : RawVecCurrentMemory.Ptrs fp ns)
    (cap : Int) (hc : 0 < cap) (hc' : cap ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 24 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 24 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 24 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ ptrBytes kb ab ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      ab % 8 = 0 → 0 < ab → ab + 8 * cap < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (ptrBytes kb ab ++ (u64Bytes 8).toList ++ (u64Bytes (8 * cap)).toList).toArray cf
          callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 8).toList ++ (u64Bytes 8).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (curMemFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk hab0 hab1 hab2
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  simp only [curMemFrame, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ,
    List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_run 24
  minirust_return

end MiniRust.Library
