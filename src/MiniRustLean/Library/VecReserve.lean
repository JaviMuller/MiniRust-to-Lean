import MiniRustLean.Library.GrowAmortized

/-!
# `Vec::<i64>::reserve` without reallocation, in every program

`Vec::reserve(&mut self, additional)` (bundle `VecReserve`, fn 104) calls `RawVec::reserve`,
`RawVecInner::reserve` and `needs_to_grow`; when the spare capacity suffices
(`len + additional ≤ cap`) it returns without changing anything, which `vecReserveNoGrow_summary`
states. The growth (`do_reserve_and_handle`, through `grow_amortized`) is not taken.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `Vec::<i64>::reserve(&mut self, additional)`, with `RawVec::reserve`, `RawVecInner::reserve`
-- and `needs_to_grow`; the growth (`do_reserve_and_handle`) calls `grow_amortized`.
minirust_library VecReserve from "rust/lib.json" fn 104 uses GrowAmortized

/-- `Vec::reserve`'s frame right after the `Call` (block 2 is its start block). -/
def vecReserveFrame (ns : VecReserve.Names) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := VecReserve.Vec_reserve ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- **`Vec::<i64>::reserve(&mut v, add)` with room for `add` more elements** (`n + add ≤ cap`):
returns without changing anything. -/
theorem vecReserveNoGrow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : VecReserve.Names) (hb : VecReserve.Body prog ns) (hp : VecReserve.Ptrs fp ns)
    (n cap add : Int) (hn : 0 ≤ n) (ha : 0 ≤ add) (hnc : n + add ≤ cap)
    (hc : cap ≤ 1152921504606846975) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ vecHdr cap (ptrBytes kb ab) n ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 24 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x2, 8, .Stack, true, ()⟩])
          acc (vecReserveFrame ns k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kd dl dr kb ab hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' hX hdl hax hrk
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [vecHdr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append,
    List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  simp only [vecReserveFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray,
    List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  rw [List.set_of_getElem?_eq hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simp

end MiniRust.Library
