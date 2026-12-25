import MiniRustCore.Logic.Call

/-!
# The machine right after a `Call`, and functions that return `()`

* `callFrame1`, `callFrame2`, `dropFrame1`: the frame of a function of one or two arguments right after its `Call`.
* `CallExitZ`: drop glue returns `()` into a dangling zero-sized place (`⟨1, none⟩`), not into a return slot, so its exit writes no slot
  (`CallExit` does).
* `RetSlot.elim0`: the slot of a `()` result.
-/

namespace MiniRust

/-- The frame of a function `f` of one argument right after the `Call` (`minirust_call`'s entry
machine): locals `0` (the return place, at `x0`) and `1` (the argument, at `x1`), allocated as
the caller's allocations `k` and `k + 1`; start block `b`; the result goes to the caller's
allocation `r` at `raddr`. -/
def callFrame1 (f : Function) (b : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The frame of a function of two arguments right after its `Call` (`callFrame1`): local `2` is the second
argument, at `x2`, the caller's allocation `k + 2`. -/
def callFrame2 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- `callFrame1` for drop glue: the `()` result goes to the dangling zero-sized place
`⟨1, none⟩` (`CallExitZ`). -/
def dropFrame1 (f : Function) (b : Nat) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The machine after a callee that returns `()` into a dangling zero-sized place (`⟨1, none⟩`,
as `minimize` emits for drop glue) returned to its caller `cf` (now in block `nb`): the
allocations are `pre` followed by the call's dead `junk`; no return slot is written. -/
def CallExitZ (prog : Program) (global_ptrs : Map GlobalName (ThinPointer BasicProvenance))
    (fn_ptrs : Map FnName (ThinPointer BasicProvenance))
    (vtable_ptrs : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (stdout : String) (m : Machine BasicMemory) : Prop :=
  ∃ (junk : List Allocation) (accesses : List Access) (choices : Nat),
    (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog global_ptrs fn_ptrs vtable_ptrs (pre ++ junk) accesses
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) stdout choices

/-- The slot of a `()` result (`RetSlot pre r addr 0 1`): an empty allocation. -/
theorem RetSlot.elim0 {pre : List Allocation} {r : Nat} {addr : Int} (h : RetSlot pre r addr 0 1) :
    r < pre.length ∧ pre[r]? = some ⟨#[], addr, 1, .Stack, true, ()⟩ := by
  obtain ⟨data, hsz, hrl, hR⟩ := h.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  exact ⟨hrl, hR⟩

end MiniRust
