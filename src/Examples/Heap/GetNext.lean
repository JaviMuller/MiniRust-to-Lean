import Examples.Heap.Programs
import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Heap

/-!
# `getNext_summary`: HS-0108 `get_next` on a linked list of any length

`rust/get_next.rs` is VerificationGym's HS-0108:

```rust
pub struct Node { pub val: i64, pub next: Option<Box<Node>> }
pub fn get_next(x: &mut Node) -> Option<Box<Node>> { x.next.take() }
```

with a `main` that builds a list on the heap, calls `get_next` and prints both lists (the run
that `minirun` and `interp` agree on). The theorem is about `get_next` itself (fn 6, which calls
`Option::take`, fn 63, which calls `mem::replace`, fn 81), called from **any** caller, on **any**
list in memory: a summary (`Proof/Call.lean`) whose caller context is symbolic.

HS-0108's specification (`Problems/HS0108/Spec.lean`, over QShield's `Obj`):
`pre x := x.asList = some (_ :: _)` and
`post x x' res := x.asList = some (h :: t) → x'.asList = some [h] ∧ res.asList = some t`.
Here `x` is the node at `&mut x` (allocation `kx` at `ax`, of any kind): its value `h` and its
`next` field, which holds the list `t` (`ListAt pre nx t ids`), so `x.asList = some (h :: t)`.
After the call:
* `x'`: allocation `kx` holds the node `h` with `next = None`, so `x'.asList = some [h]`;
* `res`: the caller's return place holds the pointer `nx`, at which the list `t` is still
  stored, in the same allocations (`ListAt … nx t ids`), so `res.asList = some t`;
* every other allocation of the caller is unchanged, the call ends (`Reaches`: total
  correctness) without UB.

`getNext_spec` states this post in those terms; `getNext_summary` is the exact final machine
(`CallExit`), for use by a caller's proof (`minirust_call`).

The node of `x` may be any allocation that is not one of the list's nodes (`kx ∉ ids`); the
nodes are live heap allocations, as `Box::new` makes them (`ListAt`).
-/

namespace MiniRust.Examples
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The frame of `get_next` (fn 6) right after the `Call` step: its return local (allocation `k`,
at `x0`) and its argument `x` (allocation `k + 1`); it returns to block `nb` of the caller,
storing the result at `raddr` (allocation `r`). -/
def gnFrame (k : Nat) (x0 x1 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := getNext0.fn_6
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨2⟩
    next_stmt := 0
    extra := () }

/-- The 16 bytes of a `Node` are not an 8-byte return place. -/
theorem ne_of_retSlot_node {pre : List Allocation} {r kx : Nat} {raddr ax : Int} {kd : AllocationKind}
    {d : List (AbstractByte BasicProvenance)} (hd : d.length = 16) (hslot : RetSlot pre r raddr 8 8)
    (hX : pre[kx]? = some ⟨d.toArray, ax, 8, kd, true, ()⟩) : ¬kx = r := by
  rintro rfl
  unfold RetSlot at hslot
  rw [hX] at hslot
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.size_toArray, hd] at hslot
  omega

/-- **Summary of `get_next`** (HS-0108): called from any caller with `x` pointing to a node of
value `h` whose `next` holds the list `t` (any length), every run returns: the node now has
`next = None`, the caller's return place holds `next`'s old pointer, every other allocation of
the caller is unchanged, and the callee's own allocations are dead. -/
theorem getNext_summary (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (p63 p81 : ThinPointer BasicProvenance) (hf63 : FnAt fp ⟨63⟩ p63) (hf81 : FnAt fp ⟨81⟩ p81)
    (h : Int) (t : List Int) (nx : Option (Nat × Int)) (ids : List Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(listNode h nx).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 16 →
      ListAt pre nx t ids → kx ∉ ids →
      Reaches o (CallExit getNext0 gp fp vp
          (pre.set kx ⟨(listNode h none).toArray, ax, 8, kd, true, ()⟩) r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine getNext0 gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (gnFrame k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hl63, hf63⟩ := hf63
  obtain ⟨hl81, hf81⟩ := hf81
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd hk hslot hr hr' hr'' h0 h0' h0''
    h1 h1' h1'' hX hax hL hids
  subst hk
  have hrk := ne_of_retSlot_node (listNode_length h nx) hslot hX
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(listNode h nx).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  cases nx with
  | none =>
    simp only [soloMachine, gnFrame, ptrBytes, listNode, i64Bytes, optPtrBytes, i64LE,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.replicate_succ,
      List.replicate_zero] at hX hX' ⊢
    repeat minirust_step
    minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨y, t', ks, rfl, rfl, nn, hN, ⟨hn0, hn1, hn2⟩, -, -⟩ := ListAt.some_iff.mp hL
    have hxn : ¬kx = kn := fun e => hids (e ▸ List.mem_cons_self ..)
    have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    have hdn := listNode_length y nn
    generalize listNode y nn = dn at hN hdn
    have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, .Heap, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
    simp only [soloMachine, gnFrame, ptrBytes, listNode, i64Bytes, optPtrBytes, i64LE,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.replicate_succ,
      List.replicate_zero] at hX hX' ⊢
    repeat minirust_step
    minirust_return

/-- A list's nodes are not the caller's return place (a stack allocation). -/
theorem not_mem_ids_of_retSlot {pre : List Allocation} {r : Nat} {raddr : Int} {size align : Nat}
    {p : Option (Nat × Int)} {xs : List Int} {ids : List Nat} (hslot : RetSlot pre r raddr size align)
    (hL : ListAt pre p xs ids) : r ∉ ids := by
  intro hr
  obtain ⟨al, hal, hk⟩ := hL.heap r hr
  obtain ⟨d, -, -, hd⟩ := hslot.elim
  rw [hd, Option.some.injEq] at hal
  subst hal
  cases hk

/-- **HS-0108 `get_next` meets its specification**, for every list `h :: t` in memory and every
caller: every run of the call returns (total correctness, no UB), and in the caller's machine
after the return (allocations `allocs`):
* `x` holds the one-node list `[h]` (`next = None`): HS-0108's `x'.asList = some [h]`;
* the result (the caller's return place `r`) is the pointer `nx` at which the list `t` is stored,
  in the same allocations as before: `res.asList = some t`;
* every other allocation of the caller is unchanged. -/
theorem getNext_spec (o : Oracle) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (p63 p81 : ThinPointer BasicProvenance) (hf63 : FnAt fp ⟨63⟩ p63) (hf81 : FnAt fp ⟨81⟩ p81)
    (h : Int) (t : List Int) (nx : Option (Nat × Int)) (ids : List Nat)
    (pre : List Allocation) (r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hslot : RetSlot pre r raddr 8 8)
    (hr : raddr % 8 = 0) (hr' : 0 < raddr) (hr'' : raddr + 8 < 18446744073709551616)
    (h0 : x0 % 8 = 0) (h0' : 0 < x0) (h0'' : x0 + 8 < 18446744073709551616)
    (h1 : x1 % 8 = 0) (h1' : 0 < x1) (h1'' : x1 + 8 < 18446744073709551616)
    (hX : pre[kx]? = some ⟨(listNode h nx).toArray, ax, 8, kd, true, ()⟩) (hax : BoxAddr ax 16)
    (hL : ListAt pre nx t ids) (hids : kx ∉ ids) :
    Reaches o
      (fun m => ∃ (allocs : List Allocation) (acc' : List Access) (c' : Nat),
        m = soloMachine getNext0 gp fp vp allocs acc'
          ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c' ∧
        allocs[kx]? = some ⟨(listNode h none).toArray, ax, 8, kd, true, ()⟩ ∧
        allocs[r]? = some ⟨(optPtrBytes nx).toArray, raddr, 8, .Stack, true, ()⟩ ∧
        ListAt allocs nx t ids ∧
        ∀ j, j ≠ kx → j ≠ r → j < pre.length → allocs[j]? = pre[j]?)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine getNext0 gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
        acc (gnFrame pre.length x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hrk := ne_of_retSlot_node (listNode_length h nx) hslot hX
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨_, -, hrl, -⟩ := hslot.elim
  have hrids := not_mem_ids_of_retSlot hslot hL
  refine (getNext_summary o gp fp vp p63 p81 hf63 hf81 h t nx ids pre pre.length r raddr x0 x1 acc cf
    callers nb ub c out kx ax kd rfl hslot hr hr' hr'' h0 h0' h0'' h1 h1' h1'' hX hax hL hids).mono
    ?_ (fun _ _ h => h)
  rintro m ⟨junk, acc', c', -, rfl⟩
  refine ⟨_, acc', c', rfl, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hrk),
      List.getElem?_set_self hkx]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_self (by simp; omega)]
  · exact ((hL.set _ hids).set _ hrids).append _
  · intro j hjx hjr hj
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_ne (Ne.symm hjr),
      List.getElem?_set_ne (Ne.symm hjx)]

end MiniRust.Examples
