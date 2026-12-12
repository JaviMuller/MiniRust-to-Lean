import MiniRustLean.Library.BoxNewUninit

/-!
# `Box::<Node>::new`, in every program

The summary of `Box::<Node>::new(x)` (bundle `BoxNewNode`, fn 4 of `rust/lib.json`) for the list
node `struct Node { val: i64, next: Option<Box<Node>> }`: `box_new_uninit` of the layout
`(16, 8)` (`boxNewUninit_summary`, `Library/BoxNewUninit.lean`), then the store of `x` into the
new allocation and the validity check of the result. It is the first summary that writes into a
heap allocation made by a summarised call: the allocation is somewhere in that call's `junk`, at
index `j`; `hpost` says what it holds, and the steps reach it through
`List.getElem_append_left` and `List.set_append_left`, made local simp lemmas here.

* `BoxTarget allocs nx`: a `next` field that `Box` validity accepts (null, or a pointer to a
  live 16-byte allocation); every list in memory has one (`ListAt.boxTarget`).
* `boxNewNode_summary`: the call returns a pointer to a new live heap allocation that holds the
  node, and leaves nothing else live (`CallExitH`).
-/

namespace MiniRust

/-- The sign wrap of a decoded `i64`, re-encoded (`decode_signed64_emod`, then `% 2^64`), is the
encoding of the value: a stored `i64` written back unchanged. -/
theorem signed64_emod_emod (z : Int) :
    (if 9223372036854775808 ≤ z % 18446744073709551616 then
      z % 18446744073709551616 - 18446744073709551616 else z % 18446744073709551616) %
        18446744073709551616 = z % 18446744073709551616 := by
  split <;> omega

/-- What `Box` validity asks of a `next` field: null, or a pointer to the start of a live
allocation of 16 bytes (a node) at an address where a `Box<Node>` may point. -/
def BoxTarget (allocs : List Allocation) : Option (Nat × Int) → Prop
  | none => True
  | some (k, a) => BoxAddr a 16 ∧ ∃ (d : List (AbstractByte BasicProvenance)) (kd : AllocationKind),
      d.length = 16 ∧ allocs[k]? = some ⟨d.toArray, a, 8, kd, true, ()⟩

/-- Every list in memory starts at a `BoxTarget`: its first node is a live 16-byte allocation. -/
theorem ListAt.boxTarget {allocs : List Allocation} {p : Option (Nat × Int)} {xs : List Int}
    {ids : List Nat} (h : ListAt allocs p xs ids) : BoxTarget allocs p := by
  rcases p with _ | ⟨k, a⟩
  · trivial
  · obtain ⟨x, xs', ks, -, -, nx, hk, ha, -, -⟩ := ListAt.some_iff.mp h
    exact ⟨ha, listNode x nx, .Heap, listNode_length x nx, hk⟩

end MiniRust

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The node is stored into the new allocation, in the `junk` of `box_new_uninit`'s call.
attribute [local minirust_simps] List.getElem_append_left List.getElem?_append_left
  List.set_append_left

/-- `Box::<Node>::new`'s frame right after the `Call` (block 5 is its start block): the return
place `x0` and the argument `x` at `x1`, allocations `k` and `k + 1`. -/
def boxNewNodeFrame (ns : BoxNewNode.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := BoxNewNode.Box_new ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Box::<Node>::new(Node { val: v, next: nx })`**: the call returns a pointer to a new live
heap allocation `kh` (an address `ah` where a `Box<Node>` may point) that holds the node; every
allocation of the caller is unchanged and every other allocation the call made is dead. `nx` is
null or points to a live node (`BoxTarget`: what the validity of the argument asks). -/
theorem boxNewNode_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewNode.Names) (hb : BoxNewNode.Body prog ns) (hp : BoxNewNode.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616) (v : Int) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      BoxTarget pre nx →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 16 < 18446744073709551616 →
      Reaches o (fun m => ∃ kh ah, k ≤ kh ∧ BoxAddr ah 16 ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨(listNode v nx).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(listNode v nx).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxNewNodeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hnx hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk
  have hA := hb.BoxNewUninit; have pA := hp.BoxNewUninit
  have := hA.boxed_box_new_uninit; have := pA.boxed_box_new_uninit
  revert hA pA
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hA pA
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  rcases nx with _ | ⟨kn, an⟩
  -- `next = Some(p)`: the node at `p`, which `Box` validity checks to be dereferenceable
  all_goals try
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kd, hdn, hN⟩ := hnx
    have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    have hN' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, kd, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  all_goals simp only [soloMachine, boxNewNodeFrame, listNode, i64Bytes, optPtrBytes, ptrBytes,
    i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.replicate_succ,
    List.replicate_zero, Array.replicate] at ⊢
  all_goals
    minirust_steps_to [BoxNewUninit.boxed_box_new_uninit]
    minirust_call_h (boxNewUninit_summary o prog gp fp vp ns.BoxNewUninit hA pA ag kg hg hag hag'
      16 (by omega) (by omega)) entering 2
    obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
    obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + (j + 6) :=
      ⟨kh - (pre.length + 6), by omega⟩
    rw [getElem?_append_of_eq (j := j)
      (by simp only [List.length_append, List.length_set, List.length_cons, List.length_nil]; omega)] at hpost
    simp only [Int.reduceToNat, Array.replicate, List.replicate_succ, List.replicate_zero] at hpost
    have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
    have hJ' := fun hh : j < junk.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
    simp only [soloMachine, ptrBytes] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine ⟨pre.length + (j + 6), ah, by omega, ⟨ha0, ha1, by omega⟩, ?_⟩
    unfold CallExitH
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · -- the leak condition
      simp only [CallJunk.cons_iff, CallJunk.append_iff, true_and, and_true, reduceCtorEq,
        false_and, or_false]
      refine ⟨CallJunk.set_heap ?_ rfl (by simp only [List.mem_singleton]; omega), ?_⟩
      · convert hcj using 2
        simp only [List.length_append, List.length_cons, List.length_nil]
      · apply CallJunk.of_dead; simp
    · -- the new node
      show (_ ++ _)[_]? = _
      rw [getElem?_append_of_eq (j := j + 6) (by simp)]
      simp only [List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_self hjl]
      simp only [signed64_emod_emod]

end MiniRust.Library
