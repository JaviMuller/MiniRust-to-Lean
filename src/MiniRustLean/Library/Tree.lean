import MiniRustLean.Library.Option
import MiniRustLean.Library.BoxNew

/-!
# Binary trees of `Box<Tree>`: `as_deref` and `Box::<Tree>::new`, in every program

`struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }` (24 bytes,
`treeBytes`), the second node layout of VerificationGym's translations.
`Option::<Box<Tree>>::as_deref` (through `as_ref`, `map` and `Box::deref`) returns the same
pointer as an `Option<&Tree>`; `Box::<Tree>::new` is `Box::<Node>::new`'s proof for a 24-byte node
with two children (`BoxTarget24`: what `Box` validity asks of each).
The drop of a tree waits for a tree predicate in the proof layer (plan C5): `TreeAt` is still
local to `Examples/Heap/BstSearch.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

attribute [local minirust_simps] List.drop_left List.take_left' List.drop_append_of_le_length
  List.take_append_of_le_length List.drop_length List.take_length

/-- `p` is null or points to a live allocation of 24 bytes (a `Tree` node), aligned, that `Box`
and `&Tree` validity accept. -/
def BoxTarget24 (allocs : List Allocation) : Option (Nat × Int) → Prop
  | none => True
  | some (k, a) => BoxAddr a 24 ∧ ∃ (d : List (AbstractByte BasicProvenance)) (kd : AllocationKind),
      d.length = 24 ∧ allocs[k]? = some ⟨d.toArray, a, 8, kd, true, ()⟩

-- `Option::<Box<Tree>>::as_deref(&self) -> Option<&Tree>`.
minirust_library OptionAsDerefTree from "rust/lib.json" fn 16

/-- `Option::<Box<Tree>>::as_deref`'s frame right after the `Call` (block 3 is its start block). -/
def asDerefFrame (ns : OptionAsDerefTree.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := OptionAsDerefTree.Option_as_deref ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- **`Option::<Box<Tree>>::as_deref(&self)`** with `self` pointing to an option `nx` (offset
`dl.length` of allocation `kx`): returns `nx` as an `Option<&Tree>`; nothing else changes. -/
theorem optionAsDerefTree_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptionAsDerefTree.Names) (hb : OptionAsDerefTree.Body prog ns)
    (hp : OptionAsDerefTree.Ptrs fp ns) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget24 pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (asDerefFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd dl dr hk hslot hr hr' hr''
    h0 h0' h0'' h1 h1' h1'' hX hdl hax hrk hN
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hX' : ∀ hh : kx < pre.length, pre[kx] = ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := hax
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  cases nx with
  | none =>
    simp only [asDerefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return
  | some p =>
    obtain ⟨kn, an⟩ := p
    obtain ⟨⟨hn0, hn1, hn2⟩, dn, kdn, hdn, hNn⟩ := hN
    have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hNn).1
    have hNn' : ∀ hh : kn < pre.length, pre[kn] = ⟨dn.toArray, an, 8, kdn, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hNn)
    simp only [asDerefFrame, soloMachine, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at hX hX' ⊢
    minirust_run 24 then minirust_return

/-- The 24 bytes of `struct Tree { val: i64, left: Option<Box<Tree>>, right: Option<Box<Tree>> }`. -/
def treeBytes (v : Int) (pl pr : Option (Nat × Int)) : List (AbstractByte BasicProvenance) :=
  i64Bytes v ++ optPtrBytes pl ++ optPtrBytes pr

section
attribute [local minirust_simps] List.getElem_append_left List.getElem?_append_left
  List.set_append_left

-- `Box::<Tree>::new(x)`: `box_new_uninit`, then the store of `x`.
minirust_library BoxNewTree from "rust/lib.json" fn 15 uses BoxNewUninit

/-- `Box::<Tree>::new`'s frame right after the `Call` (block 5 is its start block). -/
def boxNewTreeFrame (ns : BoxNewTree.Names) (k : Nat) (x0 x1 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := BoxNewTree.Box_new ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨5⟩
    next_stmt := 0
    extra := () }

/-- **`Box::<Tree>::new(Tree { val: v, left: pl, right: pr })`**: as `boxNewNode_summary`, for a
24-byte node with two children. -/
theorem boxNewTree_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNewTree.Names) (hb : BoxNewTree.Body prog ns) (hp : BoxNewTree.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616) (v : Int) (pl pr : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      BoxTarget24 pre pl → BoxTarget24 pre pr →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 24 < 18446744073709551616 →
      Reaches o (fun m => ∃ kh ah, k ≤ kh ∧ BoxAddr ah 24 ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? =
              some ⟨(treeBytes v pl pr).toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(treeBytes v pl pr).toArray, x1, 8, .Stack, true, ()⟩])
          acc (boxNewTreeFrame ns k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hpl hpr hr hr' hr'' h0 h0' h0''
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
  rcases pl with _ | ⟨kl, al⟩ <;> rcases pr with _ | ⟨kr, ar⟩
  -- a child `Some(p)`: the node at `p`, which `Box` validity checks to be dereferenceable
  all_goals try
    obtain ⟨⟨hl0, hl1, hl2⟩, dl, kdl, hdl, hL⟩ := hpl
    have hkl : kl < pre.length := (List.getElem?_eq_some_iff.mp hL).1
    have hL' : ∀ hh : kl < pre.length, pre[kl] = ⟨dl.toArray, al, 8, kdl, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hL)
  all_goals try
    obtain ⟨⟨hr0, hr1, hr2⟩, dr, kdr, hdr, hRr⟩ := hpr
    have hkr : kr < pre.length := (List.getElem?_eq_some_iff.mp hRr).1
    have hRr' : ∀ hh : kr < pre.length, pre[kr] = ⟨dr.toArray, ar, 8, kdr, true, ()⟩ :=
      fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hRr)
  all_goals simp only [soloMachine, boxNewTreeFrame, treeBytes, i64Bytes, optPtrBytes, ptrBytes,
    i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.replicate_succ,
    List.replicate_zero, Array.replicate] at ⊢
  all_goals
    minirust_steps_to [BoxNewUninit.boxed_box_new_uninit]
    minirust_call_h (boxNewUninit_summary o prog gp fp vp ns.BoxNewUninit hA pA ag kg hg hag hag'
      24 (by omega) (by omega)) entering 2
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
end

end MiniRust.Library
