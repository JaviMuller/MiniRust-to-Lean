import MiniRustLean.Library.BundlesRcWeak
import MiniRustLean.Library.RcRef

/-!
# `mem::drop` of a `RefMut`, the guards' drop glue as it is called, `RefMut::deref`

A drop-glue call writes its `()` into a dangling zero-sized place (`CallExitZ`): `refDropZ_summary`
and `refMutDropZ_summary` are `Library/RcRef.lean`'s `refDrop_summary` and `refMutDrop_summary` for
those calls, the only ones of the guards' glue in the 25 `Rc` programs. `mem::drop` of an `Rc` is in
`Library/DropRc.lean`, from the drop of the handle.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- **`<RefMut<'_, T> as Deref>::deref(&self)`**: the address of the node's value, from the guard
(offset 0 of allocation `kg`, as `RefCell::borrow_mut` returned it); nothing changes. -/
theorem refMutDerefShared_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefMutDerefShared.Names) (pt : List (Nat × Ty)) (sT : Nat)
    (hb : RefMutDerefShared.Body prog ns pt sT) (hp : RefMutDerefShared.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 →
      LocalAddr x1 8 8 →
      pre[kn]? = some ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length = sT → sT + 8 < 4611686018427387904 →
      BoxAddr an (dh.length + 8 + sT) → kn ≠ r →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      LocalAddr ag 8 16 → kg ≠ kn → kg ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kn (an + dh.length + 8)).toArray
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RefMutDerefShared.RefMut_deref ns pt sT) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN hdh hdn hsz han hnr hG hg hgn hgr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  have hfl := i64Bytes_length f
  simp only [ptrBytes] at hG
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_run 400 then minirust_return

/-- **`drop_in_place::<Ref<'_, T>>`** as drop glue is called (`()` into the dangling zero-sized
place, `CallExitZ`): `refDrop_summary` for the calls of real programs. The guard at allocation `kg`
(what `RefCell::borrow` returned), the flag `f + 1` with `f ≥ 0`: the flag is `f`. -/
theorem refDropZ_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefDrop.Names) (hb : RefDrop.Body prog ns) (hp : RefDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (f : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kn]? = some ⟨(dh ++ i64Bytes (f + 1) ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + dn.length) →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      LocalAddr ag 8 16 → kg ≠ kn → 0 ≤ f → f + 1 < 9223372036854775808 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes f ++ dn).toArray, an, 8, kdn, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (RefDrop.ptr_drop_in_place ns) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hN hdh hsz han hG hg hgn hf hf'
  subst hk
  minirust_open hb hp
  rw [i64Bytes_of_nonneg (by omega) (by omega)] at hN
  rw [i64Bytes_of_nonneg hf (by omega)]
  simp only [ptrBytes, u64Bytes] at hN hG
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`drop_in_place::<RefMut<'_, T>>`** as drop glue is called (`CallExitZ`): `refMutDrop_summary`
for the calls of real programs. The guard at allocation `kg` (what `RefCell::borrow_mut` returned),
the flag `-1`: the flag is `0`. -/
theorem refMutDropZ_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefMutDrop.Names) (hb : RefMutDrop.Body prog ns) (hp : RefMutDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind)
    (kg : Nat) (ag : Int) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kn]? = some ⟨(dh ++ i64Bytes (-1) ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + dn.length) →
      pre[kg]? = some ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray,
        ag, 8, .Stack, true, ()⟩ →
      LocalAddr ag 8 16 → kg ≠ kn →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes 0 ++ dn).toArray, an, 8, kdn, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kg ag).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (RefMutDrop.ptr_drop_in_place ns) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hN hdh hsz han hG hg hgn
  subst hk
  minirust_open hb hp
  rw [show i64Bytes 0 = (u64Bytes 0).toList by rfl]
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hN
  simp only [ptrBytes] at hG
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_run 400
  minirust_exit

/-- **`mem::drop::<RefMut<'_, T>>(guard)`**: the end of a mutable borrow. The guard (what
`RefCell::borrow_mut` returned: the value's address, then the flag's, at offset `dh.length` of
allocation `kn`) is moved into the call; the flag `-1` becomes `0`. -/
theorem refMutMemDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RefMutMemDrop.Names) (hb : RefMutMemDrop.Body prog ns) (hp : RefMutMemDrop.Ptrs fp ns)
    (kn : Nat) (an : Int) (dh dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 →
      LocalAddr x1 8 16 →
      pre[kn]? = some ⟨(dh ++ i64Bytes (-1) ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dh.length % 8 = 0 → dn.length + 8 < 4611686018427387904 → BoxAddr an (dh.length + 8 + dn.length) →
      kn ≠ r →
      Reaches o (CallExit prog gp fp vp
          (pre.set kn ⟨(dh ++ i64Bytes 0 ++ dn).toArray, an, 8, kdn, true, ()⟩) r raddr 1 #[]
          cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn (an + dh.length + 8) ++ ptrBytes kn (an + dh.length)).toArray, x1, 8,
                     .Stack, true, ()⟩])
          acc (callFrame1 (RefMutMemDrop.mem_drop ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN hdh hsz han hnr
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  minirust_facts
  simp only [callFrame1] at ⊢
  minirust_call_at [RefMutDrop.ptr_drop_in_place] (refMutDropZ_summary o prog gp fp vp ns.RefMutDrop
    h_RefMutDrop p_RefMutDrop kn an dh dn kdn) entering 2
  minirust_run 24
  minirust_exit

end MiniRust.Library
