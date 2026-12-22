import MiniRustLean.Library.BundlesBox
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# The methods of `Option<Box<T>>`, for every `T`

`take`, `is_some`, `is_none`, `as_ref`, `as_mut` and the `unwrap`s (bundles `OptBox…`, `OptRef…`,
`Library/BundlesBox.lean`). They depend on the payload type only through its size `sz`: the option is a
pointer, whose validity asks that its target is a live allocation of `sz` bytes (`BoxTarget`,
`Proof/BoxPayload.lean`; `Rep.otree_boxTarget` gives it for a structure of boxes). The option is at any
offset `dl.length` of any allocation `kx`: a local, or a field of a node.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Sublist

/-- **`Option::<Box<T>>::take(&mut self)`**, `self` pointing to `nx`: returns `nx`, and the option at `self` is
`None`; nothing else changes. -/
theorem optBoxTake_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxTake.Names) (sz : Nat) (hb : OptBoxTake.Body prog ns sz) (hp : OptBoxTake.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp 
          (pre.set kx ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, al, kd, true, ()⟩) r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxTake.Option_take ns sz) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    by_cases hxn : kx = kn
    · -- the box points to the allocation that holds it (a cycle)
      subst hxn
      have he := hX.symm.trans hNn
      simp only [Option.some.injEq, Allocation.mk.injEq, true_and, and_true] at he
      obtain ⟨hd, rfl, rfl, rfl⟩ := he
      have hlen : dl.length + 8 + dr.length = sz := by
        have := congrArg Array.size hd
        simp only [List.size_toArray, List.length_append, optPtrBytes_length, ptrBytes_length] at this; omega
      clear hNn hd
      minirust_facts
      simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
      minirust_run 24 then minirust_return
    · subst hdn
      minirust_facts
      simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
      minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::is_some(&self)`**. -/
theorem optBoxIsSome_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxIsSome.Names) (sz : Nat) (hb : OptBoxIsSome.Body prog ns sz) (hp : OptBoxIsSome.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1
          #[.Init (if nx.isSome then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxIsSome.Option_is_some ns sz) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::is_none(&self)`**. -/
theorem optBoxIsNone_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxIsNone.Names) (sz : Nat) (hb : OptBoxIsNone.Body prog ns sz) (hp : OptBoxIsNone.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 1
          #[.Init (if nx.isSome then 0 else 1) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxIsNone.Option_is_none ns sz) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::as_ref(&self)`**: `None` for `None`, otherwise a reference to the option's own bytes
(the box is its only field). -/
theorem optBoxAsRef_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxAsRef.Names) (sz : Nat) (hb : OptBoxAsRef.Body prog ns sz) (hp : OptBoxAsRef.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxAsRef.Option_as_ref ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::as_mut(&mut self)`**: as `as_ref`. -/
theorem optBoxAsMut_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxAsMut.Names) (sz : Nat) (hb : OptBoxAsMut.Body prog ns sz) (hp : OptBoxAsMut.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8
          (optPtrBytes (nx.map fun _ => (kx, ax + dl.length))).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxAsMut.Option_as_mut ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`Option::<Box<T>>::unwrap(Some(b))`** returns the box `b`. `None` panics and has no summary. -/
theorem optBoxUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxUnwrap.Names) (sz : Nat) (hb : OptBoxUnwrap.Body prog ns sz) (hp : OptBoxUnwrap.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (kp : Nat) (ap : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      BoxTarget sz pre (some (kp, ap)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kp ap).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxUnwrap.Option_unwrap ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
  subst hdn
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

/-- **`Option::<&U>::unwrap(Some(p))`** (`U` of `sz` bytes aligned to 8: a `Box<T>` or a `T`) returns `p`, which
must be dereferenceable. -/
theorem optRefUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRefUnwrap.Names) (sz : Nat) (hb : OptRefUnwrap.Body prog ns sz) (hp : OptRefUnwrap.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (kp : Nat) (ap : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (d : List (AbstractByte BasicProvenance)) (a : Int) (al : Align) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kp]? = some ⟨d.toArray, a, al, kd, true, ()⟩ → a ≤ ap → ap + sz ≤ a + d.length → BoxAddr ap sz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kp ap).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptRefUnwrap.Option_unwrap ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out d a al kd hk hslot hr h0 h1 hP ha hle hap
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

/-- **`Option::<&mut U>::unwrap(Some(p))`**: as `optRefUnwrap_summary`. -/
theorem optRefMutUnwrap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRefMutUnwrap.Names) (sz : Nat) (hb : OptRefMutUnwrap.Body prog ns sz) (hp : OptRefMutUnwrap.Ptrs fp ns)
    (h62 : sz < 4611686018427387904) (kp : Nat) (ap : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (d : List (AbstractByte BasicProvenance)) (a : Int) (al : Align) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      pre[kp]? = some ⟨d.toArray, a, al, kd, true, ()⟩ → a ≤ ap → ap + sz ≤ a + d.length → BoxAddr ap sz →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kp ap).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kp ap).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptRefMutUnwrap.Option_unwrap ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out d a al kd hk hslot hr h0 h1 hP ha hle hap
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

end MiniRust.Library
