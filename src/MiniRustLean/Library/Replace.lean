import MiniRustLean.Library.BundlesBox
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# `mem::replace` and `mem::take` of boxes, for every `T`

`mem::replace::<Option<Box<T>>>`, `mem::replace::<Box<T>>` and `mem::take::<Option<Box<T>>>`, as
`Library/Option.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Sublist

/-! ## Replacing the value behind a `&mut` -/

/-- `mem::replace(dest, src)`'s frame right after the `Call` (block 1 is its start block): the return place
`x0`, `dest` at `x1` and `src` at `x2`, allocations `k`, `k + 1` and `k + 2`. -/
def replaceFrame (f : Function) (k : Nat) (x0 x1 x2 : Int) (nb : BbName) (ub : Option BbName) (r : Nat)
    (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- **`mem::replace::<Option<Box<T>>>(dest, src)`**, `dest` pointing to `nx`: returns `nx`, and `dest` holds
`src`. Neither box points to the allocation that holds `dest` (no cycle). -/
theorem optBoxReplace_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nm : OptBoxReplace.Names) (sz : Nat) (hb : OptBoxReplace.Body prog nm sz) (hp : OptBoxReplace.Ptrs fp nm)
    (h62 : sz < 4611686018427387904) (nx ns : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes nx ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre nx → BoxTarget sz pre ns →
      (∀ p, nx = some p → kx ≠ p.1) → (∀ p, ns = some p → kx ≠ p.1) →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx ⟨(dl ++ optPtrBytes ns ++ dr).toArray, ax, al, kd, true, ()⟩) r raddr 8
          (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(optPtrBytes ns).toArray, x2, 8, .Stack, true, ()⟩])
          acc (replaceFrame (OptBoxReplace.mem_replace nm sz) k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 h2 hX hdl hax hrk
    hN hS hxn hxs
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩ <;> rcases ns with _ | ⟨ks, a2⟩
  · clear hN hxn
    clear hS hxs
    minirust_facts
    simp only [soloMachine, replaceFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · clear hN hxn
    replace hxs : kx ≠ ks := hxs _ rfl
    obtain ⟨hs, ds, kds, hds, hSs⟩ := hS
    minirust_facts
    simp only [soloMachine, replaceFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · replace hxn : kx ≠ kn := hxn _ rfl
    clear hS hxs
    obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    minirust_facts
    simp only [soloMachine, replaceFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · replace hxn : kx ≠ kn := hxn _ rfl
    replace hxs : kx ≠ ks := hxs _ rfl
    obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    obtain ⟨hs, ds, kds, hds, hSs⟩ := hS
    minirust_facts
    simp only [soloMachine, replaceFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`mem::replace::<Box<T>>(dest, src)`**: as `optBoxReplace_summary`. -/
theorem boxReplace_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nm : BoxReplace.Names) (sz : Nat) (hb : BoxReplace.Body prog nm sz) (hp : BoxReplace.Ptrs fp nm)
    (h62 : sz < 4611686018427387904) (kn ks : Nat) (an a2 : Int) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      BoxTarget sz pre (some (kn, an)) → BoxTarget sz pre (some (ks, a2)) → kx ≠ kn → kx ≠ ks →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx ⟨(dl ++ ptrBytes ks a2 ++ dr).toArray, ax, al, kd, true, ()⟩) r raddr 8
          (ptrBytes kn an).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a2).toArray, x2, 8, .Stack, true, ()⟩])
          acc (replaceFrame (BoxReplace.mem_replace nm sz) k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax al kd dl dr hk hslot hr h0 h1 h2 hX hdl hax hrk
    hN hS hxn hxs
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
  obtain ⟨hs, ds, kds, hds, hSs⟩ := hS
  minirust_facts
  simp only [soloMachine, replaceFrame, ptrBytes, optPtrBytes, Array.replicate,
      List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

/-- **`mem::take::<Option<Box<T>>>(dest)`**: as `take`. -/
theorem optBoxMemTake_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxMemTake.Names) (sz : Nat) (hb : OptBoxMemTake.Body prog ns sz) (hp : OptBoxMemTake.Ptrs fp ns)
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
          acc (callFrame1 (OptBoxMemTake.mem_take ns sz) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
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

end MiniRust.Library
