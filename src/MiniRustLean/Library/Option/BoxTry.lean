import MiniRustLean.Library.Bundles.Box
import MiniRustLean.Library.Rc.WeakCounts
import MiniRustLean.Library.Option.Box
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose

/-!
# `?` and `is_some_and` on an `Option` of a box

`<Option<Box<T>> as Try>::branch` and `FromResidual::from_residual`, the two halves of `x?`, and
`Option::<&Box<T>>::is_some_and` with a closure that captures nothing, for any `T`. The closure is the program's own: its call is
a hypothesis (`PredTo`), which the problem's proof supplies, and the bundle leaves its function out. An option of a box is
`optPtrBytes` with `BoxTarget`. Bundles from `rust/box3.rs`.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Sublist

-- `<Option<Box<T>> as Try>::branch(self)`.
minirust_generic_library OptBoxBranch from "../rust/box3.json" fn 14 also 20
-- `<Option<Box<T>> as FromResidual<Option<Infallible>>>::from_residual(residual)`.
minirust_generic_library OptBoxFromResidual from "../rust/box3.json" fn 15 also 21
-- `Option::<&Box<T>>::is_some_and(self, f)`, `f` a closure that captures nothing; without `f`'s body.
minirust_generic_library OptRefIsSomeAnd from "../rust/box3.json" fn 4 also 5, 9 leaving 17

/-- **`<Option<Box<T>> as Try>::branch(x)`**, the first half of `x?`: `Continue(b)` for `Some(b)`, `Break(None)` for `None`,
which have the option's own bytes. -/
theorem optBoxBranch_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxBranch.Names) (sz : Nat) (hb : OptBoxBranch.Body prog ns sz) (hp : OptBoxBranch.Ptrs fp ns)
    (h62 : sz < OBJECT_BYTES_SUP) (nx : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
      BoxTarget sz pre nx →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes nx).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(optPtrBytes nx).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxBranch.Option_branch ns sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hN
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  rcases nx with _ | ⟨kn, an⟩
  · clear hN
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return
  · obtain ⟨hn, dn, kdn, hdn, hNn⟩ := hN
    subst hdn
    minirust_facts
    simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
    minirust_run 24 then minirust_return

/-- **`<Option<Box<T>> as FromResidual<Option<Infallible>>>::from_residual(None)`**, the second half of `x?`: `None`. -/
theorem optBoxFromResidual_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptBoxFromResidual.Names) (sz : Nat) (hb : OptBoxFromResidual.Body prog ns sz) (hp : OptBoxFromResidual.Ptrs fp ns)
    (h62 : sz < OBJECT_BYTES_SUP) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 →
      LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 1 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optPtrBytes none).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨#[], x1, 1, .Stack, true, ()⟩])
          acc (callFrame1 (OptBoxFromResidual.Option_from_residual ns sz) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

/-- A closure of one argument `&Box<T>` that captures nothing and returns a `bool`, as `minimize` writes it: its other
locals `ls`, its blocks and its start block. -/
def predFn (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, .Bool) :: (⟨1⟩, .Tuple [] ⟨0, 1, none⟩ none) ::
      (⟨2⟩, .Ptr (.Ref .Immutable ⟨.Sized 8 8, true, .Sized [], true, true⟩)) :: ls
    args := [⟨1⟩, ⟨2⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

section
variable (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat)
@[minirust_unfold] theorem predFn_locals : (predFn ls bl st).locals = (⟨0⟩, .Bool) :: (⟨1⟩, .Tuple [] ⟨0, 1, none⟩ none) ::
      (⟨2⟩, .Ptr (.Ref .Immutable ⟨.Sized 8 8, true, .Sized [], true, true⟩)) :: ls := rfl
@[minirust_unfold] theorem predFn_args : (predFn ls bl st).args = [⟨1⟩, ⟨2⟩] := rfl
@[minirust_unfold] theorem predFn_ret : (predFn ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem predFn_cc : (predFn ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem predFn_start : (predFn ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem predFn_iw : (predFn ls bl st).implicit_writes = true := rfl
end

/-- **The closure `n`, called on the reference `(kb, ab)` in the memory `pre`, returns `v`** and leaves `pre` as it is: `n` is a
function of the program of that kind, and its call from any frame, with any allocations `L` (the callers' locals) after
`pre`, returns `v` into its return slot. The problem's proof supplies it, from the closure's own body. -/
def PredTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (kb : Nat) (ab : Int) (pre : List Allocation) (v : Bool) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = predFn ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 1 1 → pre.length ≤ r →
    LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 1 0 → LocalAddr x2 8 8 →
    Reaches o (CallExit prog gp fp vp (pre ++ L) r raddr 1 #[.Init (if v then 1 else 0) none] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩, ⟨#[], x1, 1, .Stack, true, ()⟩,
                      ⟨(ptrBytes kb ab).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- **`Option::<&Box<T>>::is_some_and(None, f)`** is `false`. -/
theorem optRefIsSomeAnd_none_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRefIsSomeAnd.Names) (hb : OptRefIsSomeAnd.Body prog ns) (hp : OptRefIsSomeAnd.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(optPtrBytes none).toArray, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptRefIsSomeAnd.Option_is_some_and ns) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  minirust_facts
  simp only [soloMachine, callFrame2, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 24 then minirust_return

/-- **`Option::<&Box<T>>::is_some_and(Some(p), f)`** is what the closure returns on `p`. -/
theorem optRefIsSomeAnd_some_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRefIsSomeAnd.Names) (hb : OptRefIsSomeAnd.Body prog ns) (hp : OptRefIsSomeAnd.Ptrs fp ns)
    (kb : Nat) (ab : Int) (v : Bool) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (d : List (AbstractByte BasicProvenance)) (a : Int) (al : Align) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 1 0 →
      pre[kb]? = some ⟨d.toArray, a, al, kd, true, ()⟩ → a ≤ ab → ab + 8 ≤ a + d.length → BoxAddr ab 8 →
      PredTo o prog gp fp vp ns.main__closure_0_ kb ab pre v →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if v then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab).toArray, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc (callFrame2 (OptRefIsSomeAnd.Option_is_some_and ns) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out d a al kd hk hslot hr h0 h1 h2 hB ha1 ha2 hab hf
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  obtain ⟨⟨p1, hp1⟩, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hf
  simp only [FnIn, FnAt, Map.get?] at *
  have hbl := List.lt_length_of_getElem?_some hB
  minirust_facts
  simp only [soloMachine, callFrame2, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [MiniRust.Library.predFn]
  minirust_call' hc1 entering 3
  simp only [soloMachine] at ⊢
  rcases v with _ | _ <;> minirust_run 24 then minirust_return

end MiniRust.Library
