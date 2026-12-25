import MiniRustTools.Drop.Glue
import MiniRustTools.Types.VecLayout
import MiniRustTools.Types.TypedAt

/-!
# A function of one reference, by what it returns

`RefCallTo`: a function with one argument, a reference to a value, that writes no memory of its caller, given by
its result on one value. `<T as Clone>::clone(&self)` and `<T as IsZero>::is_zero(&self)` are such functions: their
bodies depend on `T`, so the summaries of the generic functions that call them (`Vec::extend_with`, `from_elem`)
take the call as a hypothesis, as `DropsSliceTo` (`MiniRustTools/Drop/Slice.lean`) does for the drop of the elements.
-/

namespace MiniRust

/-- `&T`, for a `T` of `sz` bytes aligned to `al` without interior mutability. -/
abbrev sharedRefTy (sz al : Nat) : Ty :=
  .Ptr (.Ref .Immutable ⟨.Sized sz al, true, .Sized [], true, true⟩)

/-- A function of one argument, as `minimize` writes it: the return place, of type `rt`, the argument, of type `at`,
then its other locals `ls`, its blocks and its start block. -/
def refFn (rt pt : Ty) (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, rt) :: (⟨1⟩, pt) :: ls
    args := [⟨1⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

section
variable (rt pt : Ty) (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat)
@[minirust_unfold] theorem refFn_locals : (refFn rt pt ls bl st).locals = (⟨0⟩, rt) :: (⟨1⟩, pt) :: ls := rfl
@[minirust_unfold] theorem refFn_args : (refFn rt pt ls bl st).args = [⟨1⟩] := rfl
@[minirust_unfold] theorem refFn_ret : (refFn rt pt ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem refFn_cc : (refFn rt pt ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem refFn_start : (refFn rt pt ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem refFn_iw : (refFn rt pt ls bl st).implicit_writes = true := rfl
end

/-- **The function `n`, called on a reference to the bytes `pl` (a value of `sz` bytes aligned to `al`), returns `res`**,
a value of type `rt` (`rs` bytes aligned to `ra`), and changes nothing else: its call from any frame, in any memory
that holds `pl` in a live allocation `kx`, behind any `dl` and before any `dr`. -/
def RefCallTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (sz al : Nat) (rt : Ty) (rs ra : Nat) (pl res : Bytes) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn rt (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
    pre.length = k → RetSlot pre r raddr rs ra → LocalAddr raddr ra rs → LocalAddr x0 ra rs → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨(dl ++ pl ++ dr).toArray, ax, ab, kd, true, ()⟩ → (ax + dl.length) % al = 0 →
    LocalAddr ax 1 (dl.length + pl.length + dr.length) → kx ≠ r →
    Reaches o (CallExit prog gp fp vp pre r raddr ra res.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate rs .Uninit, x0, ra, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

/-- A `RefCallTo` on a value that is a whole allocation (a local). -/
theorem RefCallTo.whole {n : FnName} {sz al : Nat} {rt : Ty} {rs ra : Nat} {pl res : Bytes}
    (h : RefCallTo o prog gp fp vp n sz al rt rs ra pl res) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn rt (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr rs ra → LocalAddr raddr ra rs → LocalAddr x0 ra rs → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨pl.toArray, ax, ab, kd, true, ()⟩ → LocalAddr ax al pl.length → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr ra res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate rs .Uninit, x0, ra, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd h1 h2 h3 h4 h5 h6 ⟨h7, h8, h9⟩ h10
  simpa using H pre k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd [] [] h1 h2 h3 h4 h5 (by simpa using h6)
    (by simpa using h7) ⟨by simp, h8, by simpa using h9⟩ h10

/-- `minirust_call`'s discharger for a callee's `TypedAt` hypothesis of a value without pointers: `TypedBytes` of the
caller's context, in any memory. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      refine TypedBytes.at ?_ _
      assumption))

end MiniRust
