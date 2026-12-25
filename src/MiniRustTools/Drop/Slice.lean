import MiniRustTools.Drop.Glue
import MiniRustTools.Types.VecLayout

/-!
# The drop glue of a slice as a relation between memories

`drop_in_place::<[T]>(*mut [T])`, which `Vec::<T>::drop` calls for the elements: `DropsSliceTo`, as `DropsTo`
(`MiniRustTools/Drop/Glue.lean`) for a slice: the pointer is wide, and the call returns into a place of the caller.
-/

namespace MiniRust

/-- `drop_in_place::<[T]>`, as `minimize` writes it for every `T`: the return place `()`, one raw slice pointer,
then its other locals `ls`, its blocks and its start block. -/
def sliceGlueFn (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, .Tuple [] ⟨0, 1, none⟩ none) :: (⟨1⟩, .Ptr (.Raw .ElementCount)) :: ls
    args := [⟨1⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

section
variable (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat)
@[minirust_unfold] theorem sliceGlueFn_locals : (sliceGlueFn ls bl st).locals =
    (⟨0⟩, .Tuple [] ⟨0, 1, none⟩ none) :: (⟨1⟩, .Ptr (.Raw .ElementCount)) :: ls := rfl
@[minirust_unfold] theorem sliceGlueFn_args : (sliceGlueFn ls bl st).args = [⟨1⟩] := rfl
@[minirust_unfold] theorem sliceGlueFn_ret : (sliceGlueFn ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem sliceGlueFn_cc : (sliceGlueFn ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem sliceGlueFn_start : (sliceGlueFn ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem sliceGlueFn_iw : (sliceGlueFn ls bl st).implicit_writes = true := rfl
end

/-- **The drop glue `n` of a slice, called on the pointer with bytes `pb` and the length `len` in the memory
`pre`, returns in the memory `post`**: its call from any frame, with any allocations `L` after `pre` (the
callers' locals, among them the slot `r` of the result `()`), returns with `pre` turned into `post` and only dead
stack allocations added. -/
def DropsSliceTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (pb : Bytes) (len : Int) (pre post : List Allocation) : Prop :=
  (∃ p, FnAt fp n p) ∧ post.length = pre.length ∧ ∃ f ls bl st, f = sliceGlueFn ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 →
    LocalAddr x0 1 0 → LocalAddr x1 8 16 →
    Reaches o (CallExit prog gp fp vp (post ++ L) r raddr 1 #[] cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                      ⟨(pb ++ (u64Bytes len).toList).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem DropsSliceTo.append {n : FnName} {pb : Bytes} {len : Int} {pre post : List Allocation}
    (h : DropsSliceTo o prog gp fp vp n pb len pre post) (L : List Allocation) :
    DropsSliceTo o prog gp fp vp n pb len (pre ++ L) (post ++ L) := by
  obtain ⟨hp, hl, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, by simp [hl], f, ls, bl, st, hf, hn, fun L' k r raddr x0 x1 acc cf callers nb ub c out hk hr => ?_⟩
  rw [List.append_assoc, List.append_assoc] at *
  exact H (L ++ L') k r raddr x0 x1 acc cf callers nb ub c out hk (by simp at hr; omega)

theorem DropsSliceTo.length_eq {n : FnName} {pb : Bytes} {len : Int} {pre post : List Allocation}
    (h : DropsSliceTo o prog gp fp vp n pb len pre post) : post.length = pre.length := h.2.1

/-- The memory after the buffer `p` (data `d`) of a `Vec` is freed: nothing to free if it never allocated. -/
def vecFree (A : List Allocation) (al : Nat) (p : Option (Nat × Int)) (d : Bytes) : List Allocation :=
  match p with
  | none => A
  | some (k, a) => A.set k ⟨d.toArray, a, al, .Heap, false, ()⟩

@[simp, minirust_length] theorem vecFree_length (A : List Allocation) (al : Nat) (p : Option (Nat × Int))
    (d : Bytes) : (vecFree A al p d).length = A.length := by
  rcases p with _ | ⟨k, a⟩ <;> simp [vecFree]

end MiniRust
