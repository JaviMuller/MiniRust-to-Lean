import MiniRustLean.Proof.Compose

/-!
# Drop glue as a relation between memories
-/

namespace MiniRust

/-- A drop glue function, `drop_in_place::<T>(*mut T)`, as `minimize` writes it for every `T`: the return
place `()`, one raw pointer, then its other locals `ls`, its blocks and its start block. -/
def glueFn (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, .Tuple [] ⟨0, 1, none⟩ none) :: (⟨1⟩, .Ptr (.Raw .None)) :: ls
    args := [⟨1⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

section
variable (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat)
@[minirust_unfold] theorem glueFn_locals : (glueFn ls bl st).locals =
    (⟨0⟩, .Tuple [] ⟨0, 1, none⟩ none) :: (⟨1⟩, .Ptr (.Raw .None)) :: ls := rfl
@[minirust_unfold] theorem glueFn_args : (glueFn ls bl st).args = [⟨1⟩] := rfl
@[minirust_unfold] theorem glueFn_ret : (glueFn ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem glueFn_cc : (glueFn ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem glueFn_start : (glueFn ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem glueFn_iw : (glueFn ls bl st).implicit_writes = true := rfl
end

/-- **The drop glue `n`, called on the pointer `(kx, a)` in the memory `pre`, returns in the memory
`post`**: `n` is a drop glue function of the program, and its call from any frame, with any allocations `L`
(the callers' locals, what other calls left) after `pre`, returns with `pre` turned into `post` and only
dead stack allocations added. -/
def DropsTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (kx : Nat) (a : Int) (pre post : List Allocation) : Prop :=
  (∃ p, FnAt fp n p) ∧ post.length = pre.length ∧ ∃ f ls bl st, f = glueFn ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    Reaches o (CallExitZ prog gp fp vp (post ++ L) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                      ⟨(ptrBytes kx a).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f st k x0 x1 nb ub :: cf :: callers) out c)

/-- Allocation `k` of `allocs` is live, at `a`, with `n` bytes. -/
def LiveAt (allocs : List Allocation) (k : Nat) (a : Int) (n : Nat) : Prop :=
  ∃ (d : List (AbstractByte BasicProvenance)) (al : Align) (kd : AllocationKind), d.length = n ∧
    allocs[k]? = some ⟨d.toArray, a, al, kd, true, ()⟩

theorem LiveAt.append {allocs : List Allocation} {k : Nat} {a : Int} {n : Nat} (h : LiveAt allocs k a n)
    (L : List Allocation) : LiveAt (allocs ++ L) k a n := by
  obtain ⟨d, al, kd, hd, hk⟩ := h
  exact ⟨d, al, kd, hd, getElem?_append_of_some hk⟩

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem DropsTo.append {n : FnName} {kx : Nat} {a : Int} {pre post : List Allocation}
    (h : DropsTo o prog gp fp vp n kx a pre post) (L : List Allocation) :
    DropsTo o prog gp fp vp n kx a (pre ++ L) (post ++ L) := by
  obtain ⟨hp, hl, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, by simp [hl], f, ls, bl, st, hf, hn, fun L' => ?_⟩
  rw [List.append_assoc, List.append_assoc]
  exact H (L ++ L')

theorem DropsTo.length_eq {n : FnName} {kx : Nat} {a : Int} {pre post : List Allocation}
    (h : DropsTo o prog gp fp vp n kx a pre post) : post.length = pre.length := h.2.1

end MiniRust
