import MiniRustTools.Closures.Closure
import MiniRustTools.Calls.Heap

/-!
# What a function that allocates does, as a relation between memories

`Fn2To` (`MiniRustTools/Closures/Closure.lean`) is for calls that leave no new allocation. `Fn2ToH` is the same relation for a function that may allocate: a
closure passed **by value** (`FnOnce`), as `Option::map` calls it, that returns a new `Box`, or a recursive function that builds a list.

The addresses of new allocations, and with them the bytes of the result, are the allocator's choice. So the result is not an argument: a
**postcondition** `Q res post L junk` says what holds of it, where

* `res` are the bytes of the result,
* `post` is the caller's part of the memory after the call (`pre` before it; the call may change it, for example an `Rc`'s counts),
* `L` are the allocations between `pre` and those of the call: the locals of the functions that are running, which the call leaves as they were,
* `junk` are the allocations that the call made, the first one with the id `post.length + L.length`. `CallJunk` says which are still live.

The memory after the call is `post ++ L ++ junk`, with `res` in the return place.

The relation is about one call, on given arguments in a given memory. For a recursive closure it comes from the induction hypothesis.
-/

namespace MiniRust

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The postcondition of a call that may allocate: the bytes of the result, the caller's part of the memory, the locals behind it, the new
allocations. -/
abbrev HeapPost := Bytes → List Allocation → List Allocation → List Allocation → Prop

/-- **The machine after a call that may allocate**, back in the caller `cf` (now in block `nb`). The caller's part of the memory has still `n`
allocations, the locals `L` are as before, but for the return place `r`. -/
def CallExitTo (n : Nat) (L : List Allocation) (r : Nat) (raddr : Int) (R : VTy) (Q : HeapPost)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (res : Bytes) (post junk : List Allocation) (acc : List Access) (c : Nat),
    post.length = n ∧ res.length = R.sz ∧ Q res post L junk ∧
    m = soloMachine prog gp fp vp ((post ++ L).set r ⟨res.toArray, raddr, R.al, .Stack, true, ()⟩ ++ junk) acc
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c

/-- The runs of the function `f` with two arguments `b1`, `b2`, called in the memory `pre`: `Run2` with a postcondition. -/
def Run2H (f : Function) (st : Nat) (T1 T2 R : VTy) (b1 b2 : Bytes) (pre : List Allocation) (Q : HeapPost) : Prop :=
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
    LocalAddr x0 R.al R.sz → LocalAddr x1 T1.al T1.sz → LocalAddr x2 T2.al T2.sz →
    Reaches o (CallExitTo prog gp fp vp pre.length L r raddr R Q cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
              ⟨b1.toArray, x1, T1.al, .Stack, true, ()⟩,
              ⟨b2.toArray, x2, T2.al, .Stack, true, ()⟩])
        acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- **The function `n` of two arguments, called on `b1`, `b2` in the memory `pre`, returns with the postcondition `Q`**, from any caller whose
return place is not in `pre`. For a closure called by value the first argument is its environment. -/
def Fn2ToH (n : FnName) (T1 T2 R : VTy) (b1 b2 : Bytes) (pre : List Allocation) (Q : HeapPost) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 R.ty T1.ty T2.ty ls bl st ∧ FnIn prog n f ∧
  Run2H o prog gp fp vp f st T1 T2 R b1 b2 pre Q
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem CallExitTo.mono {n : Nat} {L : List Allocation} {r : Nat} {raddr : Int} {R : VTy} {Q Q' : HeapPost}
    {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitTo prog gp fp vp n L r raddr R Q cf callers nb out m)
    (hQ : ∀ res post junk, post.length = n → res.length = R.sz → Q res post L junk → Q' res post L junk) :
    CallExitTo prog gp fp vp n L r raddr R Q' cf callers nb out m := by
  obtain ⟨res, post, junk, acc, c, h1, h2, h3, h4⟩ := h
  exact ⟨res, post, junk, acc, c, h1, h2, hQ _ _ _ h1 h2 h3, h4⟩

/-- A weaker postcondition. -/
theorem Fn2ToH.mono {n : FnName} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {Q Q' : HeapPost}
    (h : Fn2ToH o prog gp fp vp n T1 T2 R b1 b2 pre Q)
    (hQ : ∀ res post L junk, post.length = pre.length → res.length = R.sz → Q res post L junk → Q' res post L junk) :
    Fn2ToH o prog gp fp vp n T1 T2 R b1 b2 pre Q' := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  exact Reaches.mono (H L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7) (fun _ h => h.mono fun _ _ _ => hQ _ _ _ _) fun _ _ h => h

/-- A call that leaves no new allocation. -/
theorem Fn2To.toH {n : FnName} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {res : Bytes} {post : List Allocation}
    (h : Fn2To o prog gp fp vp n T1 T2 R b1 b2 pre res post) (hl : res.length = R.sz) :
    Fn2ToH o prog gp fp vp n T1 T2 R b1 b2 pre
      (fun res' post' _ junk => res' = res ∧ post' = post ∧ ∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) := by
  obtain ⟨hlp, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  refine Reaches.mono (H L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7) ?_ fun _ _ h => h
  rintro m ⟨junk, acc, c, hj, hm⟩
  exact ⟨res, post, junk, acc, c, hlp, hl, ⟨rfl, rfl, hj⟩, hm⟩

/-- The exit of a summary with new heap allocations (`MiniRustTools/Calls/Heap.lean`), as one of the relation. -/
theorem CallExitH.to {post L : List Allocation} {r : Nat} {raddr : Int} {R : VTy} {res : Bytes} {ids : List Nat} {P : List Allocation → Prop}
    {Q : HeapPost} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory}
    (h : CallExitH prog gp fp vp (post ++ L) r raddr R.al res.toArray ids P cf callers nb out m) (hl : res.length = R.sz)
    (hQ : ∀ junk, CallJunk (post ++ L).length ids junk → P ((post ++ L).set r ⟨res.toArray, raddr, R.al, .Stack, true, ()⟩ ++ junk) →
      Q res post L junk) :
    CallExitTo prog gp fp vp post.length L r raddr R Q cf callers nb out m := by
  obtain ⟨junk, acc, c, hj, hP, hm⟩ := h
  exact ⟨res, post, junk, acc, c, rfl, hl, hQ _ hj hP, hm⟩

/-- The relation in a caller's memory that starts with `pre`: the allocations behind `pre` are locals. -/
theorem Fn2ToH.append {n : FnName} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {Q : HeapPost}
    (h : Fn2ToH o prog gp fp vp n T1 T2 R b1 b2 pre Q) (L : List Allocation) :
    Fn2ToH o prog gp fp vp n T1 T2 R b1 b2 (pre ++ L)
      (fun res post L' junk => ∃ p, p.length = pre.length ∧ post = p ++ L ∧ Q res p (L ++ L') junk) := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  rw [List.append_assoc pre L L'] at h1 h3 ⊢
  have h2' : pre.length ≤ r := by simp only [List.length_append] at h2; omega
  refine Reaches.mono (H (L ++ L') k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2' h3 h4 h5 h6 h7) ?_ fun _ _ h => h
  rintro m ⟨res, post, junk, acc, c, g1, g2, g3, g4⟩
  exact ⟨res, post ++ L, junk, acc, c, by simp [g1], g2, ⟨post, g1, rfl, g3⟩, by rw [g4, List.append_assoc post L L']⟩

end MiniRust
