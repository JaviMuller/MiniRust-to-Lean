import MiniRustLean.Proof.DropGlue
import MiniRustLean.Proof.VecLayout
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.TypedAppend

/-!
# What a closure does, as a relation between memories

The iterator adaptors of `std` (`map`, `fold`, `collect`, `sum`, `position`, …) call a closure of the program, so
their summaries take what the closure does as a hypothesis, as `DropsTo` (`Proof/DropGlue.lean`) does for drop glue
and `RefCallTo` (`Proof/RefCall.lean`) for `clone`. A closure is a function whose first argument is `&mut` of its
captured environment:

* `ClosureTo … eb x pre res eb' post`: called on an argument with bytes `x` in the memory `pre`, with the environment
  `eb`, it returns `res`, the environment becomes `eb'` and the memory `post`;
* `FoldClosureTo … eb a x pre res eb' post`: the same with two arguments, the accumulator `a` and the item `x`;
* both are calls of a function of two or three arguments, `Fn2To`, `Fn3To`; the latter is also the form of the summary
  of `<I as Iterator>::fold`: the iterator, the accumulator and the closure by value.

`pre` is the memory the summary's caller speaks about. The environment is not in it: the adaptors move the closure into
their own frames, so the relations hold for an environment **anywhere behind `pre`**, in any allocation `ke` made later,
at any offset of it (`std` nests closures in closures: `map`'s environment is a field of the one `fold` gets), and for
any other allocations behind `pre`. A pure closure has `eb' = eb` and `post = pre`; for it the caller proves one
statement per item, by symbolic execution of the closure's body or from the summaries of what it calls.

The relations compose: a wrapper closure of `std` (`map_fold`, `for_each::call`, `sum`'s addition) has a theorem that
gives its relation from those of the closures it calls, and the loops need a **row** of calls (`FoldRow`): one call per
item, each in the memory, with the accumulator and the environment the one before left.
-/

namespace MiniRust

/-- `&mut E`, for a closure environment `E` of `es` bytes aligned to `ea`. -/
abbrev mutRefTy (es ea : Nat) : Ty :=
  .Ptr (.Ref .Mutable ⟨.Sized es ea, true, .Sized [], true, true⟩)

/-- A function of two arguments, as `minimize` writes it: the return place, the arguments, its other locals `ls`. -/
def fn2 (rt t1 t2 : Ty) (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, rt) :: (⟨1⟩, t1) :: (⟨2⟩, t2) :: ls
    args := [⟨1⟩, ⟨2⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

/-- A function of three arguments. -/
def fn3 (rt t1 t2 t3 : Ty) (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat) : Function :=
  { locals := (⟨0⟩, rt) :: (⟨1⟩, t1) :: (⟨2⟩, t2) :: (⟨3⟩, t3) :: ls
    args := [⟨1⟩, ⟨2⟩, ⟨3⟩], ret := ⟨0⟩, calling_convention := .Rust, blocks := bl, start := ⟨st⟩
    implicit_writes := true }

section
variable (rt t1 t2 t3 : Ty) (ls : Map LocalName Ty) (bl : Map BbName BasicBlock) (st : Nat)
@[minirust_unfold] theorem fn2_locals : (fn2 rt t1 t2 ls bl st).locals =
    (⟨0⟩, rt) :: (⟨1⟩, t1) :: (⟨2⟩, t2) :: ls := rfl
@[minirust_unfold] theorem fn2_args : (fn2 rt t1 t2 ls bl st).args = [⟨1⟩, ⟨2⟩] := rfl
@[minirust_unfold] theorem fn2_ret : (fn2 rt t1 t2 ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem fn2_cc : (fn2 rt t1 t2 ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem fn2_start : (fn2 rt t1 t2 ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem fn2_iw : (fn2 rt t1 t2 ls bl st).implicit_writes = true := rfl
@[minirust_unfold] theorem fn3_locals : (fn3 rt t1 t2 t3 ls bl st).locals =
    (⟨0⟩, rt) :: (⟨1⟩, t1) :: (⟨2⟩, t2) :: (⟨3⟩, t3) :: ls := rfl
@[minirust_unfold] theorem fn3_args : (fn3 rt t1 t2 t3 ls bl st).args = [⟨1⟩, ⟨2⟩, ⟨3⟩] := rfl
@[minirust_unfold] theorem fn3_ret : (fn3 rt t1 t2 t3 ls bl st).ret = ⟨0⟩ := rfl
@[minirust_unfold] theorem fn3_cc : (fn3 rt t1 t2 t3 ls bl st).calling_convention = .Rust := rfl
@[minirust_unfold] theorem fn3_start : (fn3 rt t1 t2 t3 ls bl st).start = ⟨st⟩ := rfl
@[minirust_unfold] theorem fn3_iw : (fn3 rt t1 t2 t3 ls bl st).implicit_writes = true := rfl
end

/-- The frame of a function of two arguments right after its `Call` (`callFrame1`, `Proof/Drop.lean`). -/
def callFrame2 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- The frame of a function of three arguments right after its `Call`. -/
def callFrame3 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

/-- A value's type, size and alignment, as the calls of an unknown function need them. -/
structure VTy where
  ty : Ty
  sz : Nat
  al : Nat

/-- The environment `eb`, in the allocation `ke` (at `ae`), between `dl` and `dr`. -/
def EnvIn (A : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl eb dr : Bytes) (ea : Nat) : Prop :=
  A[ke]? = some ⟨(dl ++ (eb ++ dr)).toArray, ae, ab, kd, true, ()⟩ ∧ (ae + dl.length) % ea = 0 ∧
    LocalAddr ae 1 (dl.length + eb.length + dr.length)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The allocations behind `pre`. -/
def Behind (pre : List Allocation) (r : Nat) : Prop := pre.length ≤ r

/-- The allocations behind `pre`, without `ke`. -/
def BehindNe (pre : List Allocation) (ke r : Nat) : Prop := pre.length ≤ r ∧ ke ≠ r

/-- The runs of the function `f` with two arguments `b1`, `b2`, called in the memory `pre`: from any frame, with any
allocations `L` (the callers' locals) behind `pre` and a return place `r` in `S`, the call returns `res` and leaves the
memory `post`. -/
def Run2 (S : Nat → Prop) (f : Function) (st : Nat) (T1 T2 R : VTy) (b1 b2 : Bytes) (pre : List Allocation)
    (res : Bytes) (post : List Allocation) : Prop :=
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → S r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
    LocalAddr x0 R.al R.sz → LocalAddr x1 T1.al T1.sz → LocalAddr x2 T2.al T2.sz →
    Reaches o (CallExit prog gp fp vp (post ++ L) r raddr R.al res.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
              ⟨b1.toArray, x1, T1.al, .Stack, true, ()⟩,
              ⟨b2.toArray, x2, T2.al, .Stack, true, ()⟩])
        acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c)

/-- The runs of the function `f` with three arguments `b1`, `b2`, `b3`, called in the memory `pre`: from any frame, with any
allocations `L` (the callers' locals) behind `pre` and a return place `r` in `S`, the call returns `res` and leaves the
memory `post`. -/
def Run3 (S : Nat → Prop) (f : Function) (st : Nat) (T1 T2 T3 R : VTy) (b1 b2 b3 : Bytes) (pre : List Allocation)
    (res : Bytes) (post : List Allocation) : Prop :=
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → S r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
    LocalAddr x0 R.al R.sz → LocalAddr x1 T1.al T1.sz → LocalAddr x2 T2.al T2.sz → LocalAddr x3 T3.al T3.sz →
    Reaches o (CallExit prog gp fp vp (post ++ L) r raddr R.al res.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
              ⟨b1.toArray, x1, T1.al, .Stack, true, ()⟩,
              ⟨b2.toArray, x2, T2.al, .Stack, true, ()⟩,
              ⟨b3.toArray, x3, T3.al, .Stack, true, ()⟩])
        acc (callFrame3 f st k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c)

/-- **The function `n` of two arguments, called on `b1`, `b2` in the memory `pre`, returns `res`, leaving the memory
`post`**, from any caller whose return place is not in `pre`. -/
def Fn2To (n : FnName) (T1 T2 R : VTy) (b1 b2 : Bytes) (pre : List Allocation) (res : Bytes)
    (post : List Allocation) : Prop :=
  post.length = pre.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 R.ty T1.ty T2.ty ls bl st ∧ FnIn prog n f ∧
  Run2 o prog gp fp vp (Behind pre) f st T1 T2 R b1 b2 pre res post

/-- **A function of three arguments** (`Iterator::fold(self, init, f)`): as `Fn2To`. -/
def Fn3To (n : FnName) (T1 T2 T3 R : VTy) (b1 b2 b3 : Bytes) (pre : List Allocation) (res : Bytes)
    (post : List Allocation) : Prop :=
  post.length = pre.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn3 R.ty T1.ty T2.ty T3.ty ls bl st ∧ FnIn prog n f ∧
  Run3 o prog gp fp vp (Behind pre) f st T1 T2 T3 R b1 b2 b3 pre res post

/-- **The closure `n`** (`FnMut(X) -> R`, its environment `es` bytes aligned to `ea`), **called on the argument `x` in
the memory `pre` with the environment `eb`, returns `res`, leaving the environment `eb'` and the memory `post`**: a call
of `n` on `&mut` of the environment, wherever that lies behind `pre`. -/
def ClosureTo (n : FnName) (es ea : Nat) (X R : VTy) (eb x : Bytes) (pre : List Allocation) (res eb' : Bytes)
    (post : List Allocation) : Prop :=
  post.length = pre.length ∧ eb'.length = eb.length ∧ (∃ p, FnAt fp n p) ∧
  ∃ f ls bl st, f = fn2 R.ty (mutRefTy es ea) X.ty ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
    pre.length ≤ ke → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea →
    Run2 o prog gp fp vp (BehindNe pre ke) f st ⟨mutRefTy es ea, 8, 8⟩ X R (ptrBytes ke (ae + dl.length)) x (pre ++ L) res
      ((post ++ L).set ke ⟨(dl ++ (eb' ++ dr)).toArray, ae, ab, kd, true, ()⟩)

/-- **The closure `n` of a fold** (`FnMut(A, X) -> A`), called on the accumulator `a` and the item `x`: as `ClosureTo`. -/
def FoldClosureTo (n : FnName) (es ea : Nat) (A X : VTy) (eb a x : Bytes) (pre : List Allocation) (res eb' : Bytes)
    (post : List Allocation) : Prop :=
  post.length = pre.length ∧ eb'.length = eb.length ∧ (∃ p, FnAt fp n p) ∧
  ∃ f ls bl st, f = fn3 A.ty (mutRefTy es ea) A.ty X.ty ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
    pre.length ≤ ke → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea →
    Run3 o prog gp fp vp (BehindNe pre ke) f st ⟨mutRefTy es ea, 8, 8⟩ A X A (ptrBytes ke (ae + dl.length)) a x (pre ++ L) res
      ((post ++ L).set ke ⟨(dl ++ (eb' ++ dr)).toArray, ae, ab, kd, true, ()⟩)

/-- The runs of the drop glue `f` on the pointer `(kx, a)`, in the memory `pre`: as in `DropsTo`. -/
def RunDrop (f : Function) (st kx : Nat) (a : Int) (pre post : List Allocation) : Prop :=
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

/-- **The drop of an environment** `eb` (behind `pre`, as in `ClosureTo`), by the glue `n`: the memory `pre` becomes `post`,
the environment's bytes stay. -/
def EnvDropsTo (n : FnName) (ea : Nat) (eb : Bytes) (pre post : List Allocation) : Prop :=
  post.length = pre.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = glueFn ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
    pre.length ≤ ke → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea →
    RunDrop o prog gp fp vp f st ke (ae + dl.length) (pre ++ L) (post ++ L)

/-- **The calls of a loop**: `j` calls of the fold closure `n` on the items `g i`, `g (i + 1)`, …, each with the
accumulator, the environment and the memory the one before left. `I` holds in the memory before every call (what the loop
itself reads: the slice of a `slice::Iter`). -/
def FoldRow (I : List Allocation → Prop) (n : FnName) (es ea : Nat) (A X : VTy) (g : Nat → Bytes) (res eb' : Bytes) (post : List Allocation) :
    Nat → Nat → Bytes → Bytes → List Allocation → Prop
  | 0, _, a, eb, pre => a = res ∧ eb = eb' ∧ pre = post
  | j + 1, i, a, eb, pre => I pre ∧ (∃ vx, TypedAt pre X.ty vx (g i)) ∧ ∃ (a1 e1 : Bytes) (m : List Allocation),
      FoldClosureTo o prog gp fp vp n es ea A X eb a (g i) pre a1 e1 m ∧ (∃ va, TypedAt m A.ty va a1) ∧ a1.length = A.sz ∧
      FoldRow I n es ea A X g res eb' post j (i + 1) a1 e1 m
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem Run2.append {S : Nat → Prop} {f : Function} {st : Nat} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run2 o prog gp fp vp S f st T1 T2 R b1 b2 pre res post) (L : List Allocation) :
    Run2 o prog gp fp vp S f st T1 T2 R b1 b2 (pre ++ L) res (post ++ L) := by
  intro L' k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7
  rw [List.append_assoc] at h1 h3
  rw [List.append_assoc post, List.append_assoc pre]
  exact h (L ++ L') k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7

theorem Run2.mono {S : Nat → Prop} {f : Function} {st : Nat} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run2 o prog gp fp vp S f st T1 T2 R b1 b2 pre res post) {S' : Nat → Prop} (hS : ∀ r, S' r → S r) :
    Run2 o prog gp fp vp S' f st T1 T2 R b1 b2 pre res post :=
  fun L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 => h L k r raddr x0 x1 x2 acc cf callers nb ub c out h1 (hS r h2)

theorem Fn2To.append {n : FnName} {T1 T2 R : VTy} {b1 b2 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Fn2To o prog gp fp vp n T1 T2 R b1 b2 pre res post) (L : List Allocation) :
    Fn2To o prog gp fp vp n T1 T2 R b1 b2 (pre ++ L) res (post ++ L) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  exact ⟨by simp [hl], hp, f, ls, bl, st, hf, hn, (H.append L).mono fun r h => by simp [Behind] at h ⊢; omega⟩

theorem Run3.append {S : Nat → Prop} {f : Function} {st : Nat} {T1 T2 T3 R : VTy} {b1 b2 b3 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run3 o prog gp fp vp S f st T1 T2 T3 R b1 b2 b3 pre res post) (L : List Allocation) :
    Run3 o prog gp fp vp S f st T1 T2 T3 R b1 b2 b3 (pre ++ L) res (post ++ L) := by
  intro L' k r raddr x0 x1 x2 x3 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 h8
  rw [List.append_assoc] at h1 h3
  rw [List.append_assoc post, List.append_assoc pre]
  exact h (L ++ L') k r raddr x0 x1 x2 x3 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 h8

theorem Run3.mono {S : Nat → Prop} {f : Function} {st : Nat} {T1 T2 T3 R : VTy} {b1 b2 b3 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run3 o prog gp fp vp S f st T1 T2 T3 R b1 b2 b3 pre res post) {S' : Nat → Prop} (hS : ∀ r, S' r → S r) :
    Run3 o prog gp fp vp S' f st T1 T2 T3 R b1 b2 b3 pre res post :=
  fun L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out h1 h2 => h L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out h1 (hS r h2)

theorem Fn3To.append {n : FnName} {T1 T2 T3 R : VTy} {b1 b2 b3 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Fn3To o prog gp fp vp n T1 T2 T3 R b1 b2 b3 pre res post) (L : List Allocation) :
    Fn3To o prog gp fp vp n T1 T2 T3 R b1 b2 b3 (pre ++ L) res (post ++ L) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  exact ⟨by simp [hl], hp, f, ls, bl, st, hf, hn, (H.append L).mono fun r h => by simp [Behind] at h ⊢; omega⟩

theorem ClosureTo.append {n : FnName} {es ea : Nat} {X R : VTy} {eb x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : ClosureTo o prog gp fp vp n es ea X R eb x pre res eb' post) (L : List Allocation) :
    ClosureTo o prog gp fp vp n es ea X R eb x (pre ++ L) res eb' (post ++ L) := by
  obtain ⟨hl, he, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨by simp [hl], he, hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' ke ae ab kd dl dr h1 h2
  rw [List.append_assoc] at h2
  rw [List.append_assoc post, List.append_assoc pre]
  simp only [List.length_append] at h1
  exact (H (L ++ L') ke ae ab kd dl dr (by omega) h2).mono fun r h => ⟨by have := h.1; simp at this; omega, h.2⟩

/-- `ClosureTo` as a summary for a caller whose locals `L` hold the environment. -/
theorem ClosureTo.call {n : FnName} {es ea : Nat} {X R : VTy} {eb x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : ClosureTo o prog gp fp vp n es ea X R eb x pre res eb' post) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 R.ty (mutRefTy es ea) X.ty ls bl st ∧ FnIn prog n f ∧
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
      LocalAddr x0 R.al R.sz → LocalAddr x1 8 8 → LocalAddr x2 X.al X.sz →
      pre.length ≤ ke → ke ≠ r → (pre ++ L)[ke]? = some ⟨eb.toArray, ae, ab, kd, true, ()⟩ → ae % ea = 0 →
      LocalAddr ae 1 eb.length →
      Reaches o (CallExit prog gp fp vp ((post ++ L).set ke ⟨eb'.toArray, ae, ab, kd, true, ()⟩) r raddr R.al res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
              ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨x.toArray, x2, X.al, .Stack, true, ()⟩])
          acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hl, he, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out ke ae ab kd g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have := H L ke ae ab kd [] [] g8 ⟨by simpa using g10, by simpa using g11, by simpa using g12⟩ [] k r raddr x0 x1 x2 acc cf callers nb ub c out
    (by simpa using g1) ⟨g2, g9⟩ (by simpa using g3) g4 g5 g6 g7
  simpa only [List.append_nil, List.nil_append, List.length_nil, Int.natCast_zero, Int.add_zero] using this

theorem FoldClosureTo.append {n : FnName} {es ea : Nat} {A X : VTy} {eb a x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : FoldClosureTo o prog gp fp vp n es ea A X eb a x pre res eb' post) (L : List Allocation) :
    FoldClosureTo o prog gp fp vp n es ea A X eb a x (pre ++ L) res eb' (post ++ L) := by
  obtain ⟨hl, he, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨by simp [hl], he, hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' ke ae ab kd dl dr h1 h2
  rw [List.append_assoc] at h2
  rw [List.append_assoc post, List.append_assoc pre]
  simp only [List.length_append] at h1
  exact (H (L ++ L') ke ae ab kd dl dr (by omega) h2).mono fun r h => ⟨by have := h.1; simp at this; omega, h.2⟩

/-- `FoldClosureTo` as a summary for a caller whose locals `L` hold the environment. -/
theorem FoldClosureTo.call {n : FnName} {es ea : Nat} {A X : VTy} {eb a x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : FoldClosureTo o prog gp fp vp n es ea A X eb a x pre res eb' post) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn3 A.ty (mutRefTy es ea) A.ty X.ty ls bl st ∧ FnIn prog n f ∧
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr A.sz A.al → LocalAddr raddr A.al A.sz →
      LocalAddr x0 A.al A.sz → LocalAddr x1 8 8 → LocalAddr x2 A.al A.sz → LocalAddr x3 X.al X.sz →
      pre.length ≤ ke → ke ≠ r → (pre ++ L)[ke]? = some ⟨eb.toArray, ae, ab, kd, true, ()⟩ → ae % ea = 0 →
      LocalAddr ae 1 eb.length →
      Reaches o (CallExit prog gp fp vp ((post ++ L).set ke ⟨eb'.toArray, ae, ab, kd, true, ()⟩) r raddr A.al res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨Array.replicate A.sz .Uninit, x0, A.al, .Stack, true, ()⟩,
              ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨a.toArray, x2, A.al, .Stack, true, ()⟩,
              ⟨x.toArray, x3, X.al, .Stack, true, ()⟩])
          acc (callFrame3 f st k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hl, he, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ke ae ab kd g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  have := H L ke ae ab kd [] [] g9 ⟨by simpa using g11, by simpa using g12, by simpa using g13⟩ [] k r raddr x0 x1 x2 x3 acc cf callers nb ub c out
    (by simpa using g1) ⟨g2, g10⟩ (by simpa using g3) g4 g5 g6 g7 g8
  simpa only [List.append_nil, List.nil_append, List.length_nil, Int.natCast_zero, Int.add_zero] using this

/-- From the drops at each place, for a glue function that is known. -/
theorem EnvDropsTo.intro {n : FnName} {ea : Nat} {eb : Bytes} {pre post : List Allocation} (hl : post.length = pre.length)
    (hp : ∃ p, FnAt fp n p) {f : Function} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat} (hf : f = glueFn ls bl st) (hn : FnIn prog n f)
    (H : ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
      pre.length ≤ ke → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea →
      DropsTo o prog gp fp vp n ke (ae + dl.length) (pre ++ L) (post ++ L)) :
    EnvDropsTo o prog gp fp vp n ea eb pre post := by
  refine ⟨hl, hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L ke ae ab kd dl dr h1 h2
  obtain ⟨-, -, f', ls', bl', st', hf', hn', h⟩ := H L ke ae ab kd dl dr h1 h2
  obtain rfl : f = f' := Option.some.inj (Eq.trans (Eq.symm hn) hn')
  have : st = st' := by
    rw [hf] at hf'; simp only [glueFn, Function.mk.injEq, BbName.mk.injEq] at hf'; tauto
  subst this
  exact h

theorem EnvDropsTo.append {n : FnName} {ea : Nat} {eb : Bytes} {pre post : List Allocation}
    (h : EnvDropsTo o prog gp fp vp n ea eb pre post) (L : List Allocation) :
    EnvDropsTo o prog gp fp vp n ea eb (pre ++ L) (post ++ L) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨by simp [hl], hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' ke ae ab kd dl dr h1 h2
  rw [List.append_assoc] at h2
  rw [List.append_assoc post, List.append_assoc pre]
  simp only [List.length_append] at h1
  exact H (L ++ L') ke ae ab kd dl dr (by omega) h2

/-- `EnvDropsTo` as a summary for a caller whose locals `L` hold the environment. -/
theorem EnvDropsTo.call {n : FnName} {ea : Nat} {eb : Bytes} {pre post : List Allocation}
    (h : EnvDropsTo o prog gp fp vp n ea eb pre post) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = glueFn ls bl st ∧ FnIn prog n f ∧
    ∀ (L : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind),
      (pre ++ L).length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre.length ≤ ke → (pre ++ L)[ke]? = some ⟨eb.toArray, ae, ab, kd, true, ()⟩ → ae % ea = 0 →
      LocalAddr ae 1 eb.length →
      Reaches o (CallExitZ prog gp fp vp (post ++ L) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                        ⟨(ptrBytes ke ae).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 f st k x0 x1 nb ub :: cf :: callers) out c) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out ke ae ab kd g1 g2 g3 g4 g5 g6 g7
  have := H L ke ae ab kd [] [] g4 ⟨by simpa using g5, by simpa using g6, by simpa using g7⟩ [] k x0 x1 acc cf callers nb ub c out
    (by simpa using g1) g2 g3
  simpa only [List.append_nil, List.nil_append, List.length_nil, Int.natCast_zero, Int.add_zero] using this

theorem FoldRow.length_eq {I : List Allocation → Prop} {n : FnName} {es ea : Nat} {A X : VTy} {g : Nat → Bytes} {res eb' : Bytes}
    {post : List Allocation} :
    ∀ {j i : Nat} {a eb : Bytes} {pre : List Allocation}, FoldRow o prog gp fp vp I n es ea A X g res eb' post j i a eb pre →
      post.length = pre.length
  | 0, _, _, _, _, h => by rw [h.2.2]
  | _ + 1, _, _, _, _, ⟨_, _, _, _, _, hc, _, _, hr⟩ => hr.length_eq.trans hc.1

theorem FoldRow.append {I : List Allocation → Prop} {n : FnName} {es ea : Nat} {A X : VTy} {g : Nat → Bytes} {res eb' : Bytes}
    {post : List Allocation} (hI : ∀ P L, I P → I (P ++ L)) (L : List Allocation) :
    ∀ {j i : Nat} {a eb : Bytes} {pre : List Allocation}, FoldRow o prog gp fp vp I n es ea A X g res eb' post j i a eb pre →
      FoldRow o prog gp fp vp I n es ea A X g res eb' (post ++ L) j i a eb (pre ++ L)
  | 0, _, _, _, _, h => ⟨h.1, h.2.1, by rw [h.2.2]⟩
  | _ + 1, _, _, _, _, ⟨hi, ⟨vx, hx⟩, a1, e1, m, hc, ⟨va, ha⟩, h1, hr⟩ =>
    ⟨hI _ _ hi, ⟨vx, hx.append L⟩, a1, e1, m ++ L, hc.append L, ⟨va, ha.append L⟩, h1, hr.append hI L⟩

/-! ## The relations in the middle of an execution

A wrapper's or a loop's proof runs on a memory `A` that starts with the caller's part `pre`. -/

/-- The allocations behind the caller's part, after a call replaced that part and the environment. -/
theorem set_env_append {m post L : List Allocation} {ke : Nat} {E1 E2 : Allocation} (h : post.length = m.length)
    (hke : m.length ≤ ke) : (post ++ ((m ++ L).set ke E1).drop m.length).set ke E2 = (post ++ L).set ke E2 := by
  rw [List.set_append_right _ _ hke, List.drop_left, List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), h,
    List.set_set]

theorem ClosureTo.at {n : FnName} {es ea : Nat} {X R : VTy} {eb x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : ClosureTo o prog gp fp vp n es ea X R eb x pre res eb' post) {A : List Allocation}
    (hA : A.take pre.length = pre) {ke : Nat} {ae : Int} {ab : Nat} {kd : AllocationKind} {dl dr : Bytes}
    (hke : pre.length ≤ ke) (hE : EnvIn A ke ae ab kd dl eb dr ea) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 R.ty (mutRefTy es ea) X.ty ls bl st ∧ FnIn prog n f ∧
    Run2 o prog gp fp vp (BehindNe pre ke) f st ⟨mutRefTy es ea, 8, 8⟩ X R (ptrBytes ke (ae + dl.length)) x A res
      ((post ++ A.drop pre.length).set ke ⟨(dl ++ (eb' ++ dr)).toArray, ae, ab, kd, true, ()⟩) := by
  have e : pre ++ A.drop pre.length = A := by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _
  obtain ⟨-, -, hp, f, ls, bl, st, hf, hn, H⟩ := h
  have := H (A.drop pre.length) ke ae ab kd dl dr hke (by rw [e]; exact hE)
  rw [e] at this
  exact ⟨hp, f, ls, bl, st, hf, hn, this⟩

theorem FoldClosureTo.at {n : FnName} {es ea : Nat} {B X : VTy} {eb a x : Bytes} {pre : List Allocation} {res eb' : Bytes}
    {post : List Allocation} (h : FoldClosureTo o prog gp fp vp n es ea B X eb a x pre res eb' post) {A : List Allocation}
    (hA : A.take pre.length = pre) {ke : Nat} {ae : Int} {ab : Nat} {kd : AllocationKind} {dl dr : Bytes}
    (hke : pre.length ≤ ke) (hE : EnvIn A ke ae ab kd dl eb dr ea) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn3 B.ty (mutRefTy es ea) B.ty X.ty ls bl st ∧ FnIn prog n f ∧
    Run3 o prog gp fp vp (BehindNe pre ke) f st ⟨mutRefTy es ea, 8, 8⟩ B X B (ptrBytes ke (ae + dl.length)) a x A res
      ((post ++ A.drop pre.length).set ke ⟨(dl ++ (eb' ++ dr)).toArray, ae, ab, kd, true, ()⟩) := by
  have e : pre ++ A.drop pre.length = A := by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _
  obtain ⟨-, -, hp, f, ls, bl, st, hf, hn, H⟩ := h
  have := H (A.drop pre.length) ke ae ab kd dl dr hke (by rw [e]; exact hE)
  rw [e] at this
  exact ⟨hp, f, ls, bl, st, hf, hn, this⟩

/-- A value stays valid in a memory that starts with the one it is valid in. -/
theorem TypedAt.of_take {pre A : List Allocation} {ty : Ty} {v : Val BasicMemory} {bs : Bytes} (h : TypedAt pre ty v bs)
    (hA : A.take pre.length = pre) : TypedAt A ty v bs := by
  have := h.append (A.drop pre.length)
  rwa [show pre ++ A.drop pre.length = A by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _] at this

/-- The return place, behind the part of the memory a call changed. -/
theorem RetSlot.swap {P P' L : List Allocation} {r : Nat} {addr : Int} {size align : Nat} (h : RetSlot (P ++ L) r addr size align)
    (hl : P'.length = P.length) (hr : P.length ≤ r) : RetSlot (P' ++ L) r addr size align := by
  unfold RetSlot at h ⊢
  rw [List.getElem?_append_right (by omega)] at h ⊢
  rw [hl]; exact h

/-- `minirust_call`'s discharger for the place of a callee's return value (`Behind`, `BehindNe`), from linear facts. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| first
      | (unfold Behind; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega)
      | (unfold BehindNe; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))

/-- The exit of a function that returns `()`: its return place is as it was. -/
theorem CallExit.unit_junk {post junk : List Allocation} {r al : Nat} {raddr : Int} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {acc : List Access} {c : Nat}
    (h : post[r]? = some ⟨#[], raddr, al, .Stack, true, ()⟩) (hj : ∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) :
    CallExit prog gp fp vp post r raddr al #[] cf callers nb out
      (soloMachine prog gp fp vp (post ++ junk) acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c) := by
  have e : post.set r ⟨#[], raddr, al, .Stack, true, ()⟩ = post := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
    rw [← h2]; exact List.set_getElem_self h1
  unfold CallExit
  rw [e]
  exact ⟨junk, acc, c, hj, rfl⟩

end MiniRust
