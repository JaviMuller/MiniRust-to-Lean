import MiniRustTools.Calls.Own
import MiniRustTools.Closures.Closure

/-!
# Functions that take owned values

The statement of a function of the program whose arguments are values with heap memory, moved in, or references to a caller's local, for proofs
that call it without its body: `Takes1`, `Takes2` for one and two values by value, with the exit `CallExitO` (`MiniRustTools/Calls/Own.lean`).
`Takes1At`, `Takes2At` say it of one body: a recursive function is proved by induction with them, and `Takes2At.takes` gives its callers the
form without the body.
-/

namespace MiniRust
open MiniRust.Entry (RepV)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **The function `f` (start block `st`), called on a value that `r1` lays out in `s1` bytes, returns `rs` bytes with `post`**: `post bs es` for
the result `bs` and the values `es` that own what is left of the heap memory it took and made. -/
def Takes1At (f : Function) (st rs s1 : Nat) (r1 : RepV) (post : Bytes → List (RepV × Bytes) → Prop) : Prop :=
  ∀ (pre : List Allocation) (c : List Nat) (b1 : Bytes), Holds pre [(r1, b1)] c → c.Nodup → (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
      (ub : Option BbName) (ch : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr rs 8 → LocalAddr raddr 8 rs → LocalAddr x0 8 rs → LocalAddr x1 8 s1 →
      Reaches o (CallExitO prog gp fp vp c pre r raddr post cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate rs .Uninit, x0, 8, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out ch)

/-- `Takes1At` for two values. -/
def Takes2At (f : Function) (st rs s1 s2 : Nat) (r1 r2 : RepV) (post : Bytes → List (RepV × Bytes) → Prop) : Prop :=
  ∀ (pre : List Allocation) (c : List Nat) (b1 b2 : Bytes), Holds pre [(r1, b1), (r2, b2)] c → c.Nodup →
    (∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) →
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
      (ub : Option BbName) (ch : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr rs 8 → LocalAddr raddr 8 rs → LocalAddr x0 8 rs → LocalAddr x1 8 s1 → LocalAddr x2 8 s2 →
      Reaches o (CallExitO prog gp fp vp c pre r raddr post cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate rs .Uninit, x0, 8, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩, ⟨b2.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 f st k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch)

/-- `Takes1At` for the function `n` of the program, its body unknown. -/
def Takes1 (n : FnName) (rt t1 : Ty) (rs s1 : Nat) (r1 : RepV) (post : Bytes → List (RepV × Bytes) → Prop) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (refFn rt t1 ls bl st) ∧ Takes1At o prog gp fp vp (refFn rt t1 ls bl st) st rs s1 r1 post

/-- `Takes2At` for the function `n` of the program, its body unknown. -/
def Takes2 (n : FnName) (rt t1 t2 : Ty) (rs s1 s2 : Nat) (r1 r2 : RepV) (post : Bytes → List (RepV × Bytes) → Prop) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (fn2 rt t1 t2 ls bl st) ∧ Takes2At o prog gp fp vp (fn2 rt t1 t2 ls bl st) st rs s1 s2 r1 r2 post
end

variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
  {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem Takes1At.takes {n : FnName} {f : Function} {rt t1 : Ty} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st rs s1 : Nat} {r1 : RepV}
    {post : Bytes → List (RepV × Bytes) → Prop} (h : Takes1At o prog gp fp vp f st rs s1 r1 post) (hp : ∃ p, FnAt fp n p) (hn : FnIn prog n f)
    (hf : f = refFn rt t1 ls bl st) : Takes1 o prog gp fp vp n rt t1 rs s1 r1 post := by
  subst hf; exact ⟨hp, ls, bl, st, hn, h⟩

theorem Takes2At.takes {n : FnName} {f : Function} {rt t1 t2 : Ty} {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st rs s1 s2 : Nat} {r1 r2 : RepV}
    {post : Bytes → List (RepV × Bytes) → Prop} (h : Takes2At o prog gp fp vp f st rs s1 s2 r1 r2 post) (hp : ∃ p, FnAt fp n p) (hn : FnIn prog n f)
    (hf : f = fn2 rt t1 t2 ls bl st) : Takes2 o prog gp fp vp n rt t1 t2 rs s1 s2 r1 r2 post := by
  subst hf; exact ⟨hp, ls, bl, st, hn, h⟩

/-- A `Clone::clone` of an owned value as a call that takes nothing. `hh`: the value's allocations are on the heap. -/
theorem CallExitH.owned {α : Type} {pre : List Allocation} {r : Nat} {raddr : Int} {rp : Rep α} (hg : rp.Good) {v : α}
    (hh : ∀ A ids bs, rp A v ids bs → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap) {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {m : Machine BasicMemory} {k : Nat} (hk : pre.length = k)
    (h : ∃ (ids' : List Nat) (res : Bytes) (sz : Nat), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = sz ∧
      CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => rp A v ids' res) cf callers nb out m) :
    CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(fun A => rp A v, bs)]) cf callers nb out m := by
  subst hk
  obtain ⟨ids', res, sz, h1, h2, -, J, acc, ch, hJ, hp, rfl⟩ := h
  refine ⟨res, _, _, acc, ch, rfl, .new (ks := ids') (by simpa using hJ) (by simpa using h1) h2 (.of_good hg _) hp fun i hi a ha => ?_, rfl⟩
  obtain ⟨a', e1, e2⟩ := hh _ _ _ hp i hi
  rw [e1] at ha; cases ha; exact e2

end MiniRust
