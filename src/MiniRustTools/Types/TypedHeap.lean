import MiniRustTools.Calls.Own
import MiniRustTools.Types.TypedAt

/-!
# Values as a whole

A hypothesis `h : TypedH X ty v bs` gives the executor the decoding, encoding, validity, retagging and ABI of the value `v` of the struct or enum
type `ty`, before it unfolds the type: the unfolding is stuck on bytes that are variables. `v` is valid in the machine at hand when its
memory has the heap allocations of `X` (`heap_in`). The simprocs are in `MiniRust.Simps.Known`.
-/

namespace MiniRust

/-- Every heap allocation of `X` is in `Z` as it was; `Z` may have others, and other stack allocations. -/
def HeapIn (X Z : List Allocation) : Prop := ∀ (i : Nat) (a : Allocation), a.kind = .Heap → X[i]? = some a → Z[i]? = some a

theorem HeapIn.of_same {X Z : List Allocation} (h : SameHeap X Z) : HeapIn X Z := fun i a ha => (h.2 i a ha).mp
theorem HeapIn.append (X L : List Allocation) : HeapIn X (X ++ L) := fun _ _ _ h => by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
theorem HeapIn.trans {X Y Z : List Allocation} (h : HeapIn X Y) (h' : HeapIn Y Z) : HeapIn X Z := fun i a ha hi => h' i a ha (h i a ha hi)
theorem HeapIn.refl (X : List Allocation) : HeapIn X X := fun _ _ _ h => h

/-- `bs` represents the value `v` of type `ty` wherever the heap allocations of `X` are: `TypedAt` for a value that owns heap allocations,
kept while the function changes its own stack allocations. -/
structure TypedH (X : List Allocation) (ty : Ty) (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) : Prop where
  decode : Ty.decode ty bs = .ok (some v)
  encode : Ty.encode ty v = .ok bs
  check : ∀ (Z : List Allocation), HeapIn X Z → ∀ prog acc ipc ths a sy lk gp fp vp so se c,
    ({ prog, mem := { memory := { allocations := AllocList.ofArray (List.toArray Z) }, accesses := acc },
       intptrcast := ipc, threads := ths, active_thread := a, synchronized_threads := sy, locks := lk,
       global_ptrs := gp, fn_ptrs := fp, vtable_ptrs := vp, stdout := so, stderr := se, choices := c } :
      Machine BasicMemory).check_value v ty = .ok ()
  abi : check_abi_compatibility ty ty = true
  retag : ∀ (o : Oracle) (b : Bool) prog mem ipc (f : StackFrame BasicMemory) fs st up ts sy lk gp fp vp so se c,
    (Machine.retag_val v ty b).run' o
        (⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩ : Machine BasicMemory) =
      (.ok v, ⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩)

theorem TypedH.of_at {X : List Allocation} {ty : Ty} {bs : List (AbstractByte BasicProvenance)} (h : ∀ Z, HeapIn X Z → ∃ v, TypedAt Z ty v bs) :
    ∃ v, TypedH X ty v bs := by
  obtain ⟨v, hv⟩ := h X (.refl X)
  refine ⟨v, hv.decode, hv.encode, fun Z hZ => ?_, hv.abi, hv.retag⟩
  obtain ⟨v', hv'⟩ := h Z hZ
  obtain rfl : v' = v := by have := hv'.decode; rw [hv.decode] at this; injection this with this; injection this with this; exact this.symm
  simpa only [List.append_nil] using hv'.check []

theorem TypedH.at {X Z : List Allocation} {ty : Ty} {v : Val BasicMemory} {bs : List (AbstractByte BasicProvenance)} (h : TypedH X ty v bs)
    (hZ : HeapIn X Z) : TypedAt Z ty v bs :=
  ⟨h.decode, h.encode, fun L => h.check _ (hZ.trans (.append Z L)), h.abi, h.retag⟩

theorem HeapIn.nil (Y : List Allocation) : HeapIn [] Y := fun i a _ h => by simp at h
theorem HeapIn.app {A X Y : List Allocation} (h : HeapIn X Y) : HeapIn (A ++ X) (A ++ Y) := fun i a ha hi => by
  by_cases hl : i < A.length
  · rw [List.getElem?_append_left hl] at hi ⊢; exact hi
  · rw [List.getElem?_append_right (by omega)] at hi ⊢; exact h _ a ha hi
theorem HeapIn.cons {x y : Allocation} {X Y : List Allocation} (hx : x.kind = .Stack) (h : HeapIn X Y) : HeapIn (x :: X) (y :: Y) := fun i a ha hi => by
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rw [hx] at ha; cases ha
  | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact h i a ha hi
theorem HeapIn.cons_same {x : Allocation} {X Y : List Allocation} (h : HeapIn X Y) : HeapIn (x :: X) (x :: Y) := fun i a ha hi => by
  cases i with
  | zero => exact hi
  | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact h i a ha hi

/-- `HeapIn` of two memories of known shape. -/
macro "heap_in" : tactic => `(tactic| (
  repeat first
    | exact HeapIn.refl _
    | exact HeapIn.nil _
    | exact HeapIn.append _ _
    | (refine HeapIn.app ?_)
    | (refine HeapIn.cons rfl ?_)
    | (refine HeapIn.cons_same ?_)))

end MiniRust

namespace MiniRust.Simps.Known
open Lean Meta Simp

/-- Argument `i` of `e`. -/
def nth (e : Expr) (i : Nat) : Expr := e.getAppArgs.getD i (mkConst ``True)

/-- The hypotheses `TypedH X ty v bs`: the proof, `X`, `ty`, `v`, `bs`. -/
def typedHyps : MetaM (Array (Expr × Expr × Expr × Expr × Expr)) := do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``TypedH 4 then r := r.push (d.toExpr, nth t 0, nth t 1, nth t 2, nth t 3)
  return r

/-- Whether `ty` is a struct type with a field, or an enum type. -/
def isStruct (ty : Expr) : MetaM Bool := do
  let t ← whnfD ty
  return t.isAppOf ``Ty.Enum || t.isAppOf ``Ty.Tuple && (← whnfR (nth t 0)).isAppOf ``List.cons

/-- `simp` on the argument `i` of `e`: the new `e` and the proof of the step. -/
def argStep (e : Expr) (i : Nat) : SimpM (Expr × Option Expr) := do
  let a := nth e i
  let r ← simp a
  if r.expr == a then return (e, none)
  let args := e.getAppArgs
  let f ← withLocalDeclD `x (← inferType a) fun x => mkLambdaFVars #[x] (mkAppN e.getAppFn (args.set! i x))
  return (mkAppN e.getAppFn (args.set! i r.expr), some (← mkCongrArg f (← r.getProof)))

def same (a b : Expr) : MetaM Bool := withReducible (isDefEqGuarded a b)
/-- The same type: its name may stand for a literal type of the program. -/
def sameTy (a b : Expr) : MetaM Bool := withDefault (isDefEqGuarded a b)

/-- Rewrites `e` by `h : e = r`, after the step `p`. -/
def doneStep (p : Option Expr) (h : Expr) : SimpM Step := do
  let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | return .continue
  return .visit { expr := r, proof? := some (← match p with | none => pure h | some p => mkEqTrans p h) }
scoped simproc ↓ [minirust_unfold] decodeKnown (Ty.decode _ _) := fun e => do
  let n := e.getAppNumArgs
  if n < 2 then return .continue
  let ty := nth e (n - 2)
  unless ← isStruct ty do return .continue
  let hs ← (← typedHyps).filterM fun (_, _, t, _, _) => sameTy t ty
  if hs.isEmpty || e.appArg!.hasLooseBVars then return .continue
  let (e', p) ← argStep e (n - 1)
  for (h, _, _, _, b) in hs do
    if ← same b e'.appArg! then return ← doneStep p (← mkAppM ``TypedH.decode #[h])
  return .continue
scoped simproc ↓ [minirust_unfold] encodeKnown (Ty.encode _ _) := fun e => do
  let n := e.getAppNumArgs
  if n < 2 then return .continue
  unless ← isStruct (nth e (n - 2)) do return .continue
  for (h, _, t, v, _) in ← typedHyps do
    if (← same v e.appArg!) && (← sameTy t (nth e (n - 2))) then return ← doneStep none (← mkAppM ``TypedH.encode #[h])
  return .continue
scoped simproc ↓ [minirust_unfold] abiKnown (check_abi_compatibility _ _) := fun e => do
  if e.getAppNumArgs < 2 then return .continue
  unless ← isStruct e.appArg! do return .continue
  for (h, _, t, _, _) in ← typedHyps do
    if (← sameTy t e.appArg!) && (← sameTy t e.appFn!.appArg!) then return ← doneStep none (← mkAppM ``TypedH.abi #[h])
  return .continue
scoped simproc ↓ [minirust_unfold] retagKnown (MachineM.run' (Machine.retag_val _ _ _) _ _) := fun e => do
  let some c := e.getAppArgs.find? (·.isAppOf ``Machine.retag_val) | return .continue
  let k := c.getAppNumArgs
  if k < 3 then return .continue
  for (h, _, t, v, _) in ← typedHyps do
    if (← same v (nth c (k - 3))) && (← sameTy t (nth c (k - 2))) then
      let r ← mkAppM ``TypedH.retag #[h]
      let (xs, _, ty) ← forallMetaTelescope (← inferType r)
      let some (_, l, _) := ty.eq? | continue
      if ← sameTy l e then return ← doneStep none (← instantiateMVars (mkAppN r xs))
      let (e', p) ← argStep e (e.getAppNumArgs - 1)
      if ← sameTy l e' then return ← doneStep p (← instantiateMVars (mkAppN r xs))
  return .continue
scoped simproc ↓ [minirust_unfold] checkKnown (Machine.check_value _ _ _) := fun e => do
  let n := e.getAppNumArgs
  if n < 3 then return .continue
  for (h, X, t, v, _) in ← typedHyps do
    unless (← same v (nth e (n - 2))) && (← sameTy t e.appArg!) do continue
    let (e', p) ← argStep e (n - 3)
    let m := nth e' (n - 3)
    let some a := m.find? (fun x => x.isAppOf ``AllocList.ofArray && x.getAppNumArgs > 0) | return .continue
    let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | return .continue
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``HeapIn #[X, Z])
    let ok ← try
        let (gs, _) ← Lean.Elab.runTactic g.mvarId! (← `(tactic| ((try simp only [List.append_assoc, List.cons_append, List.nil_append]); heap_in)))
        pure gs.isEmpty
      catch _ => pure false
    unless ok do return .continue
    let r ← mkAppM ``TypedH.check #[h, Z, ← instantiateMVars g]
    let (xs, _, ty) ← forallMetaTelescope (← inferType r)
    let some (_, l, _) := ty.eq? | return .continue
    if ← sameTy l e' then return ← doneStep p (← instantiateMVars (mkAppN r xs))
    return .continue
  return .continue

end MiniRust.Simps.Known
