import MiniRustLean.Library.Drop.Owned
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.Drop
import MiniRustLean.Proof.TypedAppend
import SB0002.Base

/-! SB-0002: typed values as a whole, and the tactics for owned values at calls, drops and returns. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `Vec<u8>::clone` with the name `n`: the statement of `vecClone1_summary` and `vecClone1_zero_summary` for a field of a rope. -/
def ClonesVec (n : FnName) (frame : Nat → Int → Int → BbName → Option BbName → Nat → Int → StackFrame BasicMemory) : Prop :=
  ∀ (v : List Int) (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (b dr : Bytes) (ids : List Nat), v.length < OBJECT_BYTES_SUP →
    pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 →
    vecR v pre ids b → pre[kx]? = some ⟨(b ++ dr).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax (24 + dr.length) → kx ≠ r →
    Reaches o (CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(vecR v, bs)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
        acc (frame k x0 x1 nb ub r raddr :: cf :: callers) out c)

/-- The library's functions that `clone` calls. -/
structure CloLib (ns : Clo.Names) (nX : BoxNew.Names) : Prop where
  bX : BoxNew.Body prog nX 48 ropeTy 48
  pX : BoxNew.Ptrs fp nX
  eX : nX.Box_new = ns.Box_new
  g0 : ∃ (ag : Int) (kg : Nat), List.lookup nX.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < U64_MOD
end


end MiniRust.VGTest.SB0002

namespace MiniRust
open MiniRust.Entry (RepV LocalV GoodV)

/-- At the return: the caller's place `r` is written. -/
theorem Own.ret {c : List Nat} {pre X Y : List Allocation} {es : List (RepV × Bytes)} {r : Nat} {x y : Allocation} (h : Own c pre X es)
    (hr : pre[r]? = some x) (hx : x.kind = .Stack) (hc : r ∉ c) (hk : ∀ i, i < pre.length → i ≠ r → Y[i]? = X[i]?) (hY : Y[r]? = some y)
    (hy : y.kind = .Stack) (hs : SameHeap X Y) : Own c (pre.set r y) Y es := by
  obtain ⟨S, h⟩ := h
  have hrl := (List.getElem?_eq_some_iff.mp hr).1
  have hS : ∀ i ∈ S, Y[i]? = X[i]? := fun i hi => by
    have h1 := List.getElem?_eq_getElem (h.holds.lt i hi)
    rw [h1]; exact (hs.2 i _ (h.heapS i hi _ h1)).mp h1
  have hC : ∀ i ∈ c, Y[i]? = X[i]? := fun i hi => hk i (h.clt i hi) fun e => hc (e ▸ hi)
  refine ⟨S, by rw [List.length_set]; exact Nat.le_trans h.len hs.1, fun i hi => by rw [List.length_set]; exact h.clt i hi, fun i hi hn => ?_,
    fun i a h1 h2 h3 h4 => h.live i a ((hs.2 i a h3).mpr h1) (by rwa [List.length_set] at h2) h3 h4, h.nodup,
    fun i hi => by rw [List.length_set]; exact h.src i hi, fun i hi a ha => h.heap i hi a (hC i hi ▸ ha),
    fun i hi a ha => h.heapS i hi a (hS i hi ▸ ha), h.holds.frame hS⟩
  rw [List.length_set] at hi
  by_cases he : i = r
  · subst he; rw [hY, List.getElem?_set_self hi]
  · rw [hk i hi he, List.getElem?_set_ne (fun e => he e.symm)]; exact h.keep i hi hn

/-- A function that takes nothing owns nothing at its start. -/
theorem Own.nothing (pre : List Allocation) : Own [] pre pre [] := Own.start .nil rfl (by simp)

/-- A call that takes nothing. -/
theorem Own.more {c : List Nat} {pre X Y M : List Allocation} {es gs : List (RepV × Bytes)} (h : Own c pre X es) (hk : ∀ i, i < pre.length → Y[i]? = X[i]?)
    (hs : SameHeap X Y) (hL : LeftOwn [] Y M gs) : Own c pre M (gs ++ es) := by
  obtain ⟨c', h1, -, -, h2⟩ := Own.call (es := []) (fs := es) h
  obtain rfl : c' = [] := h1
  exact h2 Y M gs hk hs hL

/-! ## The check of an opaque value in the machine at hand -/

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

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem optPtr_eight (p : Option (Nat × Int)) : ∃ p0 p1 p2 p3 p4 p5 p6 p7, optPtrBytes p = [p0, p1, p2, p3, p4, p5, p6, p7] := by
  have h := optPtrBytes_length p
  match optPtrBytes p, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem cells8 {l : Bytes} (h : l.length = 8) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, l = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

/-- The addresses of `clone`'s locals. -/
structure CloA where
  (x0 x1 a5 a12 a20 a21 a22 a23 a2 a3 a4 : Int)
structure CloA.Ok (a : CloA) : Prop where
  h0 : LocalAddr a.x0 8 48
  h1 : LocalAddr a.x1 8 8
  h5 : LocalAddr a.a5 8 8
  h12 : LocalAddr a.a12 8 8
  h20 : LocalAddr a.a20 8 8
  h21 : LocalAddr a.a21 8 8
  h22 : LocalAddr a.a22 8 8
  h23 : LocalAddr a.a23 8 8
  h2 : LocalAddr a.a2 8 48
  h3 : LocalAddr a.a3 8 8
  h4 : LocalAddr a.a4 8 8
/-- What the locals that are not used any more hold. -/
structure CloB where
  (b5 b12 b20 b21 b22 b23 : Bytes)
structure CloB.Ok (b : CloB) : Prop where
  h5 : b.b5.length = 8
  h12 : b.b12.length = 8
  h20 : b.b20.length = 8
  h21 : b.b21.length = 8
  h22 : b.b22.length = 8
  h23 : b.b23.length = 8

/-- `clone`'s first eleven locals, once the left child's copy `L` (an `Option<Box<Rope>>`) is made; then `J`. -/
def cloMem (pre : List Allocation) (a : CloA) (B : CloB) (kx : Nat) (ax : Int) (L : Bytes) (J : List Allocation) : List Allocation :=
  pre ++ ⟨Array.replicate 48 .Uninit, a.x0, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx ax).toArray, a.x1, 8, .Stack, true, ()⟩ ::
    ⟨B.b5.toArray, a.a5, 8, .Stack, true, ()⟩ :: ⟨B.b12.toArray, a.a12, 8, .Stack, true, ()⟩ :: ⟨B.b20.toArray, a.a20, 8, .Stack, true, ()⟩ ::
    ⟨B.b21.toArray, a.a21, 8, .Stack, true, ()⟩ :: ⟨B.b22.toArray, a.a22, 8, .Stack, true, ()⟩ :: ⟨B.b23.toArray, a.a23, 8, .Stack, true, ()⟩ ::
    ⟨Array.replicate 48 .Uninit, a.a2, 8, .Stack, true, ()⟩ :: ⟨L.toArray, a.a3, 8, .Stack, true, ()⟩ ::
    ⟨(ptrBytes kx (ax + 24)).toArray, a.a4, 8, .Stack, true, ()⟩ :: J

/-- `clone`'s frame in block `b`, with the locals `ls` after the first eleven. -/
def cloFr (ns : Clo.Names) (b : Nat) (n : Nat) (a : CloA) (ls : List (LocalName × ThinPointer BasicProvenance)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := Clo.Rope_clone ns
    locals := (⟨0⟩, ⟨a.x0, some (⟨n⟩, ())⟩) :: (⟨1⟩, ⟨a.x1, some (⟨n + 1⟩, ())⟩) :: (⟨5⟩, ⟨a.a5, some (⟨n + 2⟩, ())⟩) :: (⟨12⟩, ⟨a.a12, some (⟨n + 3⟩, ())⟩) ::
      (⟨20⟩, ⟨a.a20, some (⟨n + 4⟩, ())⟩) :: (⟨21⟩, ⟨a.a21, some (⟨n + 5⟩, ())⟩) :: (⟨22⟩, ⟨a.a22, some (⟨n + 6⟩, ())⟩) :: (⟨23⟩, ⟨a.a23, some (⟨n + 7⟩, ())⟩) ::
      (⟨2⟩, ⟨a.a2, some (⟨n + 8⟩, ())⟩) :: (⟨3⟩, ⟨a.a3, some (⟨n + 9⟩, ())⟩) :: (⟨4⟩, ⟨a.a4, some (⟨n + 10⟩, ())⟩) :: ls
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩, next_stmt := 0, extra := () }

/-- The left child is copied (block 6). -/
def At6 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Clo.Names) (l : T) (pre : List Allocation) (kx : Nat) (ax : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (a : CloA) (B : CloB) (L : Bytes) (J : List Allocation) (acc : List Access) (c : Nat), a.Ok ∧ B.Ok ∧
    NoStack J ∧ Own [] pre (cloMem pre a B kx ax L J) [(optR l, L)] ∧
    M = soloMachine prog gp fp vp (cloMem pre a B kx ax L J) acc (cloFr ns 6 pre.length a [] nb ub r raddr :: cf :: callers) out c

/-- Both children are copied (block 11). -/
def At11 (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Clo.Names) (l r' : T) (pre : List Allocation) (kx : Nat) (ax : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (M : Machine BasicMemory) : Prop :=
  ∃ (a : CloA) (B : CloB) (L R : Bytes) (a10 a11 : Int) (I J : List Allocation) (acc : List Access) (c : Nat), a.Ok ∧ B.Ok ∧ LocalAddr a10 8 8 ∧ LocalAddr a11 8 8 ∧
    NoStack I ∧ NoStack J ∧
    Own [] pre (cloMem pre a B kx ax L (I ++ ⟨R.toArray, a10, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx (ax + 32)).toArray, a11, 8, .Stack, true, ()⟩ :: J))
      [(optR r', R), (optR l, L)] ∧
    M = soloMachine prog gp fp vp
      (cloMem pre a B kx ax L (I ++ ⟨R.toArray, a10, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx (ax + 32)).toArray, a11, 8, .Stack, true, ()⟩ :: J)) acc
      (cloFr ns 11 pre.length a [(⟨10⟩, ⟨a10, some (⟨pre.length + (I.length + 11)⟩, ())⟩), (⟨11⟩, ⟨a11, some (⟨pre.length + (I.length + 12)⟩, ())⟩)] nb ub r raddr :: cf :: callers) out c

/-- **The statement of `clone`** for the rope `t`. -/
def Clones (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Clo.Names) (t : T) : Prop :=
  ∀ (pre : List Allocation) (b : Bytes) (ids : List Nat) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind), ropeR t pre ids b →
      pre.length = k → RetSlot pre r raddr 48 8 → LocalAddr raddr 8 48 → LocalAddr x0 8 48 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 48 → kx ≠ r →
      Reaches o (CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(ropeR t, bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Clo.Rope_clone ns) 16 k x0 x1 nb ub r raddr :: cf :: callers) out c)

end MiniRust.VGTest.SB0002

/-!
# Values as a whole

A hypothesis `h : TypedH X ty v bs` gives the executor the decoding, encoding, validity, retagging and ABI of the value `v` of the struct or enum
type `ty`, before it unfolds the type: the unfolding is stuck on bytes that are variables. `v` is valid in the machine at hand when its
memory has the heap allocations of `X` (`heap_in`).
-/
namespace MiniRust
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

namespace Simps.Known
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
end Simps.Known
end MiniRust

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)

theorem vecR_typed {X : List Allocation} {v : List Int} {ids : List Nat} {b : Bytes} (h : vecR v X ids b) : ∃ w, TypedH X vecT w b := by
  obtain ⟨cap, pv, rfl, hv⟩ := vecR_hdr h
  exact TypedH.of_at fun Z _ => ⟨_, (vec_typed hv).at Z⟩

theorem optR_typed {X : List Allocation} {t : T} {ids : List Nat} {b : Bytes} (h : optR t X ids b) : ∃ w, TypedH X (optBoxTy 48 8) w b := by
  refine TypedH.of_at fun Z hZ => ?_
  have h' : optR t Z ids b := (optR_good t).local_ _ _ _ _ (fun i hi => by
    obtain ⟨a, h1, h2⟩ := optR_heap h i hi
    rw [h1]; exact hZ i a h2 h1) h
  obtain ⟨p, rfl, hp, -⟩ := optR_ptr h'
  exact ⟨_, TypedAt.optBox (by decide) hp⟩
end MiniRust.VGTest.SB0002

namespace MiniRust
open Lean Elab Tactic Meta
/-- The position of the allocation of address `a` in the list `l`, as the tactics write positions: `pre.length + (J.length + 3)` for the
allocation behind `pre`, three literal ones and `J`. -/
partial def posOf (a l : Expr) : MetaM (Option Expr) := do
  let l := l.consumeMData
  if l.isAppOfArity ``List.cons 3 then
    let hd ← whnfR (l.getArg! 1)
    if hd.isAppOf ``Allocation.mk && hd.getAppArgs.any (· == a) then return some (mkNatLit 0)
    let some e ← posOf a (l.getArg! 2) | return none
    if let some n := e.nat? then return some (mkNatLit (n + 1))
    if e.isAppOfArity ``HAdd.hAdd 6 then
      if let some n := (e.getArg! 5).nat? then return some (← mkAdd (e.getArg! 4) (mkNatLit (n + 1)))
    return some (← mkAdd e (mkNatLit 1))
  if l.isAppOfArity ``HAppend.hAppend 6 then
    let some e ← posOf a (l.getArg! 5) | return none
    let n ← mkAppM ``List.length #[l.getArg! 4]
    if e.nat? == some 0 then return some n
    return some (← mkAdd n e)
  return none
/-- `h : k = …`, the position of the allocation of address `a`, in the form of `posOf`. -/
elab "pos_canon " h:ident a:ident : tactic => withMainContext do
  let av := (← getLocalDeclFromUserName a.getId).toExpr
  let tgt ← instantiateMVars (← getMainTarget)
  let ls := (tgt.find? fun e => e.isAppOfArity ``HAppend.hAppend 6 && (e.getArg! 0).isAppOf ``List && !(e.getArg! 0).appArg!.isAppOf ``AbstractByte && (e.getArg! 5).hasAnyFVar (· == av.fvarId!))
  let some l := ls | throwError "pos_canon: no list of allocations with {av}"
  let some e ← posOf av l | throwError "pos_canon: {av} is not the address of an allocation of the list{indentExpr l}"
  let some (_, k, _) := (← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)).eq? | throwError "pos_canon: not an equation"
  let t ← Term.exprToSyntax (← mkEq k e)
  evalTactic (← `(tactic| replace $h : $t := by omega))

/-- The smallest different parts of `a` and `b` (up to reducible unfolding). -/
partial def diffs (a b : Expr) (n : Nat) : MetaM (Array (Expr × Expr)) := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if ← withAssignableSyntheticOpaque (withReducible (isDefEq a b)) then return #[]
  if n > 0 && a.getAppFn.constName? == b.getAppFn.constName? && a.getAppFn.isConst && a.getAppNumArgs == b.getAppNumArgs then
    let mut r := #[]
    for x in a.getAppArgs, y in b.getAppArgs do r := r ++ (← diffs x y (n - 1))
    if r.size > 0 then return r
  return #[(a, b)]
/-- `rfl`, or the parts where the two sides differ. -/
elab "rfl_or_diff" : tactic => withMainContext do
  let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? | throwError "not an equation"
  let r ← diffs a b 60
  if r.isEmpty then evalTactic (← `(tactic| with_reducible rfl))
  else
    -- numbers written in two ways: `omega` proves them equal
    let mut done : Array Expr := #[]
    for (x, y) in r do
      if (← whnfR (← inferType x)).isConstOf ``Nat && !done.contains y then
        let xs ← Term.exprToSyntax x; let ys ← Term.exprToSyntax y
        if ← (do evalTactic (← `(tactic| rw [show ($ys : Nat) = $xs from by omega])); pure true) <|> pure false then done := done.push y
    if (← getUnsolvedGoals).isEmpty then return
    if done.size > 0 then
      let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? | throwError "not an equation"
      if (← diffs a b 60).isEmpty then return ← evalTactic (← `(tactic| with_reducible rfl))
    let mut m := m!"DIFF"
    for (x, y) in r do m := m ++ m!"\n{x}\n  =?=\n{y}"
    throwError m!"{m}\nSTUCK\n{(← getMainGoal)}"

/-- The parts of the list `l` before and behind its element `y`. -/
partial def splitList (y l : Expr) : MetaM (Option (Expr × Expr)) := do
  let l ← instantiateMVars l.consumeMData
  if l.isAppOfArity ``List.cons 3 then
    if ← withReducible (isDefEq (l.getArg! 1) y) then return some (← mkAppOptM ``List.nil #[l.getArg! 0], l.getArg! 2)
    let some (m, n) ← splitList y (l.getArg! 2) | return none
    return some (← mkAppM ``List.cons #[l.getArg! 1, m], n)
  if l.isAppOfArity ``HAppend.hAppend 6 then
    let some (m, n) ← splitList y (l.getArg! 5) | return none
    return some (← mkAppM ``HAppend.hAppend #[l.getArg! 4, m], n)
  return none
/-- Proves `l = ?m ++ y :: ?n`. -/
elab "split_list" : tactic => withMainContext do
  let some (_, l, r) := (← instantiateMVars (← getMainTarget)).eq? | throwError "split_list: not an equation"
  unless r.isAppOfArity ``HAppend.hAppend 6 && (r.getArg! 5).isAppOfArity ``List.cons 3 do throwError "split_list: no list with an element to find"
  let some (m, n) ← splitList ((r.getArg! 5).getArg! 1) l | throwError "split_list: the element is not in the list"
  unless ← withAssignableSyntheticOpaque (isDefEq (r.getArg! 4) m <&&> isDefEq ((r.getArg! 5).getArg! 2) n) do throwError "split_list: the parts are not free"
  evalTactic (← `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append]))

/-- `minirust_split_new`, with the equation of the junk substituted. -/
macro "split_new " hcj:ident hpost:ident hkn:ident : tactic => `(tactic| (
    have hsplit := CallJunk.split $hcj (by simp) $hpost (by simpa using $hkn)
    clear $hcj $hpost $hkn
    obtain ⟨j₁, j₂, hj, $hkn, hd₁, hd₂⟩ := hsplit
    subst hj
    simp at $hkn:ident
    have hnoheap₁ := CallExit.junk_noHeap hd₁
    have hnoheap₂ := CallExit.junk_noHeap hd₂))

/-- Keeps the hypothesis `o` through a walk, which clears the facts that name dead locals; `show_own o` gives it back. -/
macro "hide_own " o:ident : tactic => `(tactic| replace $o := PLift.up $o)
macro "show_own " o:ident : tactic => `(tactic| replace $o := PLift.down $o)

/-- The lists of a call's exit, with the write in place. -/
macro "norm_exit" "at" hs:(ppSpace colGt ident)+ : tactic => `(tactic| simp (disch := omega) only [List.set_append_right, List.set_append_left, Nat.add_sub_cancel_left,
  Nat.sub_self, List.set_cons_succ, List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub] at $hs*)
/-- The same for the goal. -/
macro "norm_goal" : tactic => `(tactic| simp (disch := omega) only [List.set_append_right, List.set_append_left, Nat.add_sub_cancel_left,
  Nat.sub_self, List.set_cons_succ, List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub])

end MiniRust

/-! Ownership across the calls of a function that takes nothing. -/
namespace MiniRust
open MiniRust.Entry (RepV LocalV GoodV)

theorem getElem?_set_lt {X : List Allocation} {n r : Nat} (h : n ≤ r) (y : Allocation) : ∀ i, i < n → (X.set r y)[i]? = X[i]? := fun i hi => by
  rw [List.getElem?_set_ne (by omega)]

/-- After a call that took nothing and wrote its result to the local `r`. -/
theorem Own.after {c : List Nat} {pre X M : List Allocation} {es gs : List (RepV × Bytes)} {r : Nat} {x y : Allocation} (h : Own c pre X es) (hr : pre.length ≤ r)
    (hx : X[r]? = some x) (hxk : x.kind = .Stack) (hy : y.kind = .Stack) (hL : LeftOwn [] (X.set r y) M gs) : Own c pre M (gs ++ es) :=
  h.more (getElem?_set_lt hr y) (SameHeap.set hx hxk hy) hL

theorem Holds.good {X : List Allocation} {e : RepV × Bytes} {es : List (RepV × Bytes)} {S : List Nat} (h : Holds X (e :: es) S) : GoodV e.1 := by
  obtain ⟨_, _, -, h, -⟩ := h; exact h

/-- **The drop of the value `e`**: its allocations `c'` die, the rest of the memory stays (`Seg`), the other values are owned as before. -/
theorem Own.dropped {c : List Nat} {pre X : List Allocation} {e : RepV × Bytes} {es : List (RepV × Bytes)} (h : Own c pre X (e :: es)) :
    ∃ c', e.1 X c' e.2 ∧ c'.Nodup ∧ (∀ i ∈ c', ∃ a, X[i]? = some a ∧ a.kind = .Heap) ∧ Seg c' 0 X (killAll X c') ∧
      ∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (killAll X c' ++ J) es := by
  obtain ⟨c', ⟨i, _, rfl, -, h1, rfl⟩, h2, h3, h4⟩ := Own.call (es := [e]) (fs := es) h
  rw [List.append_nil] at h2 h3 h4
  have hg : GoodV e.1 := by obtain ⟨S, hS⟩ := h; exact hS.holds.good
  have hlt : ∀ k ∈ i, k < X.length := hg.bound _ _ _ h1
  have hhp : ∀ k ∈ i, ∃ a, X[k]? = some a ∧ a.kind = .Heap := fun k hk =>
    ⟨_, List.getElem?_eq_getElem (hlt k hk), h3 k hk _ (List.getElem?_eq_getElem (hlt k hk))⟩
  have hd : ∀ k ∈ i, ∀ a, (killAll X i)[k]? = some a → a.live = false ∧ a.kind = .Heap := fun k hk a ha => by
    obtain ⟨a', g1, g2⟩ := hhp k hk
    rw [killAll_getElem?, g1] at ha
    simp only [hk, if_true, Option.map_some, Option.some.injEq] at ha
    subst ha; exact ⟨rfl, g2⟩
  refine ⟨i, h1, h2, hhp, ⟨length_killAll _ _, fun k _ hk => killAll_getElem?_of_not_mem (by simpa using hk), fun k hk => ?_⟩, fun J hJ => ?_⟩
  · rw [Nat.zero_add] at hk
    exact ⟨fun a ha => h3 k hk a ha, fun a ha => (hd k hk a ha).2⟩
  · exact h4 X _ [] (fun _ _ => rfl) (.refl _) (LeftOwn.kill hJ (length_killAll _ _) (fun k hk => killAll_getElem?_of_not_mem hk) hd hlt)

theorem SameHeap.cons_same {x : Allocation} {X Y : List Allocation} (h : SameHeap X Y) : SameHeap (x :: X) (x :: Y) := by
  simpa using SameHeap.app (A := [x]) h
theorem SameHeap.to_app {J Y : List Allocation} (h : SameHeap [] Y) : SameHeap J (J ++ Y) := by
  simpa using SameHeap.app (A := J) h
theorem SameHeap.nil_all {J : List Allocation} (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : SameHeap [] J := by
  simpa using SameHeap.nil_app hJ (.refl [])
theorem SameHeap.app_left {A B X : List Allocation} (h : SameHeap A B) (hl : A.length = B.length) : SameHeap (A ++ X) (B ++ X) := by
  refine ⟨by simp [hl], fun i a ha => ?_⟩
  by_cases hi : i < A.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)]; exact h.2 i a ha
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
theorem SameHeap.ret {pre A B : List Allocation} {r : Nat} {x y : Allocation} (hR : pre[r]? = some x) (hx : x.kind = .Stack) (hy : y.kind = .Stack)
    (h : SameHeap (pre ++ A) (pre ++ B)) : SameHeap (pre ++ A) (pre.set r y ++ B) :=
  h.trans (SameHeap.app_left (SameHeap.set hR hx hy) (by simp))
theorem NoStack.consH {x : Allocation} {J : List Allocation} (hx : x.kind = .Heap) (h : NoStack J) : NoStack (x :: J) := by
  intro a ha hk
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd hx hk
  · exact h a ha hk

/-- `SameHeap` of two memories of known shape: the same segments and heap allocations, stack allocations changed or added. -/
macro "same_heap" : tactic => `(tactic| (
  repeat first
    | exact SameHeap.refl _
    | (apply SameHeap.app)
    | (refine SameHeap.cons rfl rfl ?_)
    | (refine SameHeap.cons_same ?_)
    | (refine SameHeap.nil_cons rfl ?_)
    | exact SameHeap.nil_all (by assumption)
    | (refine SameHeap.nil_app (by assumption) ?_)
    | (with_reducible refine SameHeap.to_app ?_)))
/-- `NoStack` of a list of known shape. -/
macro "no_stack" : tactic => `(tactic| (
  repeat first
    | exact NoStack.nil
    | assumption
    | exact NoStack.of_dead (by assumption)
    | (refine NoStack.cons rfl ?_)
    | (refine NoStack.consH rfl ?_)
    | (refine NoStack.app (by first | assumption | exact NoStack.of_dead (by assumption)) ?_)))

/-- The return (`CallExitO`) of a function that owns `o`: its result is in the caller's place `r`, its own stack allocations are dead. -/
macro "own_return " o:ident ppSpace hR:ident ppSpace hrl:ident : tactic => `(tactic| (
  iterate 5 (apply Exists.intro)
  refine ⟨rfl, ?_, rfl⟩
  refine Own.exit' (Own.ret $o $hR rfl ?_ ?_ ?_ (by rfl) ?_) ?_ ?_
  · first | (simp; done) | assumption
  · intro i hi hne
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_left hi, List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simpa using $hrl), List.getElem?_set_self $hrl]
  · refine SameHeap.ret $hR rfl (by rfl) ?_
    same_heap
  · simp
  · no_stack))

end MiniRust
namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)

/-- After `Box::new(rope)`: the box owns the rope. -/
theorem Own.box {c : List Nat} {pre X J : List Allocation} {es : List (RepV × Bytes)} {r kh : Nat} {x y : Allocation} {ah : Int} {t : T} {b : Bytes}
    (h : Own c pre X ((ropeR t, b) :: es)) (hr : pre.length ≤ r) (hx : X[r]? = some x) (hxk : x.kind = .Stack) (hy : y.kind = .Stack)
    (ht : t.isNil = false) (hk : X.length ≤ kh) (ha : BoxAddr ah 48) (hJ : CallJunk X.length [kh] J)
    (hp : (X.set r y ++ J)[kh]? = some ⟨b.toArray, ah, 8, .Heap, true, ()⟩) : Own c pre (X.set r y ++ J) ((optR t, ptrBytes kh ah) :: es) := by
  refine (h.after (gs := [(cellR kh ah b, [])]) hr hx hxk hy (LeftOwn.one (by simpa using hJ) (by simpa using hk) ?_ ⟨rfl, hp⟩ fun a h => ?_)).of_holds
    fun S hS => ⟨S, .refl _, holds_box' ht ha hS⟩
  · exact cellR_good _ _ _
  · rw [hp] at h; cases h; rfl

/-- `Own.box`, the number of the first new allocation in any form. -/
theorem Own.box' {c : List Nat} {pre X J : List Allocation} {es : List (RepV × Bytes)} {r kh k n : Nat} {x y : Allocation} {ah : Int} {t : T} {b : Bytes}
    (h : Own c pre X ((ropeR t, b) :: es)) (hr : pre.length ≤ r) (hx : X[r]? = some x) (hxk : x.kind = .Stack) (hy : y.kind = .Stack)
    (ht : t.isNil = false) (hkX : k = X.length) (hk : k ≤ kh) (ha : BoxAddr ah 48) (hnX : n = X.length) (hJ : CallJunk n [kh] J)
    (hp : (X.set r y ++ J)[kh]? = some ⟨b.toArray, ah, 8, .Heap, true, ()⟩) : Own c pre (X.set r y ++ J) ((optR t, ptrBytes kh ah) :: es) := by
  subst hkX; subst hnX; exact Own.box h hr hx hxk hy ht hk ha hJ hp

theorem Own.optLen {pre X : List Allocation} {t : T} {b : Bytes} (h : Own [] pre X [(optR t, b)]) : b.length = 8 := by
  obtain ⟨S, h⟩ := h
  obtain ⟨i, j, -, -, h, -⟩ := h.holds
  obtain ⟨p, rfl, -⟩ := optR_ptr h
  exact optPtrBytes_length p

end MiniRust.VGTest.SB0002

namespace MiniRust
open Lean Elab Tactic Meta


/-- At the function's return: the exit condition; otherwise the step that is stuck. -/
elab "at_exit" : tactic => do
  if topFrameAbstract (← instantiateMVars (← getMainTarget)) then
    evalTactic (← `(tactic| (refine Reaches.here (M := BasicMemory) ?_; try minirust_exec)))
  else throwError "at_exit: the function has not returned"


end MiniRust

/-! Drops of owned values in a function's body. -/
namespace MiniRust
open MiniRust.Library
open MiniRust.Entry (RepV LocalV GoodV)

/-- **The glue `n` for the value `e`**, at `ax + off` in the stack allocation `kx`: its call takes the memory `X` to `M`, which has `X`'s shape
(`Seg`), and the other values are owned as before. -/
theorem Own.glue {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {sz : Nat} {r : RepV} {b : Bytes} {c : List Nat} {pre X : List Allocation}
    {es : List (RepV × Bytes)} (h : Own c pre X ((r, b) :: es)) (hD : DropsV o prog gp fp vp n sz r) {kx : Nat} {ax : Int} {d : Bytes} (off : Nat)
    (hX : X[kx]? = some ⟨d.toArray, ax, 8, .Stack, true, ()⟩) (hax : BoxAddr ax d.length) (h1 : off % 8 = 0) (h2 : off + sz ≤ d.length)
    (hb : (d.drop off).take sz = b) :
    ∃ M, DropsTo o prog gp fp vp n kx (ax + off) X M ∧ (∃ c', Seg c' 0 X M) ∧
      ∀ J, (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Own c pre (M ++ J) es := by
  obtain ⟨c', g1, g2, g3, g4, g5⟩ := h.dropped
  refine ⟨_, hD kx ax .Stack d off X c' hX hax h1 h2 (by rw [hb]; exact g1) g2 (fun hk => ?_), ⟨c', g4⟩, g5⟩
  obtain ⟨a, e1, e2⟩ := g3 kx hk
  rw [hX] at e1; cases e1; cases e2

/-- A stack allocation of the caller, after the drop. -/
theorem Seg.slot {c : List Nat} {pre pre' : List Allocation} {r : Nat} {y : Allocation} (h : Seg c 0 pre pre') (hr : pre[r]? = some y) (hy : y.kind = .Stack) :
    pre'[r]? = some y := by
  have hl := (List.getElem?_eq_some_iff.mp hr).1
  by_cases hc : 0 + r ∈ c
  · have := (h.2.2 r hc).1 y hr; rw [hy] at this; cases this
  · rw [h.2.1 r hl hc, hr]

open Lean Elab Tactic Meta in
/-- `own_here o`: the values that `o` owns, in the memory of the goal's machine. -/
elab "own_here " o:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some a := tgt.find? (fun e => e.isAppOf ``AllocList.ofArray && e.getAppNumArgs > 0) | throwError "own_here: no memory in the goal"
  let .app (.app (.const ``List.toArray _) _) Z := a.appArg! | throwError "own_here: the memory is not a list"
  let Zs ← Term.exprToSyntax Z
  evalTactic (← `(tactic| (
    replace $o := Own.step (Y := $Zs) $o (fun i hi => ?hk) ?hs
    case hs => same_heap
    case hk => first | rfl | (simp only [List.getElem?_append_left hi]; done) | (rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]))))

open Lean Elab Tactic Meta in
/-- `glue_at o hD n off with M hG hS hO`: the drop glue (`hD : DropsV …`) for the first value of `o`, at offset `off` of the local `_n`
(`Own.glue`): the memory `M` after it, the glue's run `hG`, the shape `hS` of `M`, and the other values `hO`. -/
elab "glue_at " o:ident ppSpace hD:term:max ppSpace n:num ppSpace off:num " with " M:ident ppSpace hG:ident ppSpace hS:ident ppSpace hO:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? (fun e => e.isAppOfArity ``Prod.mk 4 && (e.getArg! 2).isAppOf ``LocalName.mk &&
      ((e.getArg! 2).appArg!.nat? <|> (e.getArg! 2).appArg!.rawNatLit?) == some n.getNat) | throwError "glue_at: no local _{n.getNat}"
  let p := (e.getArg! 3).getAppArgs
  let ax := p[p.size - 2]!
  let some k := p[p.size - 1]!.find? (fun e => e.isAppOf ``AllocId.mk) | throwError "glue_at: no allocation in {e}"
  let axs ← Term.exprToSyntax ax
  let ks ← Term.exprToSyntax k.appArg!
  evalTactic (← `(tactic| (
    obtain ⟨$M, $hG, ⟨_, $hS⟩, $hO⟩ := Own.glue $o $hD (kx := $ks) (ax := $axs) $off (by minirust_lookup; rfl)
      (by simp only [List.length_cons, List.length_nil, List.length_append, Nat.reduceAdd, BoxAddr]; omega) (by omega) (by simp) (by simp))))

/-- The shape of the memory after a drop: `h : Seg c 0 X M` for a known `X` and a variable `M`. The caller's segment keeps its `Seg` (`hP`).
The positions in the goal, in `h` and in `o` name the new segments. -/
macro "seg_split " h:ident " caller " hP:ident " with " o:ident : tactic => `(tactic| (
  have h1 := Seg.app $h
  clear $h
  obtain ⟨M1, M2, hE, $hP, $h⟩ := h1
  subst hE
  (have hl := ($hP).1; (try simp only [← hl]); (try simp only [← hl] at $h:ident); (try simp only [← hl] at $o:ident); clear hl)
  repeat first
    | (have h1 := Seg.cons $h (by rfl)
       clear $h
       obtain ⟨M3, hE, $h⟩ := h1
       subst hE)
    | (have h1 := Seg.app $h
       clear $h
       obtain ⟨M4, M5, hE, hN, $h⟩ := h1
       subst hE
       (have hl := hN.1; (try simp only [← hl]); (try simp only [← hl] at $h:ident); (try simp only [← hl] at $o:ident); clear hl)
       replace hN := Seg.noStack hN (by first | assumption | exact NoStack.of_dead (by assumption) | (no_stack; done)))
  first
    | (have hE := Seg.nil $h; subst hE; clear $h)
    | (replace $h := Seg.noStack $h (by first | assumption | exact NoStack.of_dead (by assumption) | (no_stack; done)))))

/-- `seg_split` when no other fact names positions. -/
macro "seg_split " h:ident " caller " hP:ident : tactic => `(tactic| seg_split $h caller $hP with $h)

/-- `own_return` after a drop: `hP : Seg c' 0 pre pre'` for the caller's memory. -/
macro "own_return_seg " o:ident ppSpace hR:ident ppSpace hrl:ident ppSpace hP:ident : tactic => `(tactic| (
  have hP' := Seg.slot $hP $hR rfl
  have hPl := ($hP).1
  iterate 5 (apply Exists.intro)
  refine ⟨rfl, ?_, rfl⟩
  refine Own.exit' (Own.ret $o $hR rfl ?_ ?_ ?_ (by rfl) ?_) ?_ ?_
  · first | (simp; done) | assumption
  · intro i hi hne
    rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_append_left (by omega), List.getElem?_set_ne (Ne.symm hne)]
  · rw [List.getElem?_append_left (by simp only [List.length_set]; omega), List.getElem?_set_self (by omega)]
  · refine SameHeap.ret hP' rfl (by rfl) ?_
    same_heap
  · simp only [List.length_set]; omega
  · no_stack))

end MiniRust
