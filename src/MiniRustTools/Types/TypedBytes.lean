import MiniRustTools.Calls.Basic
import MiniRustTools.Types.Field

/-!
# Copying a value of a type that is a parameter

A constructor such as `RefCell::<T>::new(value)` or `Box::<T>::new(x)` validates and moves its
argument as a typed value: the interpreter decodes the bytes at type `T`, checks and retags the
value, and encodes it again. For a summary that holds for every payload type, `T`'s field list is a
variable, and none of these steps computes. `TypedBytes ty v bs` is what the summary assumes
instead: `bs` are the bytes of the value `v` of type `ty`, as each of the steps sees them. With its
facts in the context (`obtain ⟨hdec, henc, hchk, habi, hret⟩ := h`) the executor rewrites them like
any other hypothesis, under a wrapper struct (`UnsafeCell<T>`, `RcInner<RefCell<T>>`) as well, since
it keeps `Ty.decode (Ty.Tuple pt …)` folded while `pt` is a variable (`Ty.decode_tuple_cons`,
`MiniRustCore/Equations/Unfold.lean`). `minirust_typed_bytes [ty, val]` proves
it for a concrete layout (`MiniRustStd/Rc/PayloadLayouts.lean`).

`open scoped MiniRust.Simps.Payload` adds what such a proof needs besides: the bytes of a struct
encoded field by field (`writeSubsliceAtIndex` into uninitialised bytes), with a field of symbolic
size among them.
-/

namespace MiniRust

/-- **`bs` is the representation of the value `v` of type `ty`**: decoding `bs` gives `v` and encoding
`v` gives `bs` (`Ty.decode`, `Ty.encode`, spec/lang/representation.md), `v` is valid in every machine
(`Machine.check_value`), `ty` is ABI-compatible with itself (a call passes it), and retagging `v`
(`Machine.retag_val`, spec/lang/step/statements.md) changes nothing in the basic memory model, in
a machine with a running frame. -/
structure TypedBytes (ty : Ty) (v : Val BasicMemory) (bs : List (AbstractByte BasicProvenance)) :
    Prop where
  decode : Ty.decode ty bs = .ok (some v)
  encode : Ty.encode ty v = .ok bs
  check : ∀ m : Machine BasicMemory, m.check_value v ty = .ok ()
  abi : check_abi_compatibility ty ty = true
  retag : ∀ (o : Oracle) (b : Bool) prog mem ipc (f : StackFrame BasicMemory) fs st up ts sy lk
      gp fp vp so se c,
    (Machine.retag_val v ty b).run' o
        (⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩ :
          Machine BasicMemory) =
      (.ok v, ⟨prog, mem, ipc, ⟨f :: fs, st, up⟩ :: ts, 0, sy, lk, gp, fp, vp, so, se, c⟩)

/-- `minirust_typed_bytes [d₁, …]` proves `TypedBytes ty v bs` for a concrete type `ty`, a value `v` of
it and its bytes, by executing the five steps; `dᵢ` are the definitions to unfold in `ty` and `v`.
Case splits on the value (a null or a non-null link) and the bounds of its numbers come first, as
hypotheses. -/
syntax "minirust_typed_bytes" (" [" ident,* "]")? : tactic
macro_rules
  | `(tactic| minirust_typed_bytes) => `(tactic| minirust_typed_bytes [])
  | `(tactic| minirust_typed_bytes [$ds,*]) => `(tactic| (
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals intros
      all_goals try simp only [$[$ds:ident],*] at ⊢
      all_goals try simp only [i64Bytes, optPtrBytes, ptrBytes, i64LE, i32Bytes,
        u64Bytes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.replicate_succ, List.replicate_zero, Array.replicate] at ⊢
      all_goals minirust_exec))

/-- Dropping `j + m'` elements of a list that starts with `j` known ones. -/
theorem drop_append_of_eq {α : Type _} (l₁ l₂ : List α) {m m' : Nat} (h : m = l₁.length + m') :
    (l₁ ++ l₂).drop m = l₂.drop m' := by
  rw [h, ← List.drop_drop, List.drop_left]

theorem replicate_eq_nil {α : Type _} {n : Nat} (x : α) (h : n = 0) : List.replicate n x = [] := by
  rw [h, List.replicate_zero]

namespace Simprocs
open Lean Meta

/-- `(x₁ :: … :: xⱼ :: l).drop (k + a) = l.drop (k - j + a)` for a literal `k ≥ j` and a symbolic `a`
(or `a + k`): the rest of a struct after a field of symbolic size, whose bytes start with literal
ones. `List.drop_succ_cons` only applies to a literal count. -/
simproc_decl reduceDropConsAdd (List.drop _ (_ :: _)) := fun e => do
  unless e.isAppOfArity ``List.drop 3 do return .continue
  let m := e.getArg! 1
  let_expr HAdd.hAdd _ _ _ _ x y ← m | return .continue
  let some (k, a) := (x.nat?.map (·, y)) <|> (y.nat?.map (·, x)) | return .continue
  let mut l := e.getArg! 2
  let mut xs := #[]
  while l.isAppOfArity ``List.cons 3 && xs.size < k do
    xs := xs.push (l.getArg! 1)
    l := l.getArg! 2
  let m' ← if k == xs.size then pure a else mkAppM ``HAdd.hAdd #[mkNatLit (k - xs.size), a]
  let some h ← proveByOmega (← mkEq m (← mkAppM ``HAdd.hAdd #[mkNatLit xs.size, m']))
    | return .continue
  let α ← inferType xs[0]!
  let l₁ ← mkListLit α xs.toList
  let h ← mkExpectedTypeHint h (← mkEq m (← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[l₁], m']))
  let r ← mkAppM ``List.drop #[m', l]
  let pf ← mkExpectedTypeHint (← mkAppM ``MiniRust.drop_append_of_eq #[l₁, l, h]) (← mkEq e r)
  return .visit { expr := r, proof? := some pf }

/-- `List.replicate n x = []` when `omega` proves that the symbolic `n` is `0`: the rest of a struct
after its last field, whose offset and size are symbolic. -/
simproc_decl reduceReplicateNil (List.replicate _ _) := fun e => do
  let_expr List.replicate α n x ← e | return .continue
  unless n.isAppOfArity ``HSub.hSub 6 do return .continue
  let some h ← proveByOmega (← mkEq n (mkNatLit 0)) | return .continue
  let nil := mkApp (mkConst ``List.nil e.getAppFn.constLevels!) α
  let pf ← mkAppM ``MiniRust.replicate_eq_nil #[x, h]
  return .done { expr := nil, proof? := some pf }

end Simprocs

namespace Simps.Payload
attribute [scoped minirust_simps] List.drop_replicate List.take_replicate Nat.sub_self
attribute [scoped minirust_unfold] Simprocs.reduceDropConsAdd Simprocs.reduceReplicateNil
end Simps.Payload

end MiniRust
