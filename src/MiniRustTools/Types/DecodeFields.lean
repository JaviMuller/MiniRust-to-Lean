import MiniRustTools.Types.ElemAlign

/-!
# The decoding of a struct with many fields, field by field

`Ty.decode` of a tuple goes through its fields with `mapM` under a binder for the field's size, where the
executor's lemmas about a field's type (an alignment that is a variable, `MiniRustTools/Types/ElemAlign.lean`) do not apply.
`decodeFields` is the same loop with one equation per field. `open scoped MiniRust.Simps.DecodeFields` adds it to the
simp set of the executor for structs of three fields or more (`decode_tuple1` and `decode_tuple2` cover the others).
-/

namespace MiniRust

/-- The fields of a struct, decoded in order. -/
def decodeFields {P : Type} [DecidableEq P] (bytes : List (AbstractByte P)) :
    List (Offset × Ty) → Result (Option (List (Value P)))
  | [] => .ok (some [])
  | p :: fs =>
    if (p.2.layout T).size?.isSome then do
      let v ← p.2.decode (subsliceWithLength bytes p.1 p.2.fieldSize)
      let vs ← decodeFields bytes fs
      pure (v.bind fun v => vs.map (v :: ·))
    else specPanic "expect_size called on unsized type: WF ensures all sized tuple fields are sized"

theorem decodeFields_nil {P : Type} [DecidableEq P] (bytes : List (AbstractByte P)) :
    decodeFields bytes [] = .ok (some []) := rfl

theorem decodeFields_cons {P : Type} [DecidableEq P] (bytes : List (AbstractByte P)) (o : Offset) (ty : Ty)
    (fs : List (Offset × Ty)) : decodeFields bytes ((o, ty) :: fs) =
      if (ty.layout T).size?.isSome then do
        let v ← ty.decode (subsliceWithLength bytes o ty.fieldSize)
        let vs ← decodeFields bytes fs
        pure (v.bind fun v => vs.map (v :: ·))
      else specPanic "expect_size called on unsized type: WF ensures all sized tuple fields are sized" := rfl

theorem decodeFields_eq {P : Type} [DecidableEq P] (bytes : List (AbstractByte P)) : ∀ fs : List (Offset × Ty),
    (fs.mapM (fun p => do
        let sz ← p.2.expectSize "WF ensures all sized tuple fields are sized"
        p.2.decode (subsliceWithLength bytes p.1 sz)) >>= fun vals => pure (vals.mapM id)) =
      decodeFields bytes fs
  | [] => rfl
  | p :: fs => by
    rw [decodeFields, ← decodeFields_eq bytes fs, List.mapM_cons, Ty.expectSize_eq]
    by_cases h : (p.2.layout T).size?.isSome = true
    · simp only [h, ite_true, bind, Except.bind, pure, Except.pure]
      rcases p.2.decode (subsliceWithLength bytes p.1 p.2.fieldSize) with _ | v
      · rfl
      · dsimp only
        rcases List.mapM _ fs with _ | vals
        · rfl
        · cases v <;> simp [List.mapM_cons]; cases List.mapM id vals <;> rfl
    · simp only [h, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]; rfl

theorem decode_tupleN {P : Type} [DecidableEq P] (p q r : Offset × Ty) (fs : List (Offset × Ty)) (h : TupleHeadLayout)
    (bytes : List (AbstractByte P)) :
    (Ty.Tuple (p :: q :: r :: fs) h none).decode bytes =
      if bytes.length != h.head_size_and_align.1 then specPanic "decode of Type::Tuple with invalid length"
      else decodeFields bytes (p :: q :: r :: fs) >>= fun vs => pure (vs.map .Tuple) := by
  rw [Ty.decode_tuple_cons, ← decodeFields_eq]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  split
  · rfl
  · generalize p :: q :: r :: fs = l
    have h1 : (l.attach.mapM fun x => do
        let sz ← x.1.2.expectSize "WF ensures all sized tuple fields are sized"
        x.1.2.decode (subsliceWithLength bytes x.1.1 sz)) = l.mapM (fun p => do
        let sz ← p.2.expectSize "WF ensures all sized tuple fields are sized"
        p.2.decode (subsliceWithLength bytes p.1 sz)) := by
      conv_rhs => rw [← List.attach_map_subtype_val l, List.mapM_map]
      rfl
    show (List.mapM _ l.attach >>= _) = _
    rw [bind_assoc]
    exact congrArg (· >>= fun vals => pure ((vals.mapM id).map Value.Tuple)) h1

namespace Simps.DecodeFields
attribute [scoped minirust_simps high] decode_tupleN decodeFields_cons decodeFields_nil
end Simps.DecodeFields

end MiniRust
