import MiniRustLean.Frontend.Function
import MiniRustLean.Proof.TypedCopy

/-!
# An element type's alignment as a parameter: `Alignment` values that are not literals

`std`'s allocation and growth functions take a `Layout`, a size and an `Alignment`: an enum with one variant
per power of two. With a literal alignment its encoding, decoding and validity compute; for a summary that
holds for every element type the alignment is a variable `al`, known to be 1, 2, 4 or 8 (`ElemAlign al`), and
the lemmas of this file give the same steps without a case split (which would repeat the rest of the proof):
decoding the bytes of `al` gives the variant `al`, and so on. They are in the simp set of the executor with
`open scoped MiniRust.Simps.ElemAlign`, with the hypothesis `ElemAlign al` in the context.
-/

namespace MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **The alignment of an element type**: 1, 2, 4 or 8 (every type of the translations, at most that of a
pointer). -/
def ElemAlign (al : Nat) : Prop := al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8

theorem ElemAlign.pos {al : Nat} (h : ElemAlign al) : 0 < al := by unfold ElemAlign at h; omega
theorem ElemAlign.le {al : Nat} (h : ElemAlign al) : al ≤ 8 := by unfold ElemAlign at h; omega

open Lean Elab Command Meta in
/-- `minirust_align_type n from "file.json" fn k`: define `n` as the enum of `std::mem::Alignment` (the type
of the field of local 2 of function `k`, `Layout::align`). -/
elab "minirust_align_type " n:ident " from " path:str " fn " k:num : command => do
  let prog ← readProgram path.getString
  let some f := prog.functions.get? ⟨k.getNat⟩ | throwError "no function"
  let some (.Tuple ((_, t) :: _) _ _) := f.locals.get? ⟨2⟩ | throwError "not Layout::align"
  addDef ((← getCurrNamespace) ++ n.getId) (mkConst ``Ty) (toExpr t)

minirust_align_type alignTy from "../Library/rust/lib.json" fn 112

open Lean Elab Command Meta in
/-- `minirust_unfolded n from m unfolding d`: the theorem `m` with the definition `d` unfolded in its
statement, as `n` (a rewrite rule matches the type literal of the programs, not `d`). -/
elab "minirust_unfolded " n:ident " from " m:ident " unfolding " d:ident : command => liftTermElabM do
  let m ← realizeGlobalConstNoOverload m
  let d ← realizeGlobalConstNoOverload d
  let info ← getConstInfo m
  let type ← Core.transform (← deltaExpand info.type (· == d)) (post := fun e => return .done e)
  addDecl <| .thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := info.levelParams, type,
                        value := mkConst m (info.levelParams.map .param) }

section
variable {al : Nat}

theorem decode_alignTy (h : ElemAlign al) : Ty.decode (P := BasicProvenance) alignTy
    [.Init (UInt8.ofNat (al % 256)) none, .Init (UInt8.ofNat (al / 256 % 256)) none,
      .Init (UInt8.ofNat (al / 65536 % 256)) none,
      .Init (UInt8.ofNat (al / 16777216 % 256)) none,
      .Init (UInt8.ofNat (al / 4294967296 % 256)) none,
      .Init (UInt8.ofNat (al / 1099511627776 % 256)) none,
      .Init (UInt8.ofNat (al / 281474976710656 % 256)) none,
      .Init (UInt8.ofNat (al / 72057594037927936)) none] = .ok (some (.Variant al (.Tuple []))) := by
  rcases h with rfl | rfl | rfl | rfl <;> · delta alignTy; minirust_exec; try rfl

theorem encode_alignTy (h : ElemAlign al) : Ty.encode (P := BasicProvenance) alignTy (.Variant al (.Tuple [])) =
    .ok [.Init (UInt8.ofNat (al % 256)) none, .Init (UInt8.ofNat (al / 256 % 256)) none,
      .Init (UInt8.ofNat (al / 65536 % 256)) none,
      .Init (UInt8.ofNat (al / 16777216 % 256)) none,
      .Init (UInt8.ofNat (al / 4294967296 % 256)) none,
      .Init (UInt8.ofNat (al / 1099511627776 % 256)) none,
      .Init (UInt8.ofNat (al / 281474976710656 % 256)) none,
      .Init (UInt8.ofNat (al / 72057594037927936)) none] := by
  rcases h with rfl | rfl | rfl | rfl <;> · delta alignTy; minirust_exec; try rfl

theorem check_alignTy (h : ElemAlign al) (m : Machine BasicMemory) :
    m.check_value (.Variant al (.Tuple [])) alignTy = .ok () := by
  rcases h with rfl | rfl | rfl | rfl <;> · delta alignTy; minirust_exec; try rfl

theorem retag_alignTy (h : ElemAlign al) (b : Bool) :
    Machine.retag_val (M := BasicMemory) (.Variant al (.Tuple [])) alignTy b = pure (.Variant al (.Tuple [])) := by
  rcases h with rfl | rfl | rfl | rfl <;> · delta alignTy; minirust_exec; try rfl

open Lean in
/-- `align_bytes% A B al`: the bytes of `al` as a list of type `List (AbstractByte A)`, each written with type
`AbstractByte B`. -/
local macro "align_bytes% " A:term:max B:term:max al:term:max : term => do
  let e1 ← `(@AbstractByte.Init $B (UInt8.ofNat ($al % 256)) none)
  let mut bs := #[e1]
  for k in [256, 65536, 16777216, 4294967296, 1099511627776, 281474976710656] do
    bs := bs.push (← `(@AbstractByte.Init $B (UInt8.ofNat ($al / $(quote k) % 256)) none))
  bs := bs.push (← `(@AbstractByte.Init $B (UInt8.ofNat ($al / 72057594037927936)) none))
  bs.foldrM (fun b r => `(@List.cons (AbstractByte $A) $b $r)) (← `(@List.nil (AbstractByte $A)))

open Lean in
/-- The same bytes as symbolic execution writes them where it knows `al < 256`. -/
local macro "align_bytes0% " A:term:max B:term:max al:term:max : term => do
  let bs := #[← `(@AbstractByte.Init $B (UInt8.ofNat $al) none)] ++
    Array.replicate 7 (← `(@AbstractByte.Init $B 0 none))
  bs.foldrM (fun b r => `(@List.cons (AbstractByte $A) $b $r)) (← `(@List.nil (AbstractByte $A)))

theorem decode_alignTy0 (h : ElemAlign al) : Ty.decode (P := BasicProvenance) alignTy
    (align_bytes0% BasicProvenance BasicProvenance al) = .ok (some (.Variant al (.Tuple []))) := by
  rcases h with rfl | rfl | rfl | rfl <;> · delta alignTy; minirust_exec; try rfl

-- `simp` finds its lemmas by the types as they are written, and the machine's code has the provenance type
-- as `Memory.Provenance BasicMemory` in some places: one equation for each way to write it.
local notation "B" => BasicProvenance
local notation "X" => Memory.Provenance BasicMemory

theorem decode_alignTy_1 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes% B X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_2 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes% X B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_3 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes% X X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_4 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes% B B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_5 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes% B X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_6 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes% X B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_7 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes% X X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy h
theorem decode_alignTy_8 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes0% B X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_9 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes0% X B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_10 (h : ElemAlign al) :
    Ty.decode (P := B) alignTy (align_bytes0% X X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_11 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes0% B B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_12 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes0% B X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_13 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes0% X B al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem decode_alignTy_14 (h : ElemAlign al) :
    Ty.decode (P := X) alignTy (align_bytes0% X X al) = .ok (some (.Variant al (.Tuple []))) := decode_alignTy0 h
theorem encode_alignTy1 (h : ElemAlign al) :
    Ty.encode (P := X) alignTy (.Variant al (.Tuple [])) = .ok (align_bytes% X X al) :=
  encode_alignTy h

minirust_unfolded decode_align_1 from decode_alignTy_1 unfolding alignTy
minirust_unfolded decode_align_2 from decode_alignTy_2 unfolding alignTy
minirust_unfolded decode_align_3 from decode_alignTy_3 unfolding alignTy
minirust_unfolded decode_align_4 from decode_alignTy_4 unfolding alignTy
minirust_unfolded decode_align_5 from decode_alignTy_5 unfolding alignTy
minirust_unfolded decode_align_6 from decode_alignTy_6 unfolding alignTy
minirust_unfolded decode_align_7 from decode_alignTy_7 unfolding alignTy
minirust_unfolded decode_align_8 from decode_alignTy_8 unfolding alignTy
minirust_unfolded decode_align_9 from decode_alignTy_9 unfolding alignTy
minirust_unfolded decode_align_10 from decode_alignTy_10 unfolding alignTy
minirust_unfolded decode_align_11 from decode_alignTy_11 unfolding alignTy
minirust_unfolded decode_align_12 from decode_alignTy_12 unfolding alignTy
minirust_unfolded decode_align_13 from decode_alignTy_13 unfolding alignTy
minirust_unfolded decode_align_14 from decode_alignTy_14 unfolding alignTy
minirust_unfolded decode_align0 from decode_alignTy0 unfolding alignTy
minirust_unfolded encode_align1 from encode_alignTy1 unfolding alignTy
minirust_unfolded decode_align from decode_alignTy unfolding alignTy
minirust_unfolded encode_align from encode_alignTy unfolding alignTy
minirust_unfolded check_align from check_alignTy unfolding alignTy
minirust_unfolded retag_align from retag_alignTy unfolding alignTy

end

/-! ## Decoding tuples of one and two fields

`Ty.decode` of a tuple runs `mapM` over the fields, each decoded under the binder of its size. With an alignment
that is a variable this goes wrong twice: `simp` unfolds the decoding of the field under the binder, where
`decode_align` does not apply yet, and the kernel then checks a step of the `mapM` by evaluating `Ty.decode` on
symbolic bytes, which does not end. With these equations the fields are decoded one after the other. -/

/-- The size of a sized type (0 for another). -/
def Ty.fieldSize (ty : Ty) : Nat := (ty.layout T).size?.getD 0

theorem Ty.expectSize_eq (ty : Ty) (s : String) : ty.expectSize s =
    if (ty.layout T).size?.isSome then .ok ty.fieldSize else specPanic s!"expect_size called on unsized type: {s}" := by
  simp only [Ty.expectSize, Ty.fieldSize]
  cases (ty.layout T).size? <;> rfl

theorem decode_tuple1 {P : Type} [DecidableEq P] (o : Offset) (ty : Ty) (h : TupleHeadLayout) (bytes : List (AbstractByte P)) :
    (Ty.Tuple [(o, ty)] h none).decode bytes =
      if bytes.length != h.head_size_and_align.1 then specPanic "decode of Type::Tuple with invalid length"
      else if (ty.layout T).size?.isSome then do
        let v ← ty.decode (subsliceWithLength bytes o ty.fieldSize)
        pure (v.map fun v => .Tuple [v])
      else specPanic "expect_size called on unsized type: WF ensures all sized tuple fields are sized" := by
  rw [Ty.decode_tuple_cons]
  simp only [Ty.expectSize_eq, Option.isSome_none, Bool.false_eq_true, ite_false, List.attach_cons, List.attach_nil,
    List.map_nil, List.mapM_cons, List.mapM_nil]
  split <;> rename_i h1
  · rfl
  · by_cases h2 : (ty.layout T).size?.isSome = true
    · simp only [h2, ite_true, bind, Except.bind, pure, Except.pure]
      rcases ty.decode (subsliceWithLength bytes o ty.fieldSize) with _ | _ | v <;> rfl
    · simp only [h2, Bool.false_eq_true, ite_false]; rfl

theorem decode_tuple2 {P : Type} [DecidableEq P] (o o' : Offset) (ty ty' : Ty) (h : TupleHeadLayout) (bytes : List (AbstractByte P)) :
    (Ty.Tuple [(o, ty), (o', ty')] h none).decode bytes =
      if bytes.length != h.head_size_and_align.1 then specPanic "decode of Type::Tuple with invalid length"
      else if (ty.layout T).size?.isSome then do
        let v ← ty.decode (subsliceWithLength bytes o ty.fieldSize)
        if (ty'.layout T).size?.isSome then do
          let v' ← ty'.decode (subsliceWithLength bytes o' ty'.fieldSize)
          pure (v.bind fun v => v'.map fun v' => .Tuple [v, v'])
        else specPanic "expect_size called on unsized type: WF ensures all sized tuple fields are sized"
      else specPanic "expect_size called on unsized type: WF ensures all sized tuple fields are sized" := by
  rw [Ty.decode_tuple_cons]
  simp only [Ty.expectSize_eq, Option.isSome_none, Bool.false_eq_true, ite_false, List.attach_cons, List.attach_nil,
    List.map_nil, List.map_cons, List.mapM_cons, List.mapM_nil]
  split <;> rename_i h1
  · rfl
  · by_cases h2 : (ty.layout T).size?.isSome = true <;> by_cases h3 : (ty'.layout T).size?.isSome = true
    all_goals simp only [h2, h3, ite_true, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]
    all_goals rcases ty.decode (subsliceWithLength bytes o ty.fieldSize) with _ | _ | v
    all_goals rcases ty'.decode (subsliceWithLength bytes o' ty'.fieldSize) with _ | _ | v'
    all_goals rfl
namespace Simps.ElemAlign
open Lean Meta in
/-- Whether `b` is a bound variable, or a part of one by `subsliceWithLength`, `List.take` and `List.drop`, at most
`fuel` of them. -/
def ofVar (b : Expr) (fuel : Nat := 16) : Bool :=
  let b := b.consumeMData
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if b.isFVar then true
    else if b.isAppOfArity ``subsliceWithLength 4 then ofVar (b.getArg! 1) fuel
    else if b.isAppOfArity ``List.take 3 || b.isAppOfArity ``List.drop 3 then ofVar b.appArg! fuel
    else false

/-- The decoding of an alignment (an enum with many variants) from bytes that are still a variable, as in
`let bytes ← encode …; decode bytes` (a transmute), is left as it is until the bytes are known: unfolded under
the binder, `decode_align` could not rewrite it any more. -/
scoped simproc ↓ [minirust_unfold] decodeAlignLater (Ty.decode _ _) := fun e => do
  let b := e.appArg!
  let ty := (e.getArg! 2).consumeMData
  unless ty.isAppOf ``Ty.Enum && ofVar b do return .continue
  let mut vs := ty.getArg! 0
  for _ in [0:8] do
    unless vs.isAppOfArity ``List.cons 3 do return .continue
    vs := vs.appArg!
  return .done { expr := e }

attribute [scoped minirust_unfold] Ty.fieldSize
attribute [scoped minirust_simps high] decode_tuple1 decode_tuple2

attribute [scoped minirust_simps high] decode_align encode_align encode_align1 check_align retag_align
  decode_align_1 decode_align_2 decode_align_3 decode_align_4 decode_align_5 decode_align_6
  decode_align_7 decode_align_8 decode_align_9 decode_align_10 decode_align_11 decode_align_12
  decode_align_13 decode_align_14 decode_align0
end Simps.ElemAlign

end MiniRust
