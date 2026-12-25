import MiniRustLean.Library.Drop.BoxGlue
import MiniRustLean.Library.Option.Box
import SB0002.Split
import SB0002.SplitSub

/-! SB-0002: `split` in the translation. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library

minirust_generic_library_in program from "program.json" fn 6 is Spl
minirust_generic_library_in program from "program.json" fn 7 is Cat
minirust_generic_library_in program from "program.json" fn 12 is OptBoxIsNone
minirust_generic_library_in program from "program.json" fn 13 is Sub
minirust_generic_library_in program from "program.json" fn 14 is VecLen
minirust_generic_library_in program from "program.json" fn 15 is Leaf
minirust_generic_library_in program from "program.json" fn 16 is OptBoxUnwrap
minirust_generic_library_in program from "program.json" fn 17 is BoxDrop
minirust_generic_library_in program from "program.json" fn 18 is VecNew
minirust_generic_library_in program from "program.json" fn 29 is IterIntoIter
minirust_generic_library_in program from "program.json" fn 30 is RangeNext
minirust_generic_library_in program from "program.json" fn 31 is VecIndex
minirust_generic_library_in program from "program.json" fn 32 is VecPush

/-- **`split` in the translation**, from the statement of `concat`: what `correct_of_split` asks for. -/
theorem splits_program {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
    (hK : ∀ a b, Ok a → Ok b → Concats o program gp fp vp program.Cat_names a b) :
    ∀ t, Ok t → t.str.length < TWO_POW_31 → Splits o program gp fp vp (Spl.Rope_split program.Spl_names) t :=
  have pV := VecNew.ptrs_of_fns program.VecNew_body hfn
  have pU := Sub.ptrs_of_fns program.Sub_body hfn
  split_splits program.Spl_body (Spl.ptrs_of_fns program.Spl_body hfn)
    { bI := program.OptBoxIsNone_body, pI := OptBoxIsNone.ptrs_of_fns program.OptBoxIsNone_body hfn, eI := rfl
      bW := program.OptBoxUnwrap_body, pW := OptBoxUnwrap.ptrs_of_fns program.OptBoxUnwrap_body hfn, eW := rfl
      bB := program.BoxDrop_body, pB := BoxDrop.ptrs_of_fns program.BoxDrop_body hfn, eB := rfl
      bV := program.VecNew_body, pV := pV, eV := rfl
      bN := program.VecLen_body, pN := VecLen.ptrs_of_fns program.VecLen_body hfn, eN := rfl
      bL := program.Leaf_body, pL := Leaf.ptrs_of_fns program.Leaf_body hfn, eL := rfl, eN' := rfl
      bK := program.Cat_body, pK := Cat.ptrs_of_fns program.Cat_body hfn, eK := rfl, hK := hK
      bU := program.Sub_body, pU := pU, eU := rfl
      hU := subs
        { bV := program.VecNew_body, pV := pV, eV := rfl
          bI := program.IterIntoIter_body, pI := IterIntoIter.ptrs_of_fns program.IterIntoIter_body hfn, eI := rfl
          bR := program.RangeNext_body, pR := RangeNext.ptrs_of_fns program.RangeNext_body hfn, eR := rfl
          bX := program.VecIndex_body, pX := VecIndex.ptrs_of_fns program.VecIndex_body hfn, eX := rfl
          bP := program.VecPush_body, pP := VecPush.ptrs_of_fns program.VecPush_body hfn, eP := rfl } program.Sub_body pU
      hD := (ropeGlue hfn).vec }

end MiniRust.VGTest.SB0002
