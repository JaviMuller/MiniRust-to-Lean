import Problems.AV0052.Problem
import Problems.AV0052.rust.Impl
import Problems.W31136.Problem
import Problems.W31136.rust.Impl
import Problems.W31138.Problem
import Problems.W31138.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the owned layouts (plan C6), the plain ones: AV-0052 (a `Vec` by value, a tuple with a `Vec` returned),
W3-1136 (a `char` returned), W3-1138 (`&[char]`). -/

open VG VG.Rust
open MiniRust (Rep)
open MiniRust.Entry (RepV StructV headL vecTy)
set_option maxRecDepth 100000

namespace AV0052Test
open Problems.AV0052 Problems.AV0052.rust
minirust_types tt from "AV0052.json"

abbrev V : String := "std::vec::Vec<i64>"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev vecR (xs : List Int) : RepV := fun A => Rep.vec 8 8 intR A xs
def vt : VecTable tt V := vec_table
def ve : VecEnc vt := vec_enc

theorem encs {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) :
    Encs tt 0 none (binding.params[0].layout) (tt.args[0]!) vecTy (vecR xs) (.seq (xs.map .int))
      (Pl.vec i64 8 ((EE.of .int intR (fun i => Pl.leaf (.int i)) xs).map (EE.it i64))) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) hs fun i hi => encs_int (h i hi)

/-- The argument, a `Vec` by value. -/
theorem arg_matches {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) :
    (valueArg (.seq (xs.map .int)) _ (encs h hs).good).Matches tt (tt.args[0]!) (binding.params[0]) (.seq (xs.map .int)) :=
  valueArg_matches rfl rfl (by decide) (encs h hs)

/-- The result's fields. -/
abbrev fields (x : Int) (xs : List Int) : List FD :=
  [⟨"0", .int .i64, "0", "i64", 0, i64, fun A => intR A x, .int x⟩, ⟨"1", .vec (.int .i64), "1", V, 8, vecTy, vecR xs, .seq (xs.map .int)⟩]

/-- The result, `(i64, Vec<i64>)`. -/
theorem decs (x : Int) (xs : List Int) :
    ∃ τ, (tt.get? tt.ret).map (·.ty) = some τ ∧ Decs tt 2 none binding.ret tt.ret τ (structR (fields x xs) (headL 32 8)) (.tuple [.int x, .seq (xs.map .int)]) := by
  refine ⟨_, rfl, decs_tuple (gs := fields x xs) (head := headL 32 8) (by decide +kernel) rfl rfl ?_⟩
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨decs_int .i64 x (ty := "i64") (by decide +kernel), decs_vec (n := 1) (ty := V) (r := intR) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
    fun i _ => decs_int .i64 i (ty := "i64") (by decide +kernel)⟩

end AV0052Test

namespace W31136Test
open Problems.W31136.rust
minirust_types tt from "W31136.json"

/-- The result, a `char`. -/
theorem decs (c : Char) : ∃ τ, (tt.get? tt.ret).map (·.ty) = some τ ∧ Decs tt 1 none binding.ret tt.ret τ (fun A => charRep A c) (.char c) :=
  ⟨_, rfl, decs_char c (by decide +kernel)⟩

end W31136Test

namespace W31138Test
open Problems.W31138.rust
minirust_types tt from "W31138.json"

/-- The argument, `&[char]`. -/
theorem arg_matches {cs : List Char} (hs : 4 * cs.length ≤ 9223372036854775807) {m : MiniRust.Mutability} {pt : MiniRust.PointeeInfo}
    (hl : pt.layout = .Slice 4 4) (hinh : pt.inhabited = true) :
    (seqArg tt 0 .char "char" (.Int ⟨.Unsigned, 4⟩) false .char charRep charPl cs
      (seq_good (types := tt) (n := 0) (l := .char) (elem := "char") (m := m) hl hinh rfl (by decide) hs fun _ _ => encs_char)).Matches tt (tt.args[0]!)
        (binding.params[0]) (.seq (cs.map .char)) :=
  seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) fun _ _ => encs_char

end W31138Test
#print axioms AV0052Test.arg_matches
#print axioms AV0052Test.decs
#print axioms W31136Test.decs
#print axioms W31138Test.arg_matches
