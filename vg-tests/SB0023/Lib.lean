import SB0023.CloneProgram
import SB0023.DropProgram
import SB0023.Min
import SB0023.VecProgram

/-!
# SB-0023: the library calls of the program's functions

Each call of `Vec`, `Box` and the drop glue in the form that the program's functions take as a hypothesis (`MiniRustStd/Vec/OwnedCalls.lean`).
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `Option<Tree>` as `Vec::remove` returns it: `None` is a value of the capacity that no `Vec` has. -/
abbrev optTreeTy : Ty := tryRemoveTy 40 8 U64_MAX [(0, treeTy)] [] (.Known 1) TWO_POW_63 U64_MAX .Invalid [((U64_MAX, U64_MOD), .Known 0)]

theorem tree_some (A : List Allocation) (t : Tr) (ids : List Nat) (bs : Bytes) (h : trR A t ids bs) :
    TagIs 0 ⟨.Unsigned, 8⟩ (.Known 1) [((TWO_POW_63, U64_MAX), .Invalid), ((U64_MAX, U64_MOD), .Known 0)] 1 bs ∧
      ∃ v, TypedBytes treeTy v bs ∧ TypedBytes optTreeTy (.Variant 1 (.Tuple [v])) bs := by
  obtain ⟨r, x, ts⟩ := t
  obtain ⟨vb, rfl, -, hv, hr, hx⟩ := trR_node.mp h
  obtain ⟨cap, q, rfl, h1, h2, h3, h4⟩ := forestR_hdr hv
  have h0 : (0 : Int) ≤ cap := by omega
  have hc : (cap : Int) < 18446744073709551616 := by omega
  constructor
  · refine ⟨cap, ?_, ?_⟩
    · have := (TypedAt.int [] (it := ⟨.Unsigned, 8⟩) (Entry.encodeInt_u64 (x := cap) h0 hc) (by decide)).decode
      simp only [Ty.decode] at this
      rw [← this]
      congr 1
    · simp only [Entry.branchAt, List.find?_cons, List.find?_nil]
      rw [show decide ((9223372036854775808 : Int) ≤ cap) = false from decide_eq_false (by omega),
        show decide ((18446744073709551615 : Int) ≤ cap) = false from decide_eq_false (by omega)]
      rfl
  · have hn0 : (0 : Int) ≤ ts.length := by omega
    have hn : (ts.length : Int) < 18446744073709551616 := by omega
    have hr0 : (0 : Int) ≤ r := by omega
    obtain ⟨hx0, hx1⟩ := id hx
    clear h hv hx h2
    generalize (cap : Int) = C at *
    generalize (ts.length : Int) = L at *
    generalize (r : Int) = R at *
    refine ⟨.Tuple [.Int R, .Int x, vecVal C q L], ?_, ?_⟩
    all_goals
      unfold vecVal vecHdr
      rcases q with _ | ⟨k, a⟩
      all_goals simp only [vecAddr] at h3 h4
      all_goals simp only [vecPtr, i64Bytes]
      all_goals minirust_typed_bytes

section
variable {o : Oracle} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
  {vp : Map VTableName (ThinPointer BasicProvenance)} (hfn : ∀ x ∈ program.functions, ∃ q, FnAt fp x.1 q)
include hfn

theorem lib_is_empty : VecIsEmptyTo o program gp fp vp ⟨13⟩ 40 trR :=
  vecIsEmptyTo program.VecIsEmpty_body (VecIsEmpty.ptrs_of_fns program.VecIsEmpty_body hfn) (by decide) (by intro n h; omega) trR
theorem lib_len : VecLenTo o program gp fp vp ⟨11⟩ 40 trR :=
  vecLenTo program.VecLen_body (VecLen.ptrs_of_fns program.VecLen_body hfn) (by decide) (by intro n h; omega) trR
theorem lib_index : VecIndex0To o program gp fp vp ⟨18⟩ 40 :=
  vecIndex0To program.VecIndex_body (VecIndex.ptrs_of_fns program.VecIndex_body hfn) rfl (by decide) (by decide)
theorem lib_remove : VecRemove0To o program gp fp vp ⟨12⟩ treeTy 40 trR :=
  vecRemove0To program.VecRemoveD_body (VecRemoveD.ptrs_of_fns program.VecRemoveD_body hfn) rfl (by decide) (by decide) (by decide)
    (by intro n h; omega) (by intro n h; omega) trR_elem tree_some
theorem lib_insert : VecInsert0To o program gp fp vp ⟨15⟩ treeTy 40 trR :=
  vecInsert0To program.VecInsertD_body (VecInsertD.ptrs_of_fns program.VecInsertD_body hfn) rfl (by decide) (by decide) (by decide)
    (by intro n h; omega) (by intro n h; omega) trR_elem
theorem lib_clone {ts : List Tr} (hn : Tr.nodesL ts ≤ NODES) : ClonesOwned o program gp fp vp ⟨14⟩ ts :=
  .of ((clones_program o gp fp vp hfn).2 ts (by have := Tr.length_le_nodesL ts; omega) (Tr.fitsL_of_nodes ts hn))
    program.VecCloneD_body.Vec_clone
theorem lib_drop (ts : List Tr) : DropsV o program gp fp vp ⟨4⟩ 24 (forestV ts) := forest_drop o gp fp vp hfn ts
theorem lib_drop_tree (t : Tr) : DropsV o program gp fp vp ⟨16⟩ 40 (treeV t) := tree_drop o gp fp vp hfn t
end

end MiniRust.VGTest.SB0023
