import Problems.LS0008.rust.Impl
import Problems.LS0011.rust.Impl
import Problems.LS0023.rust.Impl
import Problems.LS0025.rust.Impl
import Problems.LS0026.rust.Impl
import VGRustAdapterEntry.RcTreeUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on every layout over a tree of shared nodes (LS-0009 is in `Tree.lean`): `encs`, the
parameter placed, and `decs`, the result (or the parameter's final value) decoded, in `Rep.rcTree`, the types from the problem's
`types.json`. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory KTree TupleHeadLayout)
open MiniRust.Entry
set_option maxRecDepth 100000

/-- Every payload of `S` fits and every node has its children. -/
local macro "enc_pays" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and, and_true]))

namespace LS0008Test
open Problems.LS0008.rust
minirust_types tt from "LS0008.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::AVLNode>>>"
abbrev S : List (FldF (Int × Int)) := [⟨"k", "i64", 0, some (.num .i64 (·.1))⟩, ⟨"l", H, 8, none⟩, ⟨"r", H, 16, none⟩, ⟨"height", "i64", 32, some (.num .i64 (·.2))⟩]
abbrev K : TreeK := ⟨[0, 1, 2, 4, 3], 24, false, 40⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::AVLNode" K S "p" := tree_ty
example : (tt.get? "translation::AVLNode").map (·.ty) = some (K.ty S) := rfl
example : node = treeL "AVLNode" S "p" K false := rfl
abbrev tree : Rep (KTree (Int × Int)) := Rep.rcTree (K.cfg S) (treeRep S)
/-- A tree that fits: two children per node. -/
abbrev Fit (u : KTree (Int × Int)) : Prop := u.All (fun x ks => ks.length = 2 ∧ IntTy.i64.Fits x.1 ∧ IntTy.i64.Fits x.2)
abbrev Shape (u : KTree (Int × Int)) : Prop := u.All (fun _ ks => ks.length = 2)
theorem enc {u : KTree (Int × Int)} (h : Fit u) : u.All (EncNode tt 0 "AVLNode" "p" K S false) :=
  h.mono fun x ks h => ⟨h.1, nofun, by enc_pays; exact ⟨PayF.num_encs h.2.1, PayF.num_encs h.2.2⟩⟩
theorem dec {u : KTree (Int × Int)} (h : Shape u) : u.All (DecNode tt 1 "AVLNode" "p" K S false) :=
  h.mono fun x ks h => ⟨h, nofun, by enc_pays; exact ⟨PayF.num_decs (by decide +kernel), PayF.num_decs (by decide +kernel)⟩⟩

theorem encs (x : Int × Int) (ks : List (KTree (Int × Int))) (h : Fit (.node x ks)) :
    EncsC tt 1 none (binding.params[0].layout) tr.o.t rcTy (fun A => tree A (.node x ks)) (rawV S false (.node x ks)) (rootPl K S (.node x ks)) fun _ => [] :=
  encsC_tree (n := 0) hK tr (by decide) (enc h)

/-- The pair of trees that the function returns, each with its own nodes. -/
abbrev pair (u v : KTree (Int × Int)) : List FD := [⟨"", .option node, "", H, 0, optOf rcTy, fun A => tree A u, optV S false u⟩, ⟨"", .option node, "", H, 8, optOf rcTy, fun A => tree A v, optV S false v⟩]
theorem decs (u v : KTree (Int × Int)) (hu : Shape u) (hv : Shape v) :
    DecsN tt 4 none binding.ret tt.ret (structTy (pair u v) (headL 16 8)) (structR (pair u v) (headL 16 8)) (.tuple [optV S false u, optV S false v]) := by
  refine decsN_tuple (n := 3) (gs := pair u v) (by decide +kernel) rfl rfl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec hu)).tree, (decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec hv)).tree⟩
example (u v : KTree (Int × Int)) : (tt.get? tt.ret).map (·.ty) = some (structTy (pair u v) (headL 16 8)) := rfl

end LS0008Test

namespace LS0011Test
open Problems.LS0011.rust
minirust_types tt from "LS0011.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::TreapNode>>>"
abbrev S : List (FldF (Int × Int)) := [⟨"k", "i64", 0, some (.num .i64 (·.1))⟩, ⟨"prio", "i64", 8, some (.num .i64 (·.2))⟩, ⟨"l", H, 16, none⟩, ⟨"r", H, 24, none⟩]
abbrev K : TreeK := ⟨[0, 1, 2, 3, 4], 32, false, 40⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::TreapNode" K S "p" := tree_ty
example : (tt.get? "translation::TreapNode").map (·.ty) = some (K.ty S) := rfl
example : node = treeL "TreapNode" S "p" K false := rfl
abbrev tree : Rep (KTree (Int × Int)) := Rep.rcTree (K.cfg S) (treeRep S)
/-- A tree that fits: two children per node. -/
abbrev Fit (u : KTree (Int × Int)) : Prop := u.All (fun x ks => ks.length = 2 ∧ IntTy.i64.Fits x.1 ∧ IntTy.i64.Fits x.2)
abbrev Shape (u : KTree (Int × Int)) : Prop := u.All (fun _ ks => ks.length = 2)
theorem enc {u : KTree (Int × Int)} (h : Fit u) : u.All (EncNode tt 0 "TreapNode" "p" K S false) :=
  h.mono fun x ks h => ⟨h.1, nofun, by enc_pays; exact ⟨PayF.num_encs h.2.1, PayF.num_encs h.2.2⟩⟩
theorem dec {u : KTree (Int × Int)} (h : Shape u) : u.All (DecNode tt 1 "TreapNode" "p" K S false) :=
  h.mono fun x ks h => ⟨h, nofun, by enc_pays; exact ⟨PayF.num_decs (by decide +kernel), PayF.num_decs (by decide +kernel)⟩⟩

theorem encs (x : Int × Int) (ks : List (KTree (Int × Int))) (h : Fit (.node x ks)) :
    EncsC tt 1 none (binding.params[0].layout) tr.o.t rcTy (fun A => tree A (.node x ks)) (rawV S false (.node x ks)) (rootPl K S (.node x ks)) fun _ => [] :=
  encsC_tree (n := 0) hK tr (by decide) (enc h)

/-- The pair of trees that the function returns, each with its own nodes. -/
abbrev pair (u v : KTree (Int × Int)) : List FD := [⟨"", .option node, "", H, 0, optOf rcTy, fun A => tree A u, optV S false u⟩, ⟨"", .option node, "", H, 8, optOf rcTy, fun A => tree A v, optV S false v⟩]
theorem decs (u v : KTree (Int × Int)) (hu : Shape u) (hv : Shape v) :
    DecsN tt 4 none binding.ret tt.ret (structTy (pair u v) (headL 16 8)) (structR (pair u v) (headL 16 8)) (.tuple [optV S false u, optV S false v]) := by
  refine decsN_tuple (n := 3) (gs := pair u v) (by decide +kernel) rfl rfl ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec hu)).tree, (decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec hv)).tree⟩
example (u v : KTree (Int × Int)) : (tt.get? tt.ret).map (·.ty) = some (structTy (pair u v) (headL 16 8)) := rfl

end LS0011Test

namespace LS0023Test
open Problems.LS0023.rust
minirust_types tt from "LS0023.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Tree>>>"
abbrev S : List (FldF (Bool)) := [⟨"mark", "bool", 24, some (.bool id)⟩, ⟨"left", H, 0, none⟩, ⟨"right", H, 8, none⟩]
abbrev K : TreeK := ⟨[1, 2, 3, 0], 16, false, 32⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::Tree" K S "parent" := tree_ty
example : (tt.get? "translation::Tree").map (·.ty) = some (K.ty S) := rfl
example : tree = treeL "Tree" S "parent" K true := rfl
abbrev tree : Rep (KTree (Bool)) := Rep.rcTree (K.cfg S) (treeRep S)
/-- A tree that fits: two children per node, both or none. -/
abbrev Fit (u : KTree (Bool)) : Prop := u.All (fun _ ks => ks.length = 2 ∧ Full true ks)
abbrev Shape (u : KTree (Bool)) : Prop := u.All (fun _ ks => ks.length = 2 ∧ Full true ks)
theorem enc {u : KTree (Bool)} (h : Fit u) : u.All (EncNode tt 0 "Tree" "parent" K S true) :=
  h.mono fun x ks h => ⟨h.1, h.2, by enc_pays; exact PayF.bool_encs⟩
theorem dec {u : KTree (Bool)} (h : Shape u) : u.All (DecNode tt 1 "Tree" "parent" K S true) :=
  h.mono fun x ks h => ⟨h.1, h.2, by enc_pays; exact PayF.bool_decs (by decide +kernel)⟩

theorem encs (x : Bool) (ks : List (KTree (Bool))) (h : Fit (.node x ks)) :
    EncsC tt 1 none (binding.params[0].layout) tr.o.t rcTy (fun A => tree A (.node x ks)) (rawV S true (.node x ks)) (rootPl K S (.node x ks)) fun _ => [] :=
  encsC_tree (n := 0) hK tr (by decide) (enc h)

theorem decs (x : Bool) (ks : List (KTree (Bool))) (h : Shape (.node x ks)) :
    DecsN tt 2 none (binding.params[0].layout) tr.o.t rcTy (fun A => tree A (.node x ks)) (rawV S true (.node x ks)) :=
  (decsN_tree (n := 1) hK tr (by decide) (by decide +kernel) (dec h)).tree

example : (binding.params[0].layout).interior = true := rfl
example : sizeAlign rcTy = .ok (8, 8) := rfl
end LS0023Test

namespace LS0025Test
open Problems.LS0025.rust
minirust_types tt from "LS0025.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev S : List (FldF (Int)) := [⟨"l", H, 0, none⟩, ⟨"r", H, 8, none⟩, ⟨"value", "u64", 24, some (.num .u64 id)⟩]
abbrev K : TreeK := ⟨[0, 1, 3, 2], 16, false, 32⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::Node" K S "p" := tree_ty
example : (tt.get? "translation::Node").map (·.ty) = some (K.ty S) := rfl
example : node = treeL "Node" S "p" K false := rfl
abbrev tree : Rep (KTree (Int)) := Rep.rcTree (K.cfg S) (treeRep S)
/-- A tree that fits: two children per node. -/
abbrev Fit (u : KTree (Int)) : Prop := u.All (fun x ks => ks.length = 2 ∧ IntTy.u64.Fits x)
abbrev Shape (u : KTree (Int)) : Prop := u.All (fun _ ks => ks.length = 2)
theorem enc {u : KTree (Int)} (h : Fit u) : u.All (EncNode tt 0 "Node" "p" K S false) :=
  h.mono fun x ks h => ⟨h.1, nofun, by enc_pays; exact PayF.num_encs h.2⟩
theorem dec {u : KTree (Int)} (h : Shape u) : u.All (DecNode tt 1 "Node" "p" K S false) :=
  h.mono fun x ks h => ⟨h, nofun, by enc_pays; exact PayF.num_decs (by decide +kernel)⟩

abbrev T : String := "translation::Tree"
abbrev tTy : MTy := one (optOf rcTy) 8
example : (tt.get? T).map (·.ty) = some tTy := rfl
theorem encs (u : KTree Int) (h : Fit u) : EncsC tt 1 none (binding.params[0].layout) T tTy (fun A => tree A u) (optV S false u)
    ⟨(treePl K S u none).size, fun N => .tuple [(treePl K S u none).pv N], (treePl K S u none).pcs⟩ fun _ => [] :=
  encsC_newtype (n := 0) rfl rfl rfl rfl (encsC_optTree (n := 0) hK tr (by decide) (by decide) (enc h))
theorem decs (u : KTree Int) (h : Shape u) : DecsN tt 4 none (binding.params[0].layout) T tTy (fun A => tree A u) (optV S false u) :=
  decsN_newtype (n := 3) (by decide +kernel) rfl rfl rfl rfl (decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec h)).tree

example : (binding.params[0].layout).interior = true := rfl
example : sizeAlign tTy = .ok (8, 8) := rfl
end LS0025Test

namespace LS0026Test
open Problems.LS0026.rust
minirust_types tt from "LS0026.json"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"
abbrev S : List (FldF (Int)) := [⟨"l", H, 0, none⟩, ⟨"r", H, 8, none⟩, ⟨"value", "u64", 24, some (.num .u64 id)⟩]
abbrev K : TreeK := ⟨[0, 1, 3, 2], 16, false, 32⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::Node" K S "p" := tree_ty
example : (tt.get? "translation::Node").map (·.ty) = some (K.ty S) := rfl
example : node = treeL "Node" S "p" K false := rfl
abbrev tree : Rep (KTree (Int)) := Rep.rcTree (K.cfg S) (treeRep S)
/-- A tree that fits: two children per node. -/
abbrev Fit (u : KTree (Int)) : Prop := u.All (fun x ks => ks.length = 2 ∧ IntTy.u64.Fits x)
abbrev Shape (u : KTree (Int)) : Prop := u.All (fun _ ks => ks.length = 2)
theorem enc {u : KTree (Int)} (h : Fit u) : u.All (EncNode tt 0 "Node" "p" K S false) :=
  h.mono fun x ks h => ⟨h.1, nofun, by enc_pays; exact PayF.num_encs h.2⟩
theorem dec {u : KTree (Int)} (h : Shape u) : u.All (DecNode tt 1 "Node" "p" K S false) :=
  h.mono fun x ks h => ⟨h, nofun, by enc_pays; exact PayF.num_decs (by decide +kernel)⟩

abbrev T : String := "translation::Tree"
abbrev tTy : MTy := one (optOf rcTy) 8
example : (tt.get? T).map (·.ty) = some tTy := rfl
theorem encs (u : KTree Int) (h : Fit u) : EncsC tt 1 none (binding.params[0].layout) T tTy (fun A => tree A u) (optV S false u)
    ⟨(treePl K S u none).size, fun N => .tuple [(treePl K S u none).pv N], (treePl K S u none).pcs⟩ fun _ => [] :=
  encsC_newtype (n := 0) rfl rfl rfl rfl (encsC_optTree (n := 0) hK tr (by decide) (by decide) (enc h))
theorem decs (u : KTree Int) (h : Shape u) : DecsN tt 4 none (binding.params[0].layout) T tTy (fun A => tree A u) (optV S false u) :=
  decsN_newtype (n := 3) (by decide +kernel) rfl rfl rfl rfl (decsN_optTree (n := 1) hK tr (by decide) (by decide +kernel) (by decide +kernel) (dec h)).tree

example : (binding.params[0].layout).interior = true := rfl
example : sizeAlign tTy = .ok (8, 8) := rfl
end LS0026Test

#print axioms LS0008Test.encs
#print axioms LS0008Test.decs
#print axioms LS0023Test.encs
#print axioms LS0023Test.decs
#print axioms LS0025Test.encs
#print axioms LS0025Test.decs
