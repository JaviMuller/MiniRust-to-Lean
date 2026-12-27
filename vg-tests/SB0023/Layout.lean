import MiniRustEntry.Call
import MiniRustLean.Frontend.TypesElab
import Problems.SB0023.Problem
import Problems.SB0023.rust.Impl
import SB0023.Base
import SB0023.Spec
import VGRustAdapterEntry.OwnedUse

/-!
# SB-0023: the forest as the Rust adapter lays it out

The adapter's encoder and decoder of `Vec<Tree>` agree with `forestR`, and what the adapter admits gives the ranges of the numbers (`AdmT`).
-/

namespace MiniRust.VGTest.SB0023
open VG VG.Rust Problems.SB0023 Problems.SB0023.rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry (sizeAlign RepV StructV GoodV headL)
set_option maxRecDepth 100000

minirust_types types from "types.json"

abbrev N : String := "translation::Tree"
abbrev V : String := "std::vec::Vec<translation::Tree>"

example : (types.get? N).map (·.ty) = some treeTy := rfl
example : (types.get? V).map (·.ty) = some vecTy := rfl

def vt : VecTable types V := vec_table
def ve : VecEnc vt := vec_enc

/-- The specification's value of a tree and of a forest. -/
abbrev val (t : Tr) : VG.Val := Tree.toV (un t)
abbrev valL (ts : List Tr) : VG.Val := Abstract.toVal (uns ts)

theorem selfs_eq : ∀ ts : List Tr, Tree.selfsToV (uns ts) = ts.map val
  | [] => rfl
  | t :: ts => by rw [uns, Tree.selfsToV, selfs_eq ts]; rfl

theorem valL_eq (ts : List Tr) : valL ts = .seq (ts.map val) := by
  show VG.Val.seq ((uns ts).map Tree.toV) = _
  rw [uns_eq, List.map_map]; rfl

mutual
/-- The cells of a tree. -/
def plT : Tr → Pl
  | .node r x ts => Pl.tup [⟨u64Ty, uR r, Pl.leaf (.int r)⟩, ⟨i64Ty, iR x, Pl.leaf (.int x)⟩, ⟨vecTy, forestV ts, Pl.vec treeTy 8 (plL ts)⟩]
def plL : List Tr → List It
  | [] => []
  | t :: ts => ⟨treeTy, treeV t, plT t⟩ :: plL ts
end

theorem plL_eq : ∀ ts : List Tr, plL ts = (EE.of val trR plT ts).map (EE.it treeTy)
  | [] => rfl
  | t :: ts => by rw [plL, plL_eq ts]; rfl

/-- The fields of a tree. -/
abbrev fields (r : Nat) (x : Int) (ts : List Tr) : List FE :=
  [⟨⟨"rank", .int .usize, "rank", "usize", 24, u64Ty, uR r, .int r⟩, Pl.leaf (.int r)⟩,
   ⟨⟨"root", .int .i64, "root", "i64", 32, i64Ty, iR x, .int x⟩, Pl.leaf (.int x)⟩,
   ⟨⟨"children", .vec .self, "children", V, 0, vecTy, forestV ts, .seq (ts.map val)⟩, Pl.vec treeTy 8 (plL ts)⟩]

mutual
/-- The numbers are in their types' ranges, the `Vec`s no longer than an allocation can be. -/
def AdmT : Tr → Prop
  | .node r x ts => IntTy.usize.Fits r ∧ IntTy.i64.Fits x ∧ 40 * ts.length ≤ I64_MAX ∧ AdmL ts
def AdmL : List Tr → Prop
  | [] => True
  | t :: ts => AdmT t ∧ AdmL ts
end

theorem encs_kids {ts : List Tr} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ 63) (hs : 40 * ts.length ≤ I64_MAX)
    (h : ∀ t ∈ ts, Encs types n o l N treeTy (treeV t) (val t) (plT t)) :
    Encs types 0 o (.vec l) V vecTy (forestV ts) (.seq (ts.map val)) (Pl.vec treeTy 8 (plL ts)) := by
  rw [plL_eq]
  exact encs_vec_of (n := n) (rep := trR) ve hn rfl rfl rfl (by decide) (by decide) hs h

mutual
theorem encs_tree : ∀ (t : Tr) (o : Ctx), AdmT t → Encs types 0 o tree N treeTy (treeV t) (val t) (plT t)
  | .node r x ts, o, h => by
    rw [AdmT] at h
    rw [val, un, Tree.toV, selfs_eq, plT, show treeV (.node r x ts) = _ from trR_eq r x ts]
    refine encs_record (n := 0) (gs := fields r x ts) (head := headL 40 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact encs_int h.1
    · exact encs_int h.2.1
    · exact encs_kids (n := 1) (by decide) h.2.2.1 (encs_trees ts h.2.2.2)
theorem encs_trees : ∀ ts : List Tr, AdmL ts → ∀ t ∈ ts, Encs types 1 (some tree) .self N treeTy (treeV t) (val t) (plT t)
  | [], _, _, ht => by simp at ht
  | u :: ts, h, t, ht => by
    rw [AdmL] at h
    rcases List.mem_cons.mp ht with e | ht
    · rw [e]; exact encs_self rfl (encs_tree u _ h.1)
    · exact encs_trees ts h.2 t ht
end

theorem AdmL.mem : ∀ {ts : List Tr}, AdmL ts → ∀ t ∈ ts, AdmT t
  | [], _, _, ht => by simp at ht
  | u :: ts, h, t, ht => by
    rw [AdmL] at h
    rcases List.mem_cons.mp ht with e | ht
    · rw [e]; exact h.1
    · exact h.2.mem t ht

/-- **The adapter's encoder on a forest.** -/
theorem encs_forest {ts : List Tr} (h : AdmL ts) (hs : 40 * ts.length ≤ I64_MAX) :
    Encs types 0 none (.vec tree) V vecTy (forestV ts) (valL ts) (Pl.vec treeTy 8 (plL ts)) := by
  rw [valL_eq]
  exact encs_kids (n := 0) (by decide) hs fun t ht => encs_tree t none (h.mem t ht)

theorem decs_kids {ts : List Tr} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ depthC types)
    (h : ∀ t ∈ ts, Decs types n o l N treeTy (treeV t) (val t)) : Decs types 1 o (.vec l) V vecTy (forestV ts) (.seq (ts.map val)) :=
  decs_vec (n := n) (ty := V) (r := trR) vt (by decide +kernel) rfl rfl rfl hn (by decide) (by decide) h

mutual
theorem decs_tree : ∀ (t : Tr) (o : Ctx), Decs types 2 o tree N treeTy (treeV t) (val t)
  | .node r x ts, o => by
    rw [val, un, Tree.toV, selfs_eq, show treeV (.node r x ts) = _ from trR_eq r x ts]
    refine decs_record (n := 1) (gs := (fields r x ts).map FE.toFD) (head := headL 40 8) (by decide +kernel) rfl rfl (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact decs_int .usize r (ty := "usize") (by decide +kernel)
    · exact decs_int .i64 x (ty := "i64") (by decide +kernel)
    · exact decs_kids (n := 3) (by decide) (decs_trees ts)
theorem decs_trees : ∀ ts : List Tr, ∀ t ∈ ts, Decs types 3 (some tree) .self N treeTy (treeV t) (val t)
  | [], _, ht => by simp at ht
  | u :: ts, t, ht => by
    rcases List.mem_cons.mp ht with e | ht
    · rw [e]; exact decs_self (by decide +kernel) rfl (decs_tree u _)
    · exact decs_trees ts t ht
end

/-- **The adapter's decoder on a forest.** -/
theorem decs_forest (ts : List Tr) : Decs types 1 none (.vec tree) V vecTy (forestV ts) (valL ts) := by
  rw [valL_eq]
  exact decs_kids (n := 2) (by decide) fun t _ => decs_tree t none

/-! ## What the adapter admits -/

theorem admits_int {o : Option Layout} {w : IntTy} {v : Int} (h : Layout.admits { shapes := false } o (.int w) (.int v) = true) : w.Fits v := by
  simp only [Layout.admits] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem admits_node {r : Nat} {x : Int} {ts : List Tr}
    (h : Layout.admitsList { shapes := false } (some tree) [.int .usize, .int .i64, .vec .self] [.int r, .int x, .seq (ts.map val)] = true) :
    IntTy.usize.Fits r ∧ IntTy.i64.Fits x ∧ Layout.admitsAll { shapes := false } (some tree) .self (ts.map val) = true := by
  rw [Layout.admitsList, Layout.admitsList, Layout.admitsList] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨admits_int h.1, admits_int h.2.1, ?_⟩
  have := h.2.2.1
  rwa [Layout.admits] at this

mutual
theorem adm_tree : ∀ t : Tr, t.nodes ≤ 2 ^ 47 → Layout.admits { shapes := false } (some tree) .self (val t) = true → AdmT t
  | .node r x ts, hn, h => by
    have e : Layout.admits { shapes := false } (some tree) .self (val (.node r x ts)) =
      Layout.admitsList { shapes := false } (some tree) [.int .usize, .int .i64, .vec .self] [.int r, .int x, .seq (ts.map val)] := by
      rw [val, un, Tree.toV, selfs_eq]
      simp only [tree, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    obtain ⟨h1, h2, h3⟩ := admits_node h
    have l := Tr.length_le_nodesL ts
    rw [Tr.nodes] at hn
    rw [AdmT]
    exact ⟨h1, h2, by omega, adm_trees ts (by omega) h3⟩
theorem adm_trees : ∀ ts : List Tr, Tr.nodesL ts ≤ 2 ^ 47 → Layout.admitsAll { shapes := false } (some tree) .self (ts.map val) = true → AdmL ts
  | [], _, _ => by rw [AdmL]; trivial
  | t :: ts, hn, h => by
    rw [Tr.nodesL] at hn
    simp only [List.map_cons, Layout.admitsAll, Bool.and_eq_true] at h
    rw [AdmL]
    exact ⟨adm_tree t (by omega) h.1, adm_trees ts (by omega) h.2⟩
end

theorem adm_all : ∀ ts : List Tr, Layout.admitsAll { shapes := false } none tree (ts.map val) = Layout.admitsAll { shapes := false } (some tree) .self (ts.map val)
  | [] => by simp only [List.map_nil, Layout.admitsAll]
  | .node r x us :: ts => by
    rw [List.map_cons, Layout.admitsAll, Layout.admitsAll, adm_all ts]
    congr 1
    rw [val, un, Tree.toV]
    simp only [tree, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]

theorem adm_forest {ts : List Tr} (hn : Tr.nodesL ts ≤ 2 ^ 47) (h : Layout.admits { shapes := false } none (.vec tree) (valL ts) = true) : AdmL ts := by
  rw [valL_eq, Layout.admits, adm_all] at h
  exact adm_trees ts hn h

/-! ## The size of the value -/

mutual
theorem weight_tree : ∀ t : Tr, t.nodes ≤ VG.Rust.Val.weight (val t)
  | .node r x ts => by
    have := weight_trees ts
    rw [val, un, Tree.toV, selfs_eq, Tr.nodes]
    simp only [VG.Rust.Val.weight, VG.Rust.Val.weightL]
    omega
theorem weight_trees : ∀ ts : List Tr, Tr.nodesL ts ≤ VG.Rust.Val.weightL (ts.map val)
  | [] => by simp only [Tr.nodesL]; omega
  | t :: ts => by
    have h1 := weight_tree t
    have h2 := weight_trees ts
    rw [Tr.nodesL, List.map_cons, VG.Rust.Val.weightL]
    omega
end

theorem weight_forest (ts : List Tr) : Tr.nodesL ts ≤ VG.Rust.Val.weightL [valL ts] := by
  have := weight_trees ts
  rw [valL_eq]
  simp only [VG.Rust.Val.weightL, VG.Rust.Val.weight]
  omega

end MiniRust.VGTest.SB0023
