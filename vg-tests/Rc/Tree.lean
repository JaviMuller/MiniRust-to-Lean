import Problems.LS0009.Problem
import Problems.LS0009.rust.Impl
import VGRustAdapterEntry.RcTreeUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on trees of shared nodes, LS-0009 (`avl_insert(x: Option<Rc<RefCell<AVLNode>>>, k) ->
Rc<RefCell<AVLNode>>`, with strong parent links). `total` is the problem's `Impl.Total` from a summary of `avl_insert`, stated with
`Rep.rcTree` (`Proof/LayoutRcTree.lean`). -/

open VG VG.Rust
open MiniRust (Rep BasicMemory KTree)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace LS0009Test
open Problems.LS0009 Problems.LS0009.rust
minirust_types tt from "LS0009.json"

abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::AVLNode>>>"
/-- `AVLNode { k, l, r, p, height }`: the binding's fields, with their offsets; a node's value is `(k, height)`. -/
abbrev S : List (FldF (Int × Int)) := [⟨"k", "i64", 0, some (.num .i64 (·.1))⟩, ⟨"l", H, 8, none⟩, ⟨"r", H, 16, none⟩, ⟨"height", "i64", 32, some (.num .i64 (·.2))⟩]
abbrev K : TreeK := ⟨[0, 1, 2, 4, 3], 24, false, 40⟩
theorem hK : K.Ok S := ⟨rfl, by decide, by decide, by decide, by decide⟩
def tr : TreeTy tt H "translation::AVLNode" K S "p" := tree_ty
example : (tt.get? "translation::AVLNode").map (·.ty) = some (K.ty S) := rfl
example : node = treeL "AVLNode" S "p" K false := rfl

/-- The specification's tree as shared nodes. -/
def toK : Node → KTree (Int × Int) | .mk k l r h => .node (k, h) [optK l, optK r]
where optK : Option Node → KTree (Int × Int) | none => .null | some n => toK n

mutual
/-- Keys and heights that fit their Rust types. -/
def Fit : Node → Prop | .mk k l r h => IntTy.i64.Fits k ∧ IntTy.i64.Fits h ∧ FitO l ∧ FitO r
def FitO : Option Node → Prop | none => True | some n => Fit n
end

theorem isNode_toK (n : Node) : (toK n).isNode = true := by cases n; simp [toK, KTree.isNode]

mutual
theorem rawV_toK : ∀ n : Node, rawV S false (toK n) = n.toV
  | .mk k l r h => by
    simp only [toK, rawV_plain, fldVs, weave, PayF.num, optV_toK l, optV_toK r, Node.toV]
theorem optV_toK : ∀ n : Option Node, optV S false (toK.optK n) = Node.optToV n
  | none => by simp [toK.optK, optV, KTree.isNode, Node.optToV]
  | some n => by simp [toK.optK, optV, isNode_toK, Node.optToV, rawV_toK n]
end

mutual
theorem enc_toK : ∀ n : Node, Fit n → (toK n).All (EncNode tt 0 "AVLNode" "p" K S false)
  | .mk k l r h, hf => by
    simp only [Fit] at hf
    rw [toK]
    refine ⟨⟨rfl, nofun, ?_⟩, enc_toKO l hf.2.2.1, enc_toKO r hf.2.2.2, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]
    exact ⟨PayF.num_encs hf.1, PayF.num_encs hf.2.1⟩
theorem enc_toKO : ∀ n : Option Node, FitO n → (toK.optK n).All (EncNode tt 0 "AVLNode" "p" K S false)
  | none, _ => by rw [toK.optK]; trivial
  | some n, h => by rw [toK.optK]; exact enc_toK n (by simpa only [FitO] using h)
end

mutual
theorem dec_toK : ∀ n : Node, (toK n).All (DecNode tt 1 "AVLNode" "p" K S false)
  | .mk k l r h => by
    rw [toK]
    refine ⟨⟨rfl, nofun, ?_⟩, dec_toKO l, dec_toKO r, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.some.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]
    exact ⟨PayF.num_decs (by decide +kernel), PayF.num_decs (by decide +kernel)⟩
theorem dec_toKO : ∀ n : Option Node, (toK.optK n).All (DecNode tt 1 "AVLNode" "p" K S false)
  | none => by rw [toK.optK]; trivial
  | some n => by rw [toK.optK]; exact dec_toK n
end

abbrev hTy : MTy := optOf rcTy
/-- `Option<Rc<RefCell<AVLNode>>>` that holds the tree `x`, and `Rc<RefCell<AVLNode>>`. -/
abbrev treeO : Rep (Option Node) := fun A x => Rep.rcTree (K.cfg S) (treeRep S) A (toK.optK x)
abbrev tree : Rep Node := fun A x => Rep.rcTree (K.cfg S) (treeRep S) A (toK x)
abbrev pl (x : Option Node) : Pl := treePl K S (toK.optK x) none

theorem encs (x : Option Node) (h : FitO x) : EncsC tt 0 none (.option node) H hTy (fun A => treeO A x) (Node.optToV x) (pl x) fun _ => [] :=
  optV_toK x ▸ encsC_optTree (n := 0) hK tr (by decide) (by decide) (enc_toKO x h)

theorem decs (x : Node) : DecsN tt 2 none node tr.o.t rcTy (fun A => tree A x) x.toV := by
  have h := dec_toK x
  have e := rawV_toK x
  unfold tree
  cases x
  simp only [toK] at h e ⊢
  exact e ▸ (decsN_tree (n := 1) hK tr (by decide) (by decide +kernel) h).tree

theorem hG : (treeRep S).Good := treeRep_good (by simp [PayF.num_good])

abbrev arg (x : Option Node) (h : FitO x) : ArgSpec := rcValueArg (Node.optToV x) (pl x) (encs x h).good fun _ => []
abbrev args (x : Option Node) (h : FitO x) (k : Int) : List SliceSpec := [.obj (arg x h), .scalar (.int k)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {lx lk : MiniRust.LocalName} (hF : EntryFacts prog tt.entry fe rcTy [(lx, hTy), (lk, .Int ⟨.Signed, 8⟩)])
    (x : Option Node) (hx : FitO x) (k : Int) (hk : IntTy.i64.Fits k) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe rcTy [(lx, hTy), (lk, .Int ⟨.Signed, 8⟩)] (sliceImage (args x hx k)) fun ps v cells n junk =>
      ∃ (z : Node) (A : List MiniRust.Allocation) (bs : MiniRust.Bytes) (ids : List Nat), (After.mk ps cells n junk).In A ∧ rcTy.encode v = .ok bs ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ tree A z ids bs ∧ (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧
        ok (Abstract.toVal z) [Abstract.toVal x, .int k]) :
    (impl prog).Total (x, k) ok := by
  refine total_of_summary_dec (impl prog) (x, k) ok (es := args x hx k) (info := _) (dl := .returned)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (al := 8) rfl) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 k hk⟩) .nil), ?_, ?_, rfl, rfl, rfl⟩) (al := 8) rfl (n := 2) (by show 2 ≤ 2 * depthC tt; decide) (hsum.mono ?_)
  · intro j p v e t hp hv he ht
    match j with
    | 0 =>
      cases hp; cases he; cases ht
      obtain rfl : Node.optToV x = v := by
        have := Option.some.inj hv; rw [← this]; cases x <;> simp [Node.optToV] <;> rfl
      exact rcValueArg_matches (n := 0) rfl rfl (by decide) (encs x hx)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨z, A, bs, ids, hA, he, hnd, hids, hrep, hj, hok⟩
    refine ⟨z.toV, _, fun j => if j = 0 then Abstract.toVal x else .int k, ids, decs z, hnd,
      result_of_rep hA he hids (.of_good (MiniRust.Rep.rcTree_good hG) (toK z)) hrep, ?_, ?_, ?_⟩
    · exact Abstract.toVal_hasTy (α := Node) z
    · exact ⟨fun _ => [], ⟨nofun, trivial⟩, fun j a h => (hj j a h).imp_right .inl⟩
    · have e : Abstract.toVal x = Node.optToV x := by cases x <;> simp [Node.optToV] <;> rfl
      rw [e, show Abstract.toVal z = z.toV from rfl] at hok
      simpa [specFinals, args, rcArg, e] using hok

end LS0009Test
#print axioms LS0009Test.total
