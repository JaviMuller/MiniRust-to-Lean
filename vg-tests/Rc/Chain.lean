import Problems.HS0075.Problem
import Problems.HS0075.rust.Impl
import VGRustAdapterEntry.RcUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on chains of shared nodes by value, HS-0075 (`append(x, y: Option<Rc<RefCell<Node2>>>)`,
with `Weak` back links, which returns the list). `total` is the problem's `Impl.Total` from a summary of `append`. -/

open VG VG.Rust QShield
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

/-- The abstract value of a canonical HIP list. -/
theorem toVal_mkList : ∀ xs : List Int, Abstract.toVal (mkList xs) = objOrSeq true (xs.map Val.int)
  | [] => rfl
  | x :: xs => by
    have := toVal_mkList xs
    simp only [objOrSeq, ite_true, List.map_cons, List.foldr_cons] at this ⊢
    rw [← this]; rfl

namespace HS0075Test
open Problems.HS0075 Problems.HS0075.rust
minirust_types tt from "HS0075.json"

abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node2>>>"
/-- `Node2 { val: i64, prev, next }`. -/
abbrev K : NodeCfg := ⟨24, 0, .Int ⟨.Signed, 8⟩, [], [(8, true), (16, false)], rcLty⟩
theorem hK : RcNodeTy K 16 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node2" K "val" "next" (some "prev") := rc_dchain_ty
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)

abbrev hTy : MTy := optOf rcTy
abbrev lay : Layout := binding.ret
abbrev listR : Rep (List Int) := Rep.rcChain (K.rc 16 (some 8)) intR false
abbrev listPl (xs : List Int) : Pl := chainPl K false (payIts K (EE.of .int intR intPl xs))
  (Cont.pv · (.link (if (EE.of Val.int intR intPl xs).length = 0 then none else some 0)))

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) :
    EncsC tt 0 none lay H hTy (fun A => listR A xs) (objOrSeq true (xs.map .int)) (listPl xs) fun N => [List.range' N (EE.of Val.int intR intPl xs).length] :=
  encsC_chain_of (n := 0) hK node (by decide) fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : DecsN tt 2 none lay H hTy (fun A => listR A xs) (objOrSeq true (xs.map .int)) :=
  decsN_chain_of (n := 1) hK rfl node (by decide +kernel) fun i _ => (decs_int .i64 i (by decide +kernel)).toN

abbrev arg (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ArgSpec := rcValueArg (objOrSeq true (xs.map .int)) (listPl xs) (encs xs h).good fun N => [List.range' N (EE.of Val.int intR intPl xs).length]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {lx ly : MiniRust.LocalName} (hF : EntryFacts prog tt.entry fe hTy [(lx, hTy), (ly, hTy)])
    (xs ys : List Int) (hx : ∀ i ∈ xs, IntTy.i64.Fits i) (hy : ∀ i ∈ ys, IntTy.i64.Fits i) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe hTy [(lx, hTy), (ly, hTy)] (sliceImage [.obj (arg xs hx), .obj (arg ys hy)]) fun ps v cells n junk =>
      ∃ (zs : List Int) (A : List MiniRust.Allocation) (bs : MiniRust.Bytes) (ids : List Nat), (After.mk ps cells n junk).In A ∧ hTy.encode v = .ok bs ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A zs ids bs ∧ (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧
        ok (Abstract.toVal (mkList zs)) [Abstract.toVal (mkList xs), Abstract.toVal (mkList ys)]) :
    (impl prog).Total (mkList xs, mkList ys) ok := by
  refine total_of_summary_dec (impl prog) (mkList xs, mkList ys) ok (es := [.obj (arg xs hx), .obj (arg ys hy)]) (info := _) (dl := .returned)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (al := 8) rfl) (.cons (rcArg_localOk (al := 8) rfl) .nil), ?_, ?_, rfl, rfl, rfl⟩) (al := 8) rfl (n := 2) (by show 2 ≤ 2 * depthC tt; decide) (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases he; cases ht
      obtain rfl : Abstract.toVal (mkList xs) = v := Option.some.inj hv
      rw [toVal_mkList]
      exact rcValueArg_matches (n := 0) rfl rfl (by decide) (encs xs hx)
    | 1 =>
      cases hp; cases he; cases ht
      obtain rfl : Abstract.toVal (mkList ys) = v := Option.some.inj hv
      rw [toVal_mkList]
      exact rcValueArg_matches (n := 0) rfl rfl (by decide) (encs ys hy)
    | k + 2 => simp at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, rcArg_fits⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨zs, A, bs, ids, hA, he, hnd, hids, hrep, hj, hok⟩
    refine ⟨Abstract.toVal (mkList zs), _, fun k => if k = 0 then Abstract.toVal (mkList xs) else Abstract.toVal (mkList ys), ids, toVal_mkList zs ▸ decs zs, hnd,
      result_of_rep hA he hids (.of_good (MiniRust.Rep.rcChain_good (MiniRust.Rep.pure_good _) _) zs) hrep, ?_, ?_, ?_⟩
    · exact Abstract.toVal_hasTy (α := Obj) (mkList zs)
    · exact ⟨fun _ => [], ⟨nofun, nofun, trivial⟩, fun j a h => (hj j a h).imp_right .inl⟩
    · simpa [specFinals, rcArg, toVal_mkList] using hok

end HS0075Test
#print axioms HS0075Test.total
