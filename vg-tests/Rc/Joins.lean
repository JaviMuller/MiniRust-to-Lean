import Problems.HS0061.Problem
import Problems.HS0061.rust.Impl
import VGRustAdapterEntry.Joins
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on two parameters joined in one circular list, HS-0061 (`count_rest(rest, h:
&Option<Rc<RefCell<Node>>>) -> i64`, the nodes from `rest` up to `h`). `total` is the problem's `Impl.Total` from a summary of
`count_rest`, `entry` what that function gets, both in the predicate `RcJoined` (`Proof/LayoutRcJoined.lean`). -/

open VG VG.Rust QShield
open MiniRust (Rep BasicMemory RcJoined)
open MiniRust.Entry
set_option maxRecDepth 100000

/-- The abstract value of a canonical HIP list. -/
theorem toVal_mkList : ∀ xs : List Int, Abstract.toVal (mkList xs) = objOrSeq true (xs.map Val.int)
  | [] => rfl
  | x :: xs => by
    have := toVal_mkList xs
    simp only [objOrSeq, ite_true, List.map_cons, List.foldr_cons] at this ⊢
    rw [← this]; rfl

namespace HS0061Test
open Problems.HS0061 Problems.HS0061.rust
minirust_types tt from "HS0061.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"

/-- `Node { val: i64, next }`. -/
abbrev K : NodeCfg := ⟨16, 0, i64, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H "translation::Node" K "val" "next" none := rc_chain_ty

abbrev listV (xs : List Int) : Val := objOrSeq true (xs.map .int)

theorem elems {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∀ i ∈ xs, Encs tt 0 none (.int .i64) "i64" i64 (fun A => intR A i) (.int i) (intPl i) :=
  fun i hi => encs_int (h i hi)

/-- The cell of `rest`, after the nodes of both lists; that of `h` is the next one. -/
abbrev J (xs ys : List Int) : Nat := joinSize K Val.int intR intPl xs ys

abbrev Fin (xs ys : List Int) : After → Nat → Val → List Nat → Prop := JoinFinal (K.rc 8 none) intR true true Val.int (J xs ys)

/-- The arguments, `rest` (the values `xs`) and `h` (`ys`). -/
def args (xs ys : List Int) (h : ∀ i ∈ xs ++ ys, IntTy.i64.Fits i) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) : List SliceSpec :=
  [.obj (joinedArg (listV xs) (J xs ys) (Fin xs ys)), .obj (joinArg (circ := true) (listV ys) (counted_joins (types := tt) (ty := "i64") (n := 0) (o := none) (el := .int .i64) hK hp (elems h)))]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **HS-0061's `Impl.Total` from a summary of `count_rest`**: after the call the two cells hold (bytes `bk`, `bj`) the joined lists `xs'`
and `ys'`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {lr lh : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe i64 [(lr, .Ptr (.Ref m pt)), (lh, .Ptr (.Ref m pt))])
    (xs ys : List Int) (h : ∀ i ∈ xs ++ ys, IntTy.i64.Fits i) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe i64 [(lr, .Ptr (.Ref m pt)), (lh, .Ptr (.Ref m pt))] (sliceImage (args xs ys h (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => ∃ (r : Int), v = .Int r ∧ ∃ (xs' ys' : List Int) (A : List MiniRust.Allocation) (a a' : Int) (k k' : Nat) (bk bj : MiniRust.Bytes) (ids₁ ids₂ : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[J xs ys]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[J xs ys]? = some ⟨bk.toArray, a, 8, .Stack, true, ()⟩ ∧
        ps[J xs ys + 1]? = some ⟨a', some (⟨k'⟩, ())⟩ ∧ a' % 8 = 0 ∧ cells[J xs ys + 1]? = some ⟨bj.toArray, a', 8, .Stack, true, ()⟩ ∧
        (ids₁ ++ ids₂).Nodup ∧ (∀ k ∈ ids₁ ++ ids₂, (After.mk ps cells n junk).Has k) ∧ RcJoined (K.rc 8 none) intR true A xs' ys' ids₁ ids₂ bk bj ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids₁) ∧ ok (.int r) [Abstract.toVal (mkList xs'), Abstract.toVal (mkList ys)]) :
    (impl prog).Total (mkList xs, mkList ys) ok := by
  have hp := MiniRust.Entry.safePtr_ref (mu := m) hlay hinh
  have hk : (args xs ys h hp)[1]? = some (.obj (joinArg (circ := true) (listV ys) (counted_joins (types := tt) (ty := "i64") (n := 0) (o := none) (el := .int .i64) hK hp (elems h)))) := rfl
  have hJ : J xs ys = specN (args xs ys h hp) 1 + joinSize K Val.int intR intPl xs ys := (Nat.zero_add _).symm
  refine total_of_summary_int_slices (impl prog) (mkList xs, mkList ys) ok (es := args xs ys h hp) (info := _)
    ⟨hF, rfl, rfl, rfl, ?_, ?_, .cons (joinedArg_localOk (types := tt) (n := 0) (o := none) (el := .int .i64) (ty := "i64") hK hp (elems h) hk hJ)
      (.cons (SliceSpec.LocalOk.in (e := .obj _) (rcArg_localOk (sizeAlign_thin hp)) _) .nil), ?_, ?_, rfl, rfl, rfl⟩
    (by show ("i64" : String).startsWith "&" = false; decide +kernel) .i64 rfl (by decide) (hsum.mono ?_)
  · intro k p v e hp' hv he
    match k with
    | 0 =>
      cases hp'; cases he
      obtain rfl : Abstract.toVal (mkList xs) = v := Option.some.inj hv
      rw [toVal_mkList]
      exact paramOk_joined (mu := false) rfl (by decide) rfl rfl rfl rfl rfl rfl hk hJ
        (joinedArg_decodesTo (mu := false) (n := 1) (nm := "Node") (p := binding.params[0]) hK (fun h => by cases h) rfl node rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
          (fun i => decs_int .i64 i (by decide +kernel)) (by decide))
    | 1 =>
      cases hp'; cases he
      obtain rfl : Abstract.toVal (mkList ys) = v := Option.some.inj hv
      rw [toVal_mkList]
      exact paramOk_joins (mu := false) (n := 0) (nm := "Node") (p := binding.params[1]) (pj := binding.params[0]) node rfl rfl (by decide) rfl
        (congrArg some (toVal_mkList xs)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (elems h) rfl hJ
    | k + 2 => simp [args] at he
  · exact ⟨fun c h0 h1 => by simp [joinedArg] at h1, fun c h0 h1 => by simp [args, outs, joinedArg, rcArg], trivial⟩
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨joinedArg_fits, rcArg_fits⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨r, rfl, xs', ys', A, a, a', k, k', bk, bj, ids₁, ids₂, hA, h1, h2, h3, h4, h5, h6, hnd, hids, hrep, hj, hok⟩
    refine ⟨r, fun _ => listV xs', rfl, rfl, ⟨fun _ => ids₁, ⟨fun _ => ⟨?_, ?_⟩, nofun, trivial⟩, ?_⟩, ?_⟩
    · exact joinedArg_final (N := 0) (MiniRust.Rep.pure_good _) hA h1 h3 h2 h4 h6 h5 hnd hids hrep
    · intro q hq
      cases hq
      show Val.hasTy .unit (objOrSeq true (xs'.map Val.int)) _ = true
      rw [← toVal_mkList]
      exact Abstract.toVal_hasTy (α := Obj) (mkList xs')
    · intro j a h
      simpa [specIds, args, rcArg, joinedArg] using hj j a h
    · simpa [specFinals, args, rcArg, joinedArg, toVal_mkList] using hok

/-- **What `count_rest` gets**: pointers to two cells that hold the joined lists `xs` and `ys`. -/
theorem entry (xs ys : List Int) (h : ∀ i ∈ xs ++ ys, IntTy.i64.Fits i) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) {n : Nat} {addrs : List Int}
    {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs ys h hp) 0) n addrs A) :
    ∃ (a a' : Int) (bk bj : MiniRust.Bytes) (ids₁ ids₂ : List Nat),
      (sliceImage (args xs ys h hp)).args (cellPtrs n addrs) = [.Ptr ⟨⟨a, some (⟨n + J xs ys⟩, ())⟩, none⟩, .Ptr ⟨⟨a', some (⟨n + (J xs ys + 1)⟩, ())⟩, none⟩] ∧
      a % 8 = 0 ∧ A[n + J xs ys]? = some ⟨bk.toArray, a, 8, .Stack, true, ()⟩ ∧ a' % 8 = 0 ∧ A[n + (J xs ys + 1)]? = some ⟨bj.toArray, a', 8, .Stack, true, ()⟩ ∧
      RcJoined (K.rc 8 none) intR true A xs ys ids₁ ids₂ bk bj ∧ InR (ids₁ ++ ids₂) n (J xs ys) := by
  obtain ⟨a, a', bk, bj, i₁, i₂, p1, p2, p3, q1, q2, q3, hR, hI⟩ := joins_placed (k := 1) hK hp (elems h) hP rfl (Nat.zero_add _).symm
  refine ⟨a, a', bk, bj, i₁, i₂, ?_, p2, p3, q2, q3, hR, hI⟩
  simp only [sliceImage, args, specPVs, joinedArg, rcArg, joinPl, chainPlX, List.map_cons, List.map_nil, PV.toValue, thinAt_zero, Nat.zero_add]
  rw [p1]
  exact congrArg (fun q : MiniRust.TPtr BasicMemory => [MiniRust.Value.Ptr ⟨⟨a, some (⟨n + J xs ys⟩, ())⟩, none⟩, MiniRust.Value.Ptr ⟨q, none⟩]) q1

end HS0061Test
#print axioms HS0061Test.total
#print axioms HS0061Test.entry
