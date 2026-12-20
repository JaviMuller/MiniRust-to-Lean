import Problems.SV0036.Problem
import Problems.SV0036.rust.Impl
import VGRustAdapterEntry.RcSentinel
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on a sentinel list, SV-0036 (`llist_add(list: &mut LList, x: i32)`, `LList
{ first, last }` over `Rc<RefCell<Node>>`, `last` a dummy node that ends the list). `total` is the problem's `Impl.Total` from a summary of
`llist_add`, `entry` what that function gets, in the predicates of `Proof/LayoutRc.lean`. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace SV0036Test
open Problems.SV0036 Problems.SV0036.rust
minirust_types tt from "SV0036.json"

abbrev i32 : MiniRust.Ty := .Int ⟨.Signed, 4⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 4⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev D : String := "translation::LList"
abbrev N : String := "translation::Node"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node>>>"

/-- `Node { next, value: i32 }`. -/
abbrev K : NodeCfg := ⟨16, 8, i32, [(0, false)], [], rcLty⟩
theorem hK : RcNodeTy K 0 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H N K "value" "next" none := rc_chain_ty

/-- `LList { first, last }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "first" (some "last") none fs := hdr_ty
abbrev dTy : MTy := holdTy 16 fs (hdrCont none 0)
example : (tt.get? D).map (·.ty) = some dTy := rfl

abbrev lay : Layout := binding.params[0].layout
abbrev listR : Rep (List Int) := Rep.rcSentinel (K.rc 0 none) intR 16 0 8
abbrev listV (xs : List Int) : Val := .seq (xs.map .int)
/-- The nodes of `xs` and the dummy, whose value is 0. -/
abbrev listPl (xs : List Int) : Pl := chainPl K false (payIts K (EE.of .int intR intPl xs ++ [⟨.int 0, fun A => intR A 0, intPl 0⟩])) fun N =>
  .tuple (fs.map fun x => (hdrCont none ((EE.of Val.int intR intPl xs).length + 1) x.2).pv N)
abbrev listCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (EE.of Val.int intR intPl xs).length]

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) : EncsC tt 0 none lay D dTy (fun A => listR A xs) (listV xs) (listPl xs) (listCh xs) :=
  encsC_sentinel_of (n := 0) (sz := 16) (ho := 0) (lo := 8) (y := 0) (obj := false) hK node hdr (by decide) rfl (by decide) zero_int (by decide) fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : DecsN tt 2 none lay D dTy (fun A => listR A xs) (listV xs) :=
  decsN_sentinel_of (n := 1) (sz := 16) (ho := 0) (lo := 8) (obj := false) hK node hdr (by decide) rfl (by decide +kernel) (fun i => (decs_int .i32 i (by decide +kernel)).toN) fun _ _ _ _ h => h.1

theorem sizeAlign_d : sizeAlign dTy = .ok (dTy.sizeN, 8) := rfl

/-- The arguments, `&mut l` and `x`. -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) (x : Int) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) : List SliceSpec :=
  [.obj (rcRefArg tt 2 lay D dTy (listV xs) (listPl xs) (counted_ref hp sizeAlign_d (by decide) (encs xs h).good) (listCh xs)), .scalar (.int x)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **SV-0036's `Impl.Total` from a summary of `llist_add`**: after the call the argument's cell holds (bytes `bs`) the list `ys`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln lx : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 16 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i32)])
    (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) (x : Int) (hx : IntTy.i32.Fits x) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i32)] (sliceImage (args xs h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A ys ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [listV ys, .int x]) :
    (impl prog).Total (xs, x) ok := by
  refine total_of_summary_unit_slices (impl prog) (xs, x) ok (es := args xs h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (sizeAlign_thin (MiniRust.Entry.safePtr_ref hlay hinh))) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i32 x hx⟩) .nil),
      ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact rcRefArg_matches (mu := true) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (by decide) (encs xs h)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => listV ys, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · exact rcRefArg_final (n := 2) (al := 8) (decs ys) sizeAlign_d
        (Left.of_rep hA hp hc ha hnd hids (.of_good (MiniRust.Rep.rcSentinel_good (MiniRust.Rep.pure_good _) _ _ _) ys) hrep)
    · intro q hq
      cases hq
      exact Abstract.toVal_hasTy (α := List Int) ys
    · intro j a h
      simpa [specIds, args, rcArg] using hj j a h

/-- **What `llist_add` gets**: a pointer to a cell that holds the list `xs`. -/
theorem entry (xs : List Int) (h : ∀ i ∈ xs, IntTy.i32.Fits i) (x : Int) {p : MiniRust.PtrType} (hp : SafePtr p 16 8) {n : Nat} {addrs : List Int}
    {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs h x hp) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (bs : MiniRust.Bytes) (ids : List Nat),
      ((sliceImage (args xs h x hp)).args (cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧ a % 8 = 0 ∧
      A[n + N]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ listR A xs ids bs := by
  obtain ⟨N, a, bs, ids, h1, -, h3, -, -, h4, h5, -⟩ := rcRef_placed (encs xs h).good sizeAlign_d hP (j := 0) (es := args xs h x hp) rfl
  exact ⟨N, a, bs, ids, h1, h3, h4, h5⟩

end SV0036Test
#print axioms SV0036Test.total
#print axioms SV0036Test.entry
