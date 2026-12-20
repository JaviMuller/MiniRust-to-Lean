import Problems.LS0015.Problem
import Problems.LS0015.rust.Impl
import VGRustAdapterEntry.BoxChain
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on a chain of boxes, LS-0015 (`insert(x: &mut LList<i64>, item: i64, pos: u32)`, `LList<T> =
Option<Box<Node<T>>>`). `total` is the problem's `Impl.Total` from a summary of `insert`, `entry` what that function gets, in
`Rep.boxList`, which for this node is `ListAt` (`Rep.boxList_listAt`). -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace LS0015Test
open Problems.LS0015 Problems.LS0015.rust
minirust_types tt from "LS0015.json"

abbrev L : String := "std::option::Option<std::boxed::Box<translation::Node<i64>>>"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
/-- `Node<i64> { head: i64, tail: LList<i64> }`. -/
abbrev K : BoxK := ⟨16, 8, 0, i64, 8, boxPtrTy 16 8⟩
theorem hK : K.Ok := ⟨safePtr_box 16 8, rfl, rfl, by decide, by decide, rfl⟩
def ty : BoxChainTy tt L "i64" "head" "tail" K := box_chain_ty

abbrev lay : Layout := binding.params[0].layout
abbrev listR : Rep (List Int) := K.listR intR
abbrev listPl (xs : List Int) : Pl := (boxEE K (EE.of .int intR intPl xs)).pl
abbrev listV (xs : List Int) : Val := .seq (xs.map .int)

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : Encs tt 0 none lay L K.lty (fun A => listR A xs) (listV xs) (listPl xs) :=
  encs_boxChain_of (n := 0) (obj := false) hK ty rfl rfl (by decide) fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : Decs tt 2 none lay L K.lty (fun A => listR A xs) (listV xs) :=
  decs_boxChain_of (n := 2) (obj := false) hK ty rfl rfl (by decide) (by decide) fun i _ => (decs_int .i64 i (by decide +kernel)).mono (by decide)

theorem sizeAlign_l : sizeAlign K.lty = .ok (K.lty.sizeN, 8) := rfl

/-- The arguments, `&mut x`, `item` and `pos`. -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (item : Int) (pos : Nat) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) : List SliceSpec :=
  [.obj (refArg tt 2 lay L K.lty true (listV xs) (listPl xs) (good_ref hp sizeAlign_l (by decide) (encs xs h).good)), .scalar (.int item), .scalar (.int pos)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **LS-0015's `Impl.Total` from a summary of `insert`**: after the call the argument's cell holds (bytes `bs`) the list `ys`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln li lp : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (li, i64), (lp, .Int ⟨.Unsigned, 4⟩)])
    (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (item : Int) (hi : IntTy.i64.Fits item) (pos : Nat) (hp : IntTy.u32.Fits pos) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (li, i64), (lp, .Int ⟨.Unsigned, 4⟩)]
      (sliceImage (args xs h item pos (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A ys ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [listV ys, .int item, .int pos]) :
    (impl prog).Total (xs, item, pos) ok := by
  refine total_of_summary_unit_slices (impl prog) (xs, item, pos) ok (es := args xs h item pos (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin (MiniRust.Entry.safePtr_ref hlay hinh)))
      (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 item hi⟩) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .u32 pos hp⟩) .nil)), ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) ((encs xs h).mono (by decide))
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 2 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 3 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ownedArg_fits, trivial, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => listV ys, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · exact refArg_final (decs ys) sizeAlign_l (Left.of_rep hA hp hc ha hnd hids (.of_good (Rep.boxList_good (Rep.pure_good _)) ys) hrep)
    · intro q hq
      cases hq
      exact Abstract.toVal_hasTy (α := List Int) ys
    · intro j a h
      simpa [specIds, args, ownedArg] using hj j a h

/-- **What `insert` gets**: a pointer to a cell that holds the list `xs`. -/
theorem entry (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (item : Int) (pos : Nat) {p : MiniRust.PtrType} (hp : SafePtr p 8 8) {n : Nat} {addrs : List Int}
    {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs h item pos hp) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (q : Option (Nat × Int)) (ids : List Nat),
      ((sliceImage (args xs h item pos hp)).args (cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧ a % 8 = 0 ∧
      A[n + N]? = some ⟨(MiniRust.optPtrBytes q).toArray, a, 8, .Stack, true, ()⟩ ∧ MiniRust.ListAt A q xs ids := by
  obtain ⟨N, a, bs, ids, h1, h2, -, h3, -, -, h4, h5, -⟩ := celled_placed (encs xs h).good sizeAlign_l hP (j := 0) (es := args xs h item pos hp) rfl
  obtain ⟨q, rfl, hq⟩ := Rep.boxList_listAt.mp h5
  refine ⟨N, a, q, ids, ?_, h3, h4, hq⟩
  refine h1.trans ?_; simp only [PV.toValue, thinAt_zero, h2]

end LS0015Test
#print axioms LS0015Test.total
#print axioms LS0015Test.entry
