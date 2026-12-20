import Problems.SV0031.Problem
import Problems.SV0031.rust.Impl
import VGRustAdapterEntry.Shares
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on a parameter that names a node of another, SV-0031 (`unlink_node(&mut self, node:
Rc<RefCell<Node<i64>>>)`, `LinkedList { head, tail, len }` over nodes with `Weak` back links). `total` is the problem's `Impl.Total`
from a summary of `unlink_node`, `entry` what that function gets, in the predicates of `Proof/LayoutRc.lean` (`RcNodeAt`). -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace SV0031Test
open Problems.SV0031 Problems.SV0031.rust
minirust_types tt from "SV0031.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev D : String := "translation::LinkedList<i64>"
abbrev N : String := "translation::Node<i64>"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"

/-- `Node { next, prev, element: i64 }`, as rustc lays it out. -/
abbrev K : NodeCfg := ⟨24, 16, i64, [(0, false), (8, true)], [], rcLty⟩
theorem hK : RcNodeTy K 0 (some 8) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H N K "element" "next" (some "prev") := rc_dchain_ty

/-- `LinkedList { head, tail, len }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1), (16, 2)]
def hdr : HdrTy tt D H "head" (some "tail") (some ("len", .usize)) fs := hdr_ty
abbrev dTy : MTy := holdTy 24 fs (hdrCont (some ("len", .usize)) 0)
example : (tt.get? D).map (·.ty) = some dTy := rfl

abbrev listR : Rep (List Int) := Rep.rcHeader (K.rc 0 (some 8)) intR 24 0 (some 8) (some (16, ⟨.Unsigned, 8⟩))
abbrev listV (xs : List Int) : Val := .seq (xs.map .int)
abbrev listPl (xs : List Int) : Pl := chainPl K false (payIts K (EE.of .int intR intPl xs)) fun N =>
  .tuple (fs.map fun x => (hdrCont (some ("len", IntTy.usize)) (EE.of Val.int intR intPl xs).length x.2).pv N)
abbrev listCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (EE.of Val.int intR intPl xs).length]

theorem encs (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) : EncsC tt 0 none Problems.SV0031.rust.list D dTy (fun A => listR A xs) (listV xs) (listPl xs) (listCh xs) :=
  encsC_header_of (n := 0) (sz := 24) (ho := 0) (lto := some 8) (lo := some 16) (obj := false) hK node hdr (by decide) rfl rfl (by decide) (fun _ _ h => by cases h; exact fits_usize) (by decide) fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) : DecsN tt 2 none Problems.SV0031.rust.list D dTy (fun A => listR A xs) (listV xs) :=
  decsN_header_of (n := 1) (sz := 24) (ho := 0) (lto := some 8) (lo := some 16) (obj := false) hK rfl node hdr (by decide) rfl (by decide +kernel) fun i _ => (decs_int .i64 i (by decide +kernel)).toN

/-- The layout, with its nodes named. -/
abbrev lay := MiniRust.RcHeaderL (K.rc 0 (some 8)) intR 24 0 (some 8) (some (16, ⟨.Unsigned, 8⟩))

/-- The list while `node` holds an `Rc` to the node at position `p`. -/
theorem hdrIn (xs : List Int) (p : Nat) (hp : p < xs.length) (h : ∀ i ∈ xs, IntTy.i64.Fits i) :
    (listPl xs).CountedIn dTy (fun A ids bs => ∃ ns, lay [p] A ns xs ids bs) (fun N => [p].map (N + ·)) ∧
      (listPl xs).PlacedIn dTy (fun n addrs N A ids bs => lay [p] A (cellNodes n addrs N xs.length) xs ids bs) (fun N => [p].map (N + ·)) :=
  header_in (types := tt) (n := 0) (o := none) (el := .int .i64) (ty := "i64") (lto := some 8) (lo := some 16) hK
    (by decide) rfl rfl (by decide) (fun _ _ h => by cases h; exact fits_usize) (fun i hi => encs_int (h i hi)) (by simpa using hp) (by simp)

theorem sizeAlign_d : sizeAlign dTy = .ok (dTy.sizeN, 8) := rfl

/-- `&mut self`: one of its nodes, at position `p`, is also `node`. -/
abbrev listArg (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (p : Nat) (hp : p < xs.length) {pt : MiniRust.PtrType} (hpt : SafePtr pt 24 8) : ArgSpec :=
  rcRefArg tt 2 Problems.SV0031.rust.list D dTy (listV xs) (listPl xs)
    (counted_ref hpt sizeAlign_d (by decide) (hdrIn xs p hp h).1) (listCh xs) true nofun

/-- The arguments, `&mut self` and `node` (cell `0` holds the list, the nodes are from cell `1` on). -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (p : Nat) (hp : p < xs.length) {pt : MiniRust.PtrType} (hpt : SafePtr pt 24 8) : List SliceSpec :=
  [.obj (listArg xs h p hp hpt), .obj (rcNodeArg (.int p) (0 + 1 + p))]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- The node at position `p` is in cell `1 + p`. -/
theorem cells (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (p : Nat) (hp : p < xs.length) {pt : MiniRust.PtrType} (hpt : SafePtr pt 24 8) :
    HasCell (specSS (args xs h p hp hpt) 0) .Heap (nodeTy K) (0 + 1 + p) :=
  refd_hasCell (js := payIts K (EE.of Val.int intR intPl xs)) (inn := fun N => [p].map (N + ·)) (goods (types := tt) (ty := "i64") (n := 0) (o := none) (el := .int .i64) fun i hi => encs_int (h i hi)) (j := 0) (es := args xs h p hp hpt) rfl (by simpa [EE.of] using hp)

/-- **SV-0031's `Impl.Total` from a summary of `unlink_node`**: after the call the argument's cell holds (bytes `bs`) the list `ys`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln lx : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 24 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, rcTy)])
    (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (p : Nat) (hp : p < xs.length) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, rcTy)] (sliceImage (args xs h p hp (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ listR A ys ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [listV ys, .int p]) :
    (impl prog).Total (xs, p) ok := by
  have hpt := MiniRust.Entry.safePtr_ref (mu := m) hlay hinh
  refine total_of_summary_unit_slices (impl prog) (xs, p) ok (es := args xs h p hp (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    ⟨hF, rfl, rfl, rfl, ?_, ?_, .cons (SliceSpec.LocalOk.in (e := .obj (listArg xs h p hp hpt)) (rcArg_localOk (sizeAlign_thin hpt)) _) (.cons ?_ .nil),
      ?_, ?_, rfl, rfl, rfl⟩
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p' v e hp' hv he
    match k with
    | 0 =>
      cases hp'; cases hv; cases he
      exact .own 0 _ rfl rfl rfl rfl (rcRefArg_matchesAt (mu := true) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (show 2 ≤ 2 * depthC tt by decide)
        fun d st _ hd => (encs xs h).run d st hd)
    | 1 =>
      cases hp'; cases hv; cases he
      exact paramOk_rcNode (j := 0) node.o.h rfl rfl rfl rfl (by decide) rfl rfl rfl rfl (by simp [SliceSpec.chain, SliceSpec.chains, args, rcArg, specN, hp])
    | k + 2 => simp [args] at he
  · exact ⟨fun c h0 h1 => by simp [args, outs, rcNodeArg, rcArg], fun c h0 h1 => by simp [rcNodeArg] at h1; omega, trivial⟩
  · exact rcNodeArg_localOk hK (cells xs h p hp hpt)
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, rcNodeArg_fits⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, A, a, k, bs, ids, hA, hp', ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => listV ys, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, ⟨nofun, trivial⟩⟩, ?_⟩, hok⟩
    · exact rcRefArg_final (n := 2) (al := 8) (decs ys) sizeAlign_d
        (Left.of_rep hA hp' hc ha hnd hids (.of_good (MiniRust.Rep.rcHeader_good (MiniRust.Rep.pure_good _) _ _ _ _) ys) hrep)
    · intro q hq
      cases hq
      exact Abstract.toVal_hasTy (α := List Int) ys
    · intro j a h
      simpa [specIds, args, rcArg, rcNodeArg] using hj j a h

/-- **What `unlink_node` gets**: a pointer to a cell that holds the list `xs`, and an `Rc` to its node at position `p`. -/
theorem entry (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (p : Nat) (hp : p < xs.length) {pt : MiniRust.PtrType} (hpt : SafePtr pt 24 8) {n : Nat} {addrs : List Int}
    {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs h p hp hpt) 0) n addrs A) :
    ∃ (a : Int) (bs : MiniRust.Bytes) (ids : List Nat) (q : MiniRust.TPtr BasicMemory) (bn : MiniRust.Bytes),
      (sliceImage (args xs h p hp hpt)).args (cellPtrs n addrs) = [.Ptr ⟨⟨a, some (⟨n⟩, ())⟩, none⟩, rcVal q] ∧ a % 8 = 0 ∧
      A[n]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ rcTy.encode (P := MiniRust.BasicProvenance) (rcVal q) = .ok bn ∧
      MiniRust.RcNodeAt lay A xs p ids bs bn := by
  obtain ⟨a, bs, ids, h1, -, h3, -, -, h4, h5, -⟩ := rcRef_placedIn (hdrIn xs p hp h).2 sizeAlign_d hP (j := 0) (es := args xs h p hp hpt) rfl
  obtain ⟨g1, h6⟩ := rcNode_placed hK hP (cells xs h p hp hpt)
  exact ⟨a, bs, ids, _, _, congrArg₂ (fun a b => [a, b]) (Option.some.inj h1) (g1 _ _ _), h3, h4, h6, _, _, cellNodes_get n addrs (0 + 1) xs.length p hp, rfl, h5⟩

end SV0031Test
#print axioms SV0031Test.total
#print axioms SV0031Test.entry
