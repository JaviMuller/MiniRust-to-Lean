import Problems.SV0004.Problem
import Problems.SV0004.rust.Impl
import VGRustAdapterEntry.RcCursor
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on a cursor, SV-0004 (`Cursor::insert_before(&mut self, value: i64)`, `Cursor { list: &mut List,
current }`, `List { head, tail }` over `Rc<RefCell<Node>>` with `Weak` back links). `total` is the problem's `Impl.Total` from a summary
of `insert_before`, `entry` what that function gets, in the predicates of `Proof/LayoutRc.lean`. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace SV0004Test
open Problems.SV0004 Problems.SV0004.rust
minirust_types tt from "SV0004.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev C : String := "translation::Cursor<'_, i64>"
abbrev D : String := "translation::List<i64>"
abbrev N : String := "translation::Node<i64>"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"

/-- `Node { data: i64, next, prev }`, as rustc lays it out. -/
abbrev K : NodeCfg := ⟨24, 0, i64, [], [(8, false), (16, true)], rcLty⟩
theorem hK : RcNodeTy K 8 (some 16) := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H N K "data" "next" (some "prev") := rc_dchain_ty

/-- `List { head, tail }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1)]
def hdr : HdrTy tt D H "head" (some "tail") none fs := hdr_ty
abbrev dTy : MTy := holdTy 16 fs (hdrCont none 0)
example : (tt.get? D).map (·.ty) = some dTy := rfl

/-- `Cursor { list, current }`. -/
def cursor : CursorTy tt C "list" "current" D H dTy := cursor_ty
/-- The type of `list`, `&mut List`. -/
abbrev lp : MiniRust.PtrType := .Ref .Mutable ⟨.Sized 16 8, true, .Sized [], true, true⟩
theorem hlp : SafePtr lp 16 8 := MiniRust.Entry.safePtr_ref rfl rfl
abbrev cTy : MTy := cursorTy 16 0 8 lp
example : (tt.get? C).map (·.ty) = some cTy := rfl

abbrev cursR : Rep (List Int × Nat) := Rep.rcCursor (MiniRust.RcHeaderL (K.rc 8 (some 16)) intR 16 0 (some 8) none) 16 0 8 16 8
abbrev cursV (xs : List Int) (p : Nat) : Val := .tuple [.seq (xs.map .int), .int p]
abbrev es (xs : List Int) : List EE := EE.of .int intR intPl xs
abbrev cursPl (xs : List Int) (p : Nat) : Pl := chainPlX K false (payIts K (es xs)) 1
  (fun N L => .tuple [.ptr L 0, (Cont.link (curPos (es xs).length p)).pv N])
  fun N _ => [(dTy, .Stack, .tuple (fs.map fun x => (hdrCont none (es xs).length x.2).pv N))]
abbrev cursCh (xs : List Int) (N : Nat) : List (List Nat) := [List.range' N (es xs).length]
abbrev L : Layout := .cursor "Cursor<i64>" "list" "current" Problems.SV0004.rust.list

theorem encs (xs : List Int) (p : Nat) (hp : if xs = [] then p = 0 else p < xs.length) (h : ∀ i ∈ xs, IntTy.i64.Fits i) :
    EncsC tt 0 none L C cTy (fun A => cursR A (xs, p)) (cursV xs p) (cursPl xs p) (cursCh xs) :=
  encsC_cursor_of (n := 0) (hsz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK node hdr cursor (by decide) rfl rfl (by decide) (by decide)
    (by simp) (by decide) hlp rfl (by decide) hp fun i hi => encs_int (h i hi)

theorem decs (xs : List Int) (p : Nat) : DecsN tt 3 none L C cTy (fun A => cursR A (xs, p)) (cursV xs p) :=
  decsN_cursor_of (n := 1) (hsz := 16) (ho := 0) (lto := some 8) (lo := none) (obj := false) hK rfl node hdr cursor (by decide) rfl (by decide) hlp rfl
    (by decide +kernel) (by decide +kernel) fun i _ => (decs_int .i64 i (by decide +kernel)).toN

theorem sizeAlign_c : sizeAlign cTy = .ok (cTy.sizeN, 8) := rfl

/-- The arguments, `&mut self` and `value`. -/
def args (xs : List Int) (p : Nat) (hp : if xs = [] then p = 0 else p < xs.length) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) {pt : MiniRust.PtrType}
    (hpt : SafePtr pt 16 8) : List SliceSpec :=
  [.obj (rcRefArg tt 3 L C cTy (cursV xs p) (cursPl xs p) (counted_ref hpt sizeAlign_c (by decide) (encs xs p hp h).good) (cursCh xs)), .scalar (.int x)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **SV-0004's `Impl.Total` from a summary of `insert_before`**: after the call the argument's cell holds (bytes `bs`) a cursor over the
list `ys`, at its node `q`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln lx : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 16 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i64)])
    (xs : List Int) (p : Nat) (hp : if xs = [] then p = 0 else p < xs.length) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) (hx : IntTy.i64.Fits x)
    (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (lx, i64)]
      (sliceImage (args xs p hp h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (q : Nat) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes)
        (ids : List Nat), (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧
        cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ cursR A (ys, q) ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [cursV ys q, .int x]) :
    (impl prog).Total (⟨xs, p⟩, x) ok := by
  refine total_of_summary_unit_slices (impl prog) (⟨xs, p⟩, x) ok (es := args xs p hp h x (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (rcArg_localOk (sizeAlign_thin (MiniRust.Entry.safePtr_ref hlay hinh))) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 x hx⟩) .nil),
      ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p' v e t hp' hv he ht
    match k with
    | 0 =>
      cases hp'; cases hv; cases he; cases ht
      exact rcRefArg_matches (mu := true) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (by decide) (encs xs p hp h)
    | 1 => cases hp'; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 2 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, q, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => cursV ys q, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · exact rcRefArg_final (n := 3) (al := 8) (decs ys q) sizeAlign_c
        (Left.of_rep hA hp hc ha hnd hids (.of_good (MiniRust.Rep.rcCursor_good (fun at_ => MiniRust.rcHeaderL_good (MiniRust.Rep.pure_good _) _ _ _ _ at_) _ _ _ _ _) (ys, q)) hrep)
    · intro r hr
      cases hr
      exact Abstract.toVal_hasTy (α := Cursor) ⟨ys, q⟩
    · intro j a h
      simpa [specIds, args, rcArg] using hj j a h

/-- **What `insert_before` gets**: a pointer to a cell that holds a cursor over the list `xs`, at its node `p`. -/
theorem entry (xs : List Int) (p : Nat) (hp : if xs = [] then p = 0 else p < xs.length) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (x : Int) {pt : MiniRust.PtrType}
    (hpt : SafePtr pt 16 8) {n : Nat} {addrs : List Int} {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args xs p hp h x hpt) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (bs : MiniRust.Bytes) (ids : List Nat),
      ((sliceImage (args xs p hp h x hpt)).args (cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧ a % 8 = 0 ∧
      A[n + N]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ cursR A (xs, p) ids bs := by
  obtain ⟨N, a, bs, ids, h1, -, h3, -, -, h4, h5, -⟩ := rcRef_placed (encs xs p hp h).good sizeAlign_c hP (j := 0) (es := args xs p hp h x hpt) rfl
  exact ⟨N, a, bs, ids, h1, h3, h4, h5⟩

end SV0004Test
#print axioms SV0004Test.total
#print axioms SV0004Test.entry
