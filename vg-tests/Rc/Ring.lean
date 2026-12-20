import Problems.SV0023.Problem
import Problems.SV0023.rust.Impl
import VGRustAdapterEntry.Ring
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6) on a ring, SV-0023 (`overewrite(x: i64, b: &mut Buffer<i64>)`, `Buffer { active, inactive, len,
capacity }` over a circular chain of `capacity` nodes; the problem's `capacity` goes `into` the buffer). `total` is the problem's
`Impl.Total` from a summary of `overewrite`, `entry` what that function gets, in the predicates of `Proof/LayoutRc.lean`. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry
set_option maxRecDepth 100000

namespace SV0023Test
open Problems.SV0023 Problems.SV0023.rust
minirust_types tt from "SV0023.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩
abbrev intPl (i : Int) : Pl := Pl.leaf (.int i)
abbrev D : String := "translation::Buffer<i64>"
abbrev N : String := "translation::Node<i64>"
abbrev H : String := "std::option::Option<std::rc::Rc<std::cell::RefCell<translation::Node<i64>>>>"

/-- `Node { val: i64, next }`, as rustc lays it out. -/
abbrev K : NodeCfg := ⟨16, 0, i64, [], [(8, false)], rcLty⟩
theorem hK : RcNodeTy K 8 none := ⟨⟨rfl, by decide, rfl, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, rfl, by decide⟩
def node : RcChainTy tt H N K "val" "next" none := rc_chain_ty

/-- `Buffer { active, inactive, len, capacity }`. -/
abbrev fs : List (Nat × Nat) := [(0, 0), (8, 1), (16, 2), (24, 3)]
def hdr : RingTy tt D H "active" "inactive" "len" "capacity" fs := ring_ty
abbrev dTy : MTy := holdTy 32 fs (ringCont 0 0)
example : (tt.get? D).map (·.ty) = some dTy := rfl

/-- The buffer of capacity `cap`. -/
abbrev ringR (cap : Nat) : Rep (List Int) := Rep.rcRing (K.rc 8 none) intR 32 0 8 16 24 cap
abbrev listV (xs : List Int) : Val := .seq (xs.map .int)
abbrev bufPl (xs : List Int) (cap : Nat) : Pl := ringPl K fs (EE.of .int intR intPl xs) ⟨.int 0, fun A => intR A 0, intPl 0⟩ cap
abbrev layout : Layout := .ring "Buffer<i64>" "active" "inactive" "len" "capacity" (.chainOf "Node<i64>" (.int .i64))

theorem elems {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) : ∀ i ∈ xs, Encs tt 0 none (.int .i64) "i64" i64 (fun A => intR A i) (.int i) (intPl i) :=
  fun i hi => encs_int (h i hi)

theorem good (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (cap : Nat) (hc : xs.length ≤ cap) :
    (bufPl xs cap).Counted dTy (fun A => ringR cap A xs) :=
  counted_ring_of (types := tt) hK (by decide) rfl (by decide) hc zero_int (elems h)

theorem decs (xs : List Int) : DecsN tt 2 none layout D dTy (fun A ids bs => ∃ cap, ringR cap A xs ids bs) (listV xs) :=
  decsN_ring_of (n := 1) (obj := false) hK node hdr (by decide) rfl (by decide +kernel) (fun i => (decs_int .i64 i (by decide +kernel)).toN) fun _ _ _ _ h => h.1

theorem sizeAlign_d : sizeAlign dTy = .ok (dTy.sizeN, 8) := rfl

/-- The arguments, `x` and `&mut b`; `capacity` is not passed. -/
def args (x : Int) (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (cap : Nat) (hc : xs.length ≤ cap) {p : MiniRust.PtrType} (hp : SafePtr p 32 8) : List SliceSpec :=
  [.scalar (.int x), .obj (rcRefArg tt 2 layout D dTy (listV xs) (bufPl xs cap) (counted_ref hp sizeAlign_d (by decide) (good xs h cap hc)) fun N => [List.range' N cap]),
    .into (.int cap)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **SV-0023's `Impl.Total` from a summary of `overewrite`**: after the call the argument's cell holds (bytes `bs`) the buffer `ys`. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln lx : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 32 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(lx, i64), (ln, .Ptr (.Ref m pt))])
    (x : Int) (hx : IntTy.i64.Fits x) (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (cap : Nat) (hc : xs.length ≤ cap) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(lx, i64), (ln, .Ptr (.Ref m pt))] (sliceImage (args x xs h cap hc (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (cap' : Nat) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ ringR cap' A ys ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [.int x, listV ys, .int cap]) :
    (impl prog).Total (x, xs, cap) ok := by
  have hpt := MiniRust.Entry.safePtr_ref (mu := m) hlay hinh
  have hsh := sharesOk_plain (args x xs h cap hc hpt) 0 (by intro g hg; simp [args] at hg; subst hg; rfl)
  refine total_of_summary_unit_slices (impl prog) (x, xs, cap) ok (es := args x xs h cap hc hpt) (info := _)
    ⟨hF, rfl, rfl, rfl, ?_, hsh.1 ▸ hsh.2, .cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .i64 x hx⟩) (.cons (SliceSpec.LocalOk.in (e := .obj _) (rcArg_localOk (sizeAlign_thin hpt)) _) .nil),
      ?_, ?_, rfl, rfl, rfl⟩
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p v e hp hv he
    match k with
    | 0 =>
      cases hp; cases hv; cases he
      exact .own 0 _ rfl rfl rfl rfl (SliceSpec.Matches.at (types := tt) (t := "i64") (p := ⟨.int .i64, .value⟩) (v := .int x) (e := .scalar (.int x)) ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩ _)
    | 1 =>
      cases hp; cases hv; cases he
      exact .own 1 _ rfl rfl rfl rfl (rcRefArg_matchesAt (mu := true) (cap := some cap) rfl rfl rfl rfl rfl rfl rfl (m := 0) (by decide) (show 2 ≤ 2 * depthC tt by decide)
        fun d st hst hd => ring_steps_of (n := 0) (obj := false) hK node hdr hc zero_int (elems h) (by decide) hst (by rw [Nat.zero_add] at hd; exact hd))
    | 2 =>
      cases hp; cases hv; cases he
      exact .into 1 rfl
    | k + 3 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨trivial, rcArg_fits, trivial⟩
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, ys, cap', A, a, k, bs, ids, hA, hp, ha, hc', hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => listV ys, ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · have hgood := MiniRust.Rep.rcRing_good (c := K.rc 8 none) (r := intR) (MiniRust.Rep.pure_good _) 32 0 8 16 24 cap'
      exact rcRefArg_final (n := 2) (al := 8) (decs ys) sizeAlign_d
        ((Left.of_rep hA hp hc' ha hnd hids (.of_good hgood ys) hrep).mono fun A h => ⟨cap', h⟩)
    · intro q hq
      cases hq
      exact Abstract.toVal_hasTy (α := List Int) ys
    · intro j a h
      simpa [specIds, args, rcArg] using hj j a h

/-- **What `overewrite` gets**: `x`, and a pointer to a cell that holds the buffer of capacity `cap` with the values `xs`. -/
theorem entry (x : Int) (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (cap : Nat) (hc : xs.length ≤ cap) {p : MiniRust.PtrType} (hp : SafePtr p 32 8) {n : Nat}
    {addrs : List Int} {A : List MiniRust.Allocation} (hP : CellsPlaced (specSS (args x xs h cap hc hp) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (bs : MiniRust.Bytes) (ids : List Nat),
      ((sliceImage (args x xs h cap hc hp)).args (cellPtrs n addrs))[1]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧ a % 8 = 0 ∧
      A[n + N]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ ringR cap A xs ids bs := by
  obtain ⟨N, a, bs, ids, h1, -, h3, -, -, h4, h5, -⟩ := rcRef_placed (good xs h cap hc) sizeAlign_d hP (j := 1) (es := args x xs h cap hc hp) rfl
  exact ⟨N, a, bs, ids, h1, h3, h4, h5⟩

end SV0023Test
#print axioms SV0023Test.total
#print axioms SV0023Test.entry
