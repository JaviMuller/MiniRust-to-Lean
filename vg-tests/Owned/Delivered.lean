import Problems.VE0185.Problem
import Problems.VE0185.rust.Impl
import VGRustAdapterEntry
import MiniRustLean.Frontend.TypesElab

/-! Test of the entry lemma (plan C6): a result delivered in a parameter, VE-0185 (`swap(arr: &mut [i64], i, j)`, whose
specification returns the swapped array). `total` is the problem's `Impl.Total` from a summary of `swap`. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry (EntrySummaryH EntryFacts)
set_option maxRecDepth 100000

namespace VE0185Test
open Problems.VE0185 Problems.VE0185.rust
minirust_types tt from "VE0185.json"

abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev u64 : MiniRust.Ty := .Int ⟨.Unsigned, 8⟩
abbrev intR : Rep Int := Rep.int ⟨.Signed, 8⟩

theorem encs {xs : List Int} (h : ∀ i ∈ xs, IntTy.i64.Fits i) :
    ∀ i ∈ xs, Encs tt 1 none (.int .i64) "i64" i64 (fun A => intR A i) (.int i) (Pl.leaf (.int i)) := fun i hi => (encs_int (h i hi)).mono (by decide)

/-- The arguments. -/
def args (xs : List Int) (h : ∀ i ∈ xs, IntTy.i64.Fits i) (hs : 8 * xs.length ≤ 9223372036854775807) (i j : Int) {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hl : pt.layout = .Slice 8 8) (hinh : pt.inhabited = true) : List SliceSpec :=
  [.obj (seqArg tt 1 (.int .i64) "i64" i64 true .int intR (fun i => Pl.leaf (.int i)) xs (seq_good (m := m) hl hinh rfl (by decide) hs (encs h))),
   .scalar (.int i), .scalar (.int j)]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln li lj : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Slice 8 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (li, u64), (lj, u64)])
    (arr : Array Int) (h : ∀ i ∈ arr.toList, IntTy.i64.Fits i) (hs : 8 * arr.toList.length ≤ 9223372036854775807) (i j : Int)
    (hi : IntTy.usize.Fits i) (hj : IntTy.usize.Fits j) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt)), (li, u64), (lj, u64)] (sliceImage (args arr.toList h hs i j (m := m) hlay hinh))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (ys : List Int) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Heap, true, ()⟩ ∧
        ys.length = arr.toList.length ∧ Rep.seq 8 intR A ys [] bs ∧ (∀ a ∈ junk, a.live = false) ∧
        ok (.seq (ys.map .int)) [.seq (ys.map .int), .int i, .int j]) :
    (impl prog).Total (arr, i, j) ok := by
  refine total_of_summary_delivered (impl prog) (arr, i, j) ok (es := args arr.toList h hs i j (m := m) hlay hinh) (info := _) (dl := .finalOf 0)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (seqArg_localOk hlay) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .usize i hi⟩) (.cons (.inl ⟨_, _, rfl, rfl, IntTy.fits_mr .usize j hj⟩) .nil)),
      ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact seqArg_matches rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (encs h)
    | 1 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | 2 => cases hp; cases hv; cases he; cases ht; exact ⟨rfl, rfl, .inl ⟨_, _, rfl, rfl⟩⟩
    | k + 3 => simp [args] at he
  · simp only [args, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨seqArg_fits, trivial, trivial⟩
  · show (8 * (arr.toList.map Val.int).length + 0 : Nat) ≤ 2 ^ 63 - 1
    rw [List.length_map]; omega
  · rintro ps v cells n junk ⟨rfl, ys, A, a, k, bs, hA, hp, ha, hc, hlen, hrep, hj, hok⟩
    have hty : (Val.seq (ys.map .int)).hasTy .unit problem.sig.ret = true :=
      Abstract.toVal_hasTy (α := Array Int) ys.toArray
    refine ⟨rfl, fun _ => .seq (ys.map .int), ⟨Nat.zero_lt_succ _, hty⟩, ⟨fun _ => [], ⟨fun _ => ⟨?_, fun q hq => ?_⟩, trivial⟩, fun j a h => .inl (hj a (List.mem_of_getElem? h))⟩, hok⟩
    · exact seqArg_final hlen (fun y _ => decs_int .i64 y (by decide +kernel)) rfl
        (Left.of_rep hA hp hc ha .nil (by simp) (MiniRust.Entry.GoodV.of_good (MiniRust.Rep.seq_good (MiniRust.Rep.pure_good _)) ys) hrep)
    · cases hq; exact hty

end VE0185Test
#print axioms VE0185Test.total
