import Problems.W31322.Problem
import Problems.W31322.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab

/-! Test of the owned layouts (plan C6): W3-1322, `&mut Buffer { data: Vec<char>, l: usize, r: usize }`, the class of the
structs with `Vec` fields behind a reference. `total` is the problem's `Impl.Total` from a summary of `left` about the
buffer only, `entry` what the summary gets. -/

open VG VG.Rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry (sizeAlign SafePtr RepV StructV GoodV vecTy EntrySummaryH EntryFacts cellPtrs)
namespace W31322Test
open Problems.W31322 Problems.W31322.rust

minirust_types tt from "W31322.json"
set_option maxRecDepth 100000

def vt : VecTable tt "std::vec::Vec<char>" := vec_table
def ve : VecEnc vt := vec_enc

abbrev B : String := "translation::Buffer"
abbrev u64 : MiniRust.Ty := .Int ⟨.Unsigned, 8⟩
abbrev head : MiniRust.TupleHeadLayout := ⟨40, 8, none⟩

/-- `Buffer { data, l, r }`. -/
def fields (b : Buffer) : List FE :=
  [⟨⟨"data", .vec .char, "data", "std::vec::Vec<char>", 0, vecTy, fun A => Rep.vec 4 4 charRep A b.data.toList, .seq (b.data.toList.map .char)⟩,
      Pl.vec (.Int ⟨.Unsigned, 4⟩) 4 ((EE.of .char charRep charPl b.data.toList).map (EE.it (.Int ⟨.Unsigned, 4⟩)))⟩,
   ⟨⟨"l", .int .usize, "l", "usize", 24, u64, fun A => Rep.int ⟨.Unsigned, 8⟩ A b.l, .int b.l⟩, Pl.leaf (.int b.l)⟩,
   ⟨⟨"r", .int .usize, "r", "usize", 32, u64, fun A => Rep.int ⟨.Unsigned, 8⟩ A b.r, .int b.r⟩, Pl.leaf (.int b.r)⟩]

abbrev bufTy : MiniRust.Ty := structTy [⟨"", .unit, "", "", 0, vecTy, fun _ _ _ => True, .unit⟩, ⟨"", .unit, "", "", 24, u64, fun _ _ _ => True, .unit⟩,
  ⟨"", .unit, "", "", 32, u64, fun _ _ _ => True, .unit⟩] head

/-- A `Buffer`'s bytes. -/
def bufRep (b : Buffer) : RepV := structR ((fields b).map FE.toFD) head

theorem encs (b : Buffer) (hs : 4 * b.data.size ≤ 9223372036854775807) (hl : IntTy.usize.Fits b.l) (hr : IntTy.usize.Fits b.r) :
    Encs tt 0 none (binding.params[0].layout) B bufTy (bufRep b) (Abstract.toVal b) (Pl.fields (fields b)) := by
  refine encs_struct (n := 0) (gs := fields b) (head := head) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) ?_
  intro g hg
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact encs_vec_of ve (by decide) rfl rfl rfl (by decide) (by decide) hs fun c _ => encs_char
  · exact encs_int hl
  · exact encs_int hr

theorem decs (b : Buffer) : Decs tt 2 none (binding.params[0].layout) B bufTy (bufRep b) (Abstract.toVal b) := by
  refine decs_struct (gs := (fields b).map FE.toFD) (head := head) (by decide +kernel) rfl rfl (by shape [fields]) ?_
  intro g hg
  simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact decs_vec (r := charRep) (n := 1) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
      fun c _ => decs_char c (by decide +kernel)
  · exact decs_int .usize _ (ty := "usize") (by decide +kernel)
  · exact decs_int .usize _ (ty := "usize") (by decide +kernel)

theorem sizeAlign_buf : sizeAlign bufTy = .ok (bufTy.sizeN, 8) := rfl

/-- The argument, `&mut b`. -/
def arg (b : Buffer) (hs : 4 * b.data.size ≤ 9223372036854775807) (hl : IntTy.usize.Fits b.l) (hr : IntTy.usize.Fits b.r)
    {p : MiniRust.PtrType} (hp : SafePtr p 40 8) : List SliceSpec :=
  [.obj (refArg tt 2 (binding.params[0].layout) B bufTy true (Abstract.toVal b) (Pl.fields (fields b))
    (good_ref hp sizeAlign_buf (by decide +kernel) (encs b hs hl hr).good))]

def impl (prog : MiniRust.Program) : VG.Impl VG.Rust.adapter problem where
  prog := ⟨prog, tt⟩
  binding := ⟨binding, problem.sig⟩

/-- **W3-1322's `Impl.Total` from a summary of `left`**: after the call the argument's cell holds (bytes `bs`) the buffer
`b'`, its `Vec`'s buffer an argument cell or an allocation the call made, every other allocation the call made is dead. -/
theorem total (prog : MiniRust.Program) {fe : MiniRust.Function} {ln : MiniRust.LocalName} {m : MiniRust.Mutability}
    {pt : MiniRust.PointeeInfo} (hlay : pt.layout = .Sized 40 8) (hinh : pt.inhabited = true)
    (hF : EntryFacts prog tt.entry fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt))])
    (b : Buffer) (hs : 4 * b.data.size ≤ 9223372036854775807) (hl : IntTy.usize.Fits b.l) (hr : IntTy.usize.Fits b.r)
    (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH prog fe MiniRust.unit_type [(ln, .Ptr (.Ref m pt))] (sliceImage (arg b hs hl hr (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)))
      fun ps v cells n junk => v = .Tuple [] ∧ ∃ (b' : Buffer) (A : List MiniRust.Allocation) (a : Int) (k : Nat) (bs : MiniRust.Bytes) (ids : List Nat),
        (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
        ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ bufRep b' A ids bs ∧
        (∀ j a, junk[j]? = some a → a.live = false ∨ n + j ∈ ids) ∧ ok .unit [Abstract.toVal b']) :
    (impl prog).Total b ok := by
  refine total_of_summary_unit_slices (impl prog) b ok (es := arg b hs hl hr (MiniRust.Entry.safePtr_ref (mu := m) hlay hinh)) (info := _)
    (EntrySetup.shared ⟨hF, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin (MiniRust.Entry.safePtr_ref hlay hinh))) .nil, ?_, ?_, rfl, rfl, rfl⟩)
    (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) ((encs b hs hl hr).mono (by decide))
    | k + 1 => simp [arg] at he
  · simp only [arg, List.mem_singleton, forall_eq]
    exact ownedArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)
  · rintro ps v cells n junk ⟨rfl, b', A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj, hok⟩
    refine ⟨rfl, fun _ => Abstract.toVal b', ⟨fun _ => ids, ⟨fun _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩, hok⟩
    · refine refArg_final (decs b') sizeAlign_buf (Left.of_rep hA hp hc ha hnd hids (.struct ?_) hrep)
      intro f hf
      simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, FD.fv] at hf
      rcases hf with rfl | rfl | rfl
      · exact .of_good (MiniRust.Rep.vec_good charRep_good) _
      · exact intRep_good _
      · exact intRep_good _
    · intro q hq
      cases hq
      exact Abstract.toVal_hasTy (α := Buffer) b'
    · intro j a h
      simpa [specIds, arg, ownedArg] using hj j a h

/-- **What `left` gets**: a pointer to a cell that holds the buffer `b`. -/
theorem entry (b : Buffer) (hs : 4 * b.data.size ≤ 9223372036854775807) (hl : IntTy.usize.Fits b.l) (hr : IntTy.usize.Fits b.r)
    {p : MiniRust.PtrType} (hp : SafePtr p 40 8) {n : Nat} {addrs : List Int} {A : List MiniRust.Allocation}
    (hP : CellsPlaced (specSS (arg b hs hl hr hp) 0) n addrs A) :
    ∃ (N : Nat) (a : Int) (bs : MiniRust.Bytes) (ids : List Nat),
      ((sliceImage (arg b hs hl hr hp)).args (cellPtrs n addrs))[0]? = some (.Ptr ⟨⟨a, some (⟨n + N⟩, ())⟩, none⟩) ∧ a % 8 = 0 ∧
      A[n + N]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧ bufRep b A ids bs := by
  obtain ⟨N, a, bs, ids, h1, h2, -, h3, -, -, h4, h5, -⟩ := celled_placed (encs b hs hl hr).good sizeAlign_buf hP (j := 0) (es := arg b hs hl hr hp) rfl
  refine ⟨N, a, bs, ids, ?_, h3, h4, h5⟩
  refine h1.trans ?_; simp only [PV.toValue, thinAt_zero, h2]

/-- The buffer's bytes as the library states a struct: `data` a `Rep.vec`, `l` and `r` integers. -/
theorem bufRep_rep (b : Buffer) {A : List MiniRust.Allocation} {ids : List Nat} {bs : MiniRust.Bytes} :
    bufRep b A ids bs ↔ Rep.sized 40 (Rep.both (Rep.field 0 24 (Rep.vec 4 4 charRep))
      (Rep.both (Rep.field 24 8 (Rep.int ⟨.Unsigned, 8⟩)) (Rep.field 32 8 (Rep.int ⟨.Unsigned, 8⟩)))) A (b.data.toList, b.l, b.r) ids bs :=
  MiniRust.Entry.structV_sized fun h =>
    MiniRust.Entry.fieldsV_both (o := 0) (τ := vecTy) (r := Rep.vec 4 4 charRep) (x := b.data.toList) (by rw [h]; decide) fun _ =>
    MiniRust.Entry.fieldsV_both (o := 24) (τ := u64) (r := Rep.int ⟨.Unsigned, 8⟩) (x := b.l) (by rw [h]; decide) fun _ =>
    MiniRust.Entry.fieldsV_field (o := 32) (τ := u64) (r := Rep.int ⟨.Unsigned, 8⟩) (x := b.r) (by rw [h]; decide)

end W31322Test
#print axioms W31322Test.total
#print axioms W31322Test.entry
#print axioms W31322Test.bufRep_rep
