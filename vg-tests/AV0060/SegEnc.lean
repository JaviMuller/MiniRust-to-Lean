import AV0060.SegRep
import Problems.AV0060.Problem
import Problems.AV0060.rust.Impl
import VGRustAdapterEntry

/-! The adapter places a segment tree as `ST.repN` says, and decodes one from it. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Entry Problems.AV0060 Problems.AV0060.rust
open VG.Rust (Encs Decs FE FD Pl Ctx noneBoxR structR structTy)

abbrev obName := "std::option::Option<std::boxed::Box<translation::Node>>"
abbrev bName := "std::boxed::Box<translation::Node>"
abbrev nName := "translation::Node"

theorem amp1 : nName.startsWith "&" = false := by decide +kernel
theorem amp2 : obName.startsWith "&" = false := by decide +kernel
theorem amp3 : bName.startsWith "&" = false := by decide +kernel
theorem amp4 : "i64".startsWith "&" = false := by decide +kernel

/-- What the proof uses of the type table. -/
structure SegTypes (T : TypeTable) : Prop where
  node : ∃ ti, T.get? nName = some ti ∧ ti.ty = nTy ∧
    ti.variants = [("Node", [("val", "i64"), ("low", "i64"), ("high", "i64"), ("left", obName), ("right", obName)])]
  opt : ∃ ti, T.get? obName = some ti ∧ ti.discrs = [0, 1] ∧ ti.variants = [("None", []), ("Some", [("0", bName)])] ∧ ti.args[0]? = some bName
  box : ∃ ti, T.get? bName = some ti ∧ ti.pointee = some nName
  i64 : ∃ ti, T.get? "i64" = some ti ∧ ti.ty = .Int ⟨.Signed, 8⟩

abbrev i64T : Ty := .Int ⟨.Signed, 8⟩
abbrev intR (v : Int) : RepV := fun A => Rep.int ⟨.Signed, 8⟩ A v
abbrev boxR (r : RepV) : RepV := fun A => Rep.box 40 8 evalR A r
abbrev bp : PtrType := boxPtrTy 40 8

/-- The fields of a node: its integers, then its halves with predicates `R1`, `R2`. -/
abbrev nFds (v lo hi : Int) (R1 R2 : RepV) (v1 v2 : VG.Val) : List FD :=
  [⟨"val", .int .i64, "val", "i64", 0, i64T, intR v, .int v⟩, ⟨"low", .int .i64, "low", "i64", 8, i64T, intR lo, .int lo⟩,
   ⟨"high", .int .i64, "high", "i64", 16, i64T, intR hi, .int hi⟩,
   ⟨"left", .option (.box .self), "left", obName, 24, optPtrTy bp, R1, v1⟩, ⟨"right", .option (.box .self), "right", obName, 32, optPtrTy bp, R2, v2⟩]

theorem fieldsOk : FieldsOk 40 [(0, i64T), (8, i64T), (16, i64T), (24, optPtrTy bp), (32, optPtrTy bp)] := by decide

theorem intR_iff {v : Int} (h : I64 v) {A ids bs} : intR v A ids bs ↔ ids = [] ∧ bs = i64Bytes v :=
  ⟨Rep.int_i64_bytes h, by rintro ⟨rfl, rfl⟩; exact Rep.int_i64 h⟩

theorem structR_iff {v lo hi : Int} {R1 R2 : RepV} {v1 v2 : VG.Val} (hv : I64 v) (hlo : I64 lo) (hhi : I64 hi) {A ids bs} :
    structR (nFds v lo hi R1 R2 v1 v2) (headL 40 8) A ids bs ↔
      bs.length = 40 ∧ ∃ i1 i2, ids = i1 ++ i2 ∧ bs.take 8 = i64Bytes v ∧ (bs.drop 8).take 8 = i64Bytes lo ∧ (bs.drop 16).take 8 = i64Bytes hi ∧
        R1 A i1 ((bs.drop 24).take 8) ∧ R2 A i2 ((bs.drop 32).take 8) := by
  have e1 : (i64T).sizeN = 8 := rfl
  have e2 : (optPtrTy bp).sizeN = 8 := rfl
  have e3 : (headL 40 8).head_size_and_align.1 = 40 := rfl
  simp only [structR, StructV, e3, List.map_cons, List.map_nil, FD.fv, FieldsV, e1, e2, intR_iff hv, intR_iff hlo, intR_iff hhi, List.drop_zero]
  constructor
  · rintro ⟨h, _, _, rfl, ⟨rfl, h1⟩, _, _, rfl, ⟨rfl, h2⟩, _, _, rfl, ⟨rfl, h3⟩, i1, _, rfl, h4, i2, _, rfl, h5, rfl⟩
    exact ⟨h, i1, i2, by simp, h1, h2, h3, h4, h5⟩
  · rintro ⟨h, i1, i2, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨h, [], _, rfl, ⟨rfl, h1⟩, [], _, rfl, ⟨rfl, h2⟩, [], _, rfl, ⟨rfl, h3⟩, i1, i2, rfl, h4, i2, [], by simp, h5, rfl⟩

theorem bytes_split {bs : Bytes} (h : bs.length = 40) :
    bs = bs.take 8 ++ (bs.drop 8).take 8 ++ (bs.drop 16).take 8 ++ (bs.drop 24).take 8 ++ (bs.drop 32).take 8 := by
  match bs, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 :: [], _ => rfl

/-- A leaf's bytes, as the adapter's struct. -/
theorem leaf_iff {v lo hi : Int} {v1 v2 : VG.Val} (hv : I64 v) (hlo : I64 lo) (hhi : I64 hi) {A ids bs} :
    structR (nFds v lo hi noneBoxR noneBoxR v1 v2) (headL 40 8) A ids bs ↔ (ST.leaf v lo hi).repN A ids bs := by
  rw [structR_iff hv hlo hhi]
  constructor
  · rintro ⟨h, _, _, rfl, h1, h2, h3, ⟨rfl, h4⟩, ⟨rfl, h5⟩⟩
    refine ⟨rfl, ?_⟩
    rw [bytes_split h, h1, h2, h3, h4, h5]; rfl
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, [], [], rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem node_iff {v lo hi : Int} {l r : ST} {v1 v2 : VG.Val} (hv : I64 v) (hlo : I64 lo) (hhi : I64 hi) {A ids bs} :
    structR (nFds v lo hi (boxR l.repN) (boxR r.repN) v1 v2) (headL 40 8) A ids bs ↔ (ST.node v lo hi l r).repN A ids bs := by
  rw [structR_iff hv hlo hhi]
  constructor
  · rintro ⟨h, _, _, rfl, h1, h2, h3, ⟨kl, al, dl, il, rfl, h4, a1, a2, a3, a4, -, a5⟩, ⟨kr, ar, dr, ir, rfl, h5, b1, b2, b3, b4, -, b5⟩⟩
    refine ⟨kl, al, dl, il, kr, ar, dr, ir, rfl, ?_, a1, ⟨a2, a3, a4⟩, a5, b1, ⟨b2, b3, b4⟩, b5⟩
    rw [bytes_split h, h1, h2, h3, h4, h5]; rfl
  · rintro ⟨kl, al, dl, il, kr, ar, dr, ir, rfl, rfl, a1, ⟨a2, a3, a4⟩, a5, b1, ⟨b2, b3, b4⟩, b5⟩
    exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, ⟨kl, al, dl, il, rfl, rfl, a1, a2, a3, a4, ST.repN_len a5, a5⟩,
      ⟨kr, ar, dr, ir, rfl, rfl, b1, b2, b3, b4, ST.repN_len b5, b5⟩⟩

theorem fits_i64 {v : Int} (h : I64 v) : VG.Rust.IntTy.Fits .i64 v := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [VG.Rust.IntTy.range] <;> omega

variable {T : TypeTable}

theorem encN (hT : SegTypes T) : ∀ {t : ST}, t.Fits → ∀ o : Ctx, ∃ p : Pl, Encs T 0 o node nName nTy t.repN (Node.toV t.toNode) p
  | .leaf v lo hi, ⟨h1, h2, h3⟩, o => by
    obtain ⟨tn, hn, -, hv⟩ := hT.node
    obtain ⟨tp, ho, hd, hov, -⟩ := hT.opt
    have hN : ∀ o', Encs T 0 o' (.option (.box .self)) obName (optPtrTy bp) noneBoxR .none ((Pl.fields []).variant 0) :=
      fun o' => VG.Rust.encs_optionBox_none ho hd hov
    refine ⟨_, (VG.Rust.encs_record (types := T) (n := 0) (gs :=
      [⟨⟨"val", .int .i64, "val", "i64", 0, i64T, intR v, .int v⟩, Pl.leaf (.int v)⟩, ⟨⟨"low", .int .i64, "low", "i64", 8, i64T, intR lo, .int lo⟩, Pl.leaf (.int lo)⟩,
       ⟨⟨"high", .int .i64, "high", "i64", 16, i64T, intR hi, .int hi⟩, Pl.leaf (.int hi)⟩,
       ⟨⟨"left", .option (.box .self), "left", obName, 24, optPtrTy bp, noneBoxR, .none⟩, (Pl.fields []).variant 0⟩,
       ⟨⟨"right", .option (.box .self), "right", obName, 32, optPtrTy bp, noneBoxR, .none⟩, (Pl.fields []).variant 0⟩]) (head := headL 40 8)
      (by decide) hn hv rfl fieldsOk rfl ?_).congr fun A ids bs h => (leaf_iff h1 h2 h3).mp h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl)
    · exact VG.Rust.encs_int (fits_i64 h1)
    · exact VG.Rust.encs_int (fits_i64 h2)
    · exact VG.Rust.encs_int (fits_i64 h3)
    · exact hN _
    · exact hN _
  | .node v lo hi l r, ⟨h1, h2, h3, h4, h5⟩, o => by
    obtain ⟨tn, hn, hty, hv⟩ := hT.node
    obtain ⟨tp, ho, hd, hov, ha⟩ := hT.opt
    obtain ⟨tb, hb, hp⟩ := hT.box
    have hS : ∀ {t : ST}, (∀ o : Ctx, ∃ p : Pl, Encs T 0 o node nName nTy t.repN (Node.toV t.toNode) p) →
        ∃ p, Encs T 2 (some node) (.option (.box .self)) obName (optPtrTy bp) (boxR t.repN) (.some (Node.toV t.toNode)) p := fun ih => by
      obtain ⟨p, hp0⟩ := ih (some node)
      have hs := VG.Rust.encs_self (o := some node) (l := node) rfl hp0
      have hbx := VG.Rust.encs_box (p := bp) (τ := nTy) (al := 8) (safePtr_box 40 8) rfl (by decide) hb hp hn hty hs
      exact ⟨_, (VG.Rust.encs_optionBox_some (pf := ⟨⟨"0", .box .self, "0", bName, 0, .Ptr bp, _, _⟩, _⟩) (e := 40) (al := 8) (safePtr_box 40 8)
        (by decide) ho hd hov ha rfl rfl rfl hbx).mono (by omega)⟩
    obtain ⟨pl, hl⟩ := hS (encN hT h4)
    obtain ⟨pr, hr⟩ := hS (encN hT h5)
    refine ⟨_, (VG.Rust.encs_record (types := T) (n := 2) (gs :=
      [⟨⟨"val", .int .i64, "val", "i64", 0, i64T, intR v, .int v⟩, Pl.leaf (.int v)⟩, ⟨⟨"low", .int .i64, "low", "i64", 8, i64T, intR lo, .int lo⟩, Pl.leaf (.int lo)⟩,
       ⟨⟨"high", .int .i64, "high", "i64", 16, i64T, intR hi, .int hi⟩, Pl.leaf (.int hi)⟩,
       ⟨⟨"left", .option (.box .self), "left", obName, 24, optPtrTy bp, boxR l.repN, .some (Node.toV l.toNode)⟩, pl⟩,
       ⟨⟨"right", .option (.box .self), "right", obName, 32, optPtrTy bp, boxR r.repN, .some (Node.toV r.toNode)⟩, pr⟩]) (head := headL 40 8)
      (by decide) hn hv rfl fieldsOk rfl ?_).congr fun A ids bs h => (node_iff h1 h2 h3).mp h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl)
    · exact (VG.Rust.encs_int (fits_i64 h1)).mono (by omega)
    · exact (VG.Rust.encs_int (fits_i64 h2)).mono (by omega)
    · exact (VG.Rust.encs_int (fits_i64 h3)).mono (by omega)
    · exact hl
    · exact hr

theorem decN (hT : SegTypes T) : ∀ {t : ST}, t.Fits → ∀ o : Ctx, Decs T 5 o node nName nTy t.repN (Node.toV t.toNode)
  | .leaf v lo hi, ⟨h1, h2, h3⟩, o => by
    obtain ⟨tn, hn, -, hv⟩ := hT.node
    obtain ⟨tp, ho, hd, hov, -⟩ := hT.opt
    have hN : Decs T 4 (some node) (.option (.box .self)) obName (optPtrTy bp) noneBoxR .none :=
      (VG.Rust.decs_optionBox_none amp2 ho (by rw [hd]; rfl) hov).mono (by omega)
    refine (VG.Rust.decs_record (n := 4) (gs := nFds v lo hi noneBoxR noneBoxR .none .none) (head := headL 40 8) amp1 hn hv rfl rfl ?_).congr
      fun A ids bs h => (leaf_iff h1 h2 h3).mpr h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl)
    · exact (VG.Rust.decs_int .i64 v amp4).mono (by omega)
    · exact (VG.Rust.decs_int .i64 lo amp4).mono (by omega)
    · exact (VG.Rust.decs_int .i64 hi amp4).mono (by omega)
    · exact hN
    · exact hN
  | .node v lo hi l r, ⟨h1, h2, h3, h4, h5⟩, o => by
    obtain ⟨tn, hn, hty, hv⟩ := hT.node
    obtain ⟨tp, ho, hd, hov, ha⟩ := hT.opt
    obtain ⟨tb, hb, hp⟩ := hT.box
    have hS : ∀ {t : ST}, (∀ o : Ctx, Decs T 5 o node nName nTy t.repN (Node.toV t.toNode)) →
        Decs T 4 (some node) (.option (.box .self)) obName (optPtrTy bp) (boxR t.repN) (.some (Node.toV t.toNode)) := fun ih => by
      have hs := VG.Rust.decs_self (o := some node) (l := node) amp1 rfl (ih (some node))
      have hbx := VG.Rust.decs_box (p := bp) (τ := nTy) (al := 8) (safePtr_box 40 8) rfl (by decide) amp3 hb hp hn hty (by simp only [VG.Rust.depthC]; omega) hs
      exact (VG.Rust.decs_optionBox_some (pf := ⟨"0", .box .self, "0", bName, 0, .Ptr bp, _, _⟩) (e := 40) (al := 8) (safePtr_box 40 8)
        amp2 ho (by rw [hd]; rfl) hov rfl rfl rfl hbx).mono (by omega)
    have hl := hS (decN hT h4)
    have hr := hS (decN hT h5)
    refine (VG.Rust.decs_record (n := 4) (gs := nFds v lo hi (boxR l.repN) (boxR r.repN) (.some (Node.toV l.toNode)) (.some (Node.toV r.toNode)))
      (head := headL 40 8) amp1 hn hv rfl rfl ?_).congr fun A ids bs h => (node_iff h1 h2 h3).mpr h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl | rfl | rfl)
    · exact (VG.Rust.decs_int .i64 v amp4).mono (by omega)
    · exact (VG.Rust.decs_int .i64 lo amp4).mono (by omega)
    · exact (VG.Rust.decs_int .i64 hi amp4).mono (by omega)
    · exact hl
    · exact hr

end MiniRust.VGTest.AV0060
