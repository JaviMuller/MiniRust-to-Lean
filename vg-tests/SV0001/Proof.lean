import Problems.SV0001.Problem
import Problems.SV0001.rust.Impl
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Library.BundlesBox
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Frontend.Elab
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.BoxSide

/-! SV-0001's `Impl.Correct` for `rust/rotate_left.rs` (plan A8, a test of the proof tools, as
`vg-tests/CL0159/Proof.lean`, which says how to check it): `Node::rotate_left` relinks two nodes of a
tree of boxes. `rotate_summary` says which bytes it writes; the entry half places two trees with the
adapter's owned layouts and reads the rotated one back. -/

namespace MiniRust.VGTest.SV0001
open MiniRust MiniRust.Entry MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Rotate from "program.json" fn 3 leaving 7

/-- The byte of an `i8`. -/
def i8Byte (b : Int) : AbstractByte BasicProvenance := .Init (UInt8.ofNat (b % 256).toNat) none

/-- The bytes of a `Node<i64>`: the value, the links `l` and `r`, the balance factor and the padding. -/
def nodeBytes (v : Int) (l r : Option (Nat × Int)) (b : Int) (pad : List (AbstractByte BasicProvenance)) :
    List (AbstractByte BasicProvenance) :=
  i64Bytes v ++ optPtrBytes l ++ optPtrBytes r ++ [i8Byte b] ++ pad

/-- A live node in memory. -/
def nodeAlloc (v : Int) (l r : Option (Nat × Int)) (b : Int) (pad : List (AbstractByte BasicProvenance)) (a : Int) : Allocation :=
  ⟨(nodeBytes v l r b pad).toArray, a, 8, .Heap, true, ()⟩

theorem optPtrBytes_eight (p : Option (Nat × Int)) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, optPtrBytes p = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases p with _ | ⟨k, a⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem list_seven {α : Type} {l : List α} (h : l.length = 7) : ∃ b0 b1 b2 b3 b4 b5 b6, l = [b0, b1, b2, b3, b4, b5, b6] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The return of `()` after calls: the exit's allocations are the caller's as the execution left them. The return place is looked up
through the writes to other allocations (`r ≠ k` in the context). -/
macro "minirust_return_zst" : tactic => `(tactic| (
  first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit ?_ ?_
  · repeat (first | assumption | rw [List.getElem?_set_ne (by first | assumption | exact Ne.symm (by assumption))])
  · unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    first | minirust_junk_parts | minirust_junk_dead))

/-- **Summary of `rotate_left(root, z)`**: `root` (the box at `ko`) owns the node `x` at `kx`, without a right
child, and `z` is the node at `kz`. Afterwards the box holds `z`, whose left child is `x` and whose former
left child `b` is `x`'s right child; the balance factors are 1 and -1 if `z`'s was 0, else 0. -/
theorem rotate_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Rotate.Names) (hb : Rotate.Body prog ns) (hp : Rotate.Ptrs fp ns)
    (vx vz bx bz : Int) (a b c : Option (Nat × Int)) (px pz : List (AbstractByte BasicProvenance))
    (hbz : I8 bz) (hpx : px.length = 7) (hpz : pz.length = 7) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String) (ko kx kz : Nat) (ao ax az : Int) (kd : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[ko]? = some ⟨(ptrBytes kx ax).toArray, ao, 8, kd, true, ()⟩ → BoxAddr ao 8 →
      pre[kx]? = some (nodeAlloc vx a none bx px ax) → BoxAddr ax 32 →
      pre[kz]? = some (nodeAlloc vz b c bz pz az) → BoxAddr az 32 → kx ≠ kz →
      BoxTarget 32 pre b → (∀ p, b = some p → p.1 ≠ kx ∧ p.1 ≠ kz) →
      Reaches o (CallExit prog gp fp vp
          (((pre.set ko ⟨(ptrBytes kz az).toArray, ao, 8, kd, true, ()⟩).set kx
              (nodeAlloc vx a b (if bz = 0 then 1 else 0) px ax)).set kz
              (nodeAlloc vz (some (kx, ax)) c (if bz = 0 then -1 else 0) pz az)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ko ao).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kz az).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (Rotate.Node_rotate_left ns) 15 k x0 x1 x2 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub n out ko kx kz ao ax az kd hk hslot hr h0 h1 h2 hO ho hX hx hZ hz hxz hB hBn
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hox : ko ≠ kx := fun h => by
    rw [h, hX] at hO
    have := congrArg (·.data.size) (Option.some.inj hO)
    simp [nodeAlloc, nodeBytes, i64Bytes_length, optPtrBytes_length, ptrBytes, hpx] at this
  have hoz : ko ≠ kz := fun h => by
    rw [h, hZ] at hO
    have := congrArg (·.data.size) (Option.some.inj hO)
    simp [nodeAlloc, nodeBytes, i64Bytes_length, optPtrBytes_length, ptrBytes, hpz] at this
  have hro : r ≠ ko := fun h => by rw [h, hO] at hR; simp [ptrBytes] at hR
  have hrx : r ≠ kx := fun h => by rw [h, hX] at hR; simp [nodeAlloc] at hR
  have hrz : r ≠ kz := fun h => by rw [h, hZ] at hR; simp [nodeAlloc] at hR
  obtain ⟨hbz0, hbz1⟩ := I8_iff bz |>.mp hbz
  obtain ⟨hz0, hz1, hz2⟩ := hz
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨ho0, ho1, ho2⟩ := ho
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩ := list_seven hpx
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, rfl⟩ := list_seven hpz
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ := optPtrBytes_eight a
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := optPtrBytes_eight c
  -- the writes in the order `ko`, `kx`, `kz`
  have s1 : ∀ (P : List Allocation) A B, (P.set kx A).set ko B = (P.set ko B).set kx A := fun P A B => List.set_comm _ _ hox.symm
  have s2 : ∀ (P : List Allocation) A B, (P.set kz A).set ko B = (P.set ko B).set kz A := fun P A B => List.set_comm _ _ hoz.symm
  have s3 : ∀ (P : List Allocation) A B, (P.set kz A).set kx B = (P.set kx B).set kz A := fun P A B => List.set_comm _ _ hxz.symm
  clear hbz hpx hpz hslot
  simp only [nodeAlloc, nodeBytes, ha, hc] at *
  minirust_only [Rotate.Node_rotate_left, Rotate.ptr_drop_in_place]
  rcases b with _ | ⟨kb, ab⟩
  · clear hB hBn
    minirust_facts
    simp only [soloMachine, callFrame2, optPtrBytes, ptrBytes, i64Bytes, i64LE, i8Byte, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero] at *
    by_cases h : bz = 0
    · subst h
      simp only [ite_true] at ⊢
      minirust_walk_to []
      (try simp only [s1, s2, s3, List.set_set] at ⊢)
      minirust_return_zst
    · simp only [h, ite_false] at ⊢
      minirust_walk_to []
      (try simp only [s1, s2, s3, List.set_set] at ⊢)
      minirust_return_zst
  · obtain ⟨nbx, nbz⟩ := hBn _ rfl
    obtain ⟨⟨hb0, hb1, hb2⟩, db, kdb, hdb, hBk⟩ := hB
    simp only at nbx nbz hb0 hb1 hb2 hBk
    clear hBn
    minirust_facts
    simp only [soloMachine, callFrame2, optPtrBytes, ptrBytes, i64Bytes, i64LE, i8Byte, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero] at *
    by_cases h : bz = 0
    · subst h
      simp only [ite_true] at ⊢
      minirust_walk_to []
      (try simp only [s1, s2, s3, List.set_set] at ⊢)
      minirust_return_zst
    · simp only [h, ite_false] at ⊢
      minirust_walk_to []
      (try simp only [s1, s2, s3, List.set_set] at ⊢)
      minirust_return_zst

/-! ## A tree in memory, as the adapter's layouts have it -/

end MiniRust.VGTest.SV0001

namespace MiniRust.VGTest.SV0001
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SV0001.rust

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is Rotate

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter Problems.SV0001.problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, Problems.SV0001.problem.sig⟩

/-- The specification's tree node, with `i64` values. -/
abbrev Tree := Problems.SV0001.Node Int

abbrev NT : String := "translation::Node<i64>"
abbrev BN : String := "std::boxed::Box<translation::Node<i64>>"
abbrev ON : String := "std::option::Option<std::boxed::Box<translation::Node<i64>>>"
abbrev i64T : Ty := .Int ⟨.Signed, 8⟩
abbrev i8T : Ty := .Int ⟨.Signed, 1⟩
abbrev ptr : PtrType := boxPtrTy 32 8
abbrev optT : Ty := optPtrTy ptr
/-- `Node<i64> { value, left, right, balance_factor }`. -/
abbrev nodeTy : Ty := .Tuple [(0, i64T), (8, optT), (16, optT), (24, i8T)] (headL 32 8) none

mutual
/-- The layout predicate of a node's 32 bytes. -/
def nodeR : Tree → RepV
  | .mk v l r b => StructV 32 [⟨0, i64T, fun A => Rep.int ⟨.Signed, 8⟩ A v⟩, ⟨8, optT, optR l⟩, ⟨16, optT, optR r⟩,
      ⟨24, i8T, fun A => Rep.int ⟨.Signed, 1⟩ A b.toInt⟩]
/-- The layout predicate of a child's 8 bytes. -/
def optR : Option Tree → RepV
  | none => noneBoxR
  | some n => fun A => Rep.box 32 8 evalR A (nodeR n)
end

mutual
def nodePl : Tree → Pl
  | .mk v l r b => Pl.tup [⟨i64T, fun A => Rep.int ⟨.Signed, 8⟩ A v, Pl.leaf (.int v)⟩, ⟨optT, optR l, optPl l⟩, ⟨optT, optR r, optPl r⟩,
      ⟨i8T, fun A => Rep.int ⟨.Signed, 1⟩ A b.toInt, Pl.leaf (.int b.toInt)⟩]
def optPl : Option Tree → Pl
  | none => (Pl.tup []).variant 0
  | some n => (Pl.tup [⟨.Ptr ptr, fun A => Rep.box 32 8 evalR A (nodeR n), Pl.boxed nodeTy (nodePl n)⟩]).variant 1
end

abbrev fields (v : Int) (l r : Option Tree) (b : Int8) : List FE :=
  [⟨⟨"value", .int .i64, "value", "i64", 0, i64T, fun A => Rep.int ⟨.Signed, 8⟩ A v, .int v⟩, Pl.leaf (.int v)⟩,
   ⟨⟨"left", .option (.box .self), "left", ON, 8, optT, optR l, Problems.SV0001.Node.optToV l⟩, optPl l⟩,
   ⟨⟨"right", .option (.box .self), "right", ON, 16, optT, optR r, Problems.SV0001.Node.optToV r⟩, optPl r⟩,
   ⟨⟨"balance_factor", .int .i8, "balance_factor", "i8", 24, i8T, fun A => Rep.int ⟨.Signed, 1⟩ A b.toInt, .int b.toInt⟩, Pl.leaf (.int b.toInt)⟩]

mutual
/-- Every value of a tree is an `i64`. -/
def Fits : Tree → Prop
  | .mk v l r _ => IntTy.i64.Fits v ∧ OptFits l ∧ OptFits r
def OptFits : Option Tree → Prop
  | none => True
  | some n => Fits n
end

theorem i8_fits (b : Int8) : IntTy.i8.Fits b.toInt := by
  have h1 := b.le_toInt; have h2 := b.toInt_lt
  simp only [IntTy.Fits, IntTy.range]; omega

theorem safe : SafePtr ptr nodeTy.sizeN 8 := safePtr_box 32 8

theorem encs_opt {x : Option Tree} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ 62)
    (h : ∀ t, x = some t → Encs types n o l NT nodeTy (nodeR t) (Problems.SV0001.Node.toV t) (nodePl t)) :
    Encs types 0 o (.option (.box l)) ON optT (optR x) (Problems.SV0001.Node.optToV x) (optPl x) := by
  match x, h with
  | none, _ => exact encs_optionBox_none rfl rfl rfl
  | some t, h =>
    rw [optR, optPl, Problems.SV0001.Node.optToV]
    exact encs_optionBox_some (n := n + 1) (pf := ⟨⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Problems.SV0001.Node.toV t⟩, _⟩) safe (by omega) rfl rfl rfl rfl rfl rfl rfl
      (encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (h t rfl))

mutual
theorem encs_node : ∀ (n : Tree) (o : Ctx), Fits n → Encs types 0 o node NT nodeTy (nodeR n) (Problems.SV0001.Node.toV n) (nodePl n)
  | .mk v l r b, o, h => by
    rw [Fits] at h
    rw [nodeR, nodePl, Problems.SV0001.Node.toV]
    refine encs_record (n := 0) (gs := fields v l r b) (head := headL 32 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact encs_int h.1
    · exact encs_kid l h.2.1
    · exact encs_kid r h.2.2
    · exact encs_int (i8_fits b)
theorem encs_kid : ∀ x : Option Tree, OptFits x → Encs types 0 (some node) (.option (.box .self)) ON optT (optR x) (Problems.SV0001.Node.optToV x) (optPl x)
  | none, _ => encs_opt (n := 0) (by decide) (by simp)
  | some n, h => encs_opt (n := 1) (by decide) fun t ht => by
    cases ht; rw [OptFits] at h; exact encs_self rfl (encs_node n _ h)
end

theorem decs_opt {x : Option Tree} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ depthC types)
    (h : ∀ t, x = some t → Decs types n o l NT nodeTy (nodeR t) (Problems.SV0001.Node.toV t)) :
    Decs types 2 o (.option (.box l)) ON optT (optR x) (Problems.SV0001.Node.optToV x) := by
  match x, h with
  | none, _ => exact (decs_optionBox_none (by decide +kernel) rfl rfl rfl).mono (by decide)
  | some t, h =>
    rw [optR, Problems.SV0001.Node.optToV]
    exact decs_optionBox_some (n := 1) (pf := ⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Problems.SV0001.Node.toV t⟩) safe (by decide +kernel) rfl rfl rfl rfl rfl rfl
      (decs_box (ty := BN) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hn (h t rfl))

mutual
theorem decs_node : ∀ (n : Tree) (o : Ctx), Decs types 3 o node NT nodeTy (nodeR n) (Problems.SV0001.Node.toV n)
  | .mk v l r b, o => by
    rw [nodeR, Problems.SV0001.Node.toV]
    refine decs_record (n := 2) (gs := (fields v l r b).map FE.toFD) (head := headL 32 8) (by decide +kernel) rfl rfl (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide)
    · exact decs_kid l
    · exact decs_kid r
    · exact (decs_int .i8 b.toInt (ty := "i8") (by decide +kernel)).mono (by decide)
theorem decs_kid : ∀ x : Option Tree, Decs types 2 (some node) (.option (.box .self)) ON optT (optR x) (Problems.SV0001.Node.optToV x)
  | none => decs_opt (n := 0) (by decide) (by simp)
  | some n => decs_opt (n := 4) (by decide) fun t ht => by
    cases ht; exact decs_self (by decide +kernel) rfl (decs_node n _)
end

mutual
theorem nodeR_good : ∀ n : Tree, GoodV (nodeR n)
  | .mk v l r b => by
    rw [nodeR]
    refine .struct ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨intRep_good v, optR_good l, optR_good r, intRep_good b.toInt⟩
theorem optR_good : ∀ x : Option Tree, GoodV (optR x)
  | none => by rw [optR]; exact GoodV.noneBox
  | some n => by rw [optR]; exact (nodeR_good n).box
end

/-! ## The bytes of a node -/

theorem encodeInt_i8 {x : Int} (h : I8 x) : encodeInt (P := BasicProvenance) ⟨.Signed, 1⟩ x = .ok [i8Byte x] := by
  have hb : Int.inBounds x Signedness.Signed 1 = true := by
    rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq]; simp only [I8] at h
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, Size.bits, Nat.reduceMul, Int.reducePow,
      Int.reduceDiv, Int.reduceNeg, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  simp only [encodeInt, Endianness.encode, T, x86_64, hb, Bool.not_true, Bool.false_eq_true,
    ite_false, unwrapOr, Size.bits, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    Nat.shiftRight_eq_div_pow]
  simp only [i8Byte, UInt8.ofNat_mod256]
  simp only [Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.div_one, pure_bind]
  rfl

/-- A child's bytes are a pointer or null; the pointer's target is a node of the footprint. -/
theorem optR_ptr {x : Option Tree} {A : List Allocation} {ids : List Nat} {bs : Bytes} (h : optR x A ids bs) :
    ∃ p, bs = optPtrBytes p ∧ BoxTarget 32 A p ∧ (∀ q, p = some q → q.1 ∈ ids) ∧ (x = none → p = none) := by
  cases x with
  | none => rw [optR] at h; exact ⟨none, h.2, trivial, by simp, fun _ => rfl⟩
  | some n =>
    rw [optR] at h
    obtain ⟨k, a, d, ids', rfl, rfl, hk, h1, h2, h3, h4, -⟩ := h
    exact ⟨some (k, a), rfl, ⟨⟨h1, h2, h3⟩, d, _, h4, hk⟩, by rintro q ⟨⟩; exact List.mem_cons_self, by simp⟩

theorem i8_of (b : Int8) : I8 b.toInt := by
  have h1 := b.le_toInt; have h2 := b.toInt_lt; rw [I8_iff]; omega

/-- **The bytes of a node**: its fields' bytes one after the other, then 7 bytes of padding. -/
theorem nodeR_parts {v : Int} {l r : Option Tree} {b : Int8} {A : List Allocation} {ids : List Nat} {bs : Bytes} :
    nodeR (.mk v l r b) A ids bs → ∃ pl pr pad il ir, bs = nodeBytes v pl pr b.toInt pad ∧ pad.length = 7 ∧ I64 v ∧ ids = il ++ ir ∧
      optR l A il (optPtrBytes pl) ∧ optR r A ir (optPtrBytes pr) ∧ BoxTarget 32 A pl ∧ (∀ q, pl = some q → q.1 ∈ il) ∧ (r = none → pr = none) := by
  have hb8 := i8_of b
  rw [nodeR]
  rintro ⟨hlen, i0, i1, rfl, ⟨rfl, h0⟩, il, i2, rfl, h1, ir, i3, rfl, h2, i4, i5, rfl, ⟨rfl, h3⟩, rfl⟩
  have e0 : i64T.sizeN = 8 := rfl
  have e1 : optT.sizeN = 8 := rfl
  have e2 : i8T.sizeN = 1 := rfl
  simp only [e0, e1, e2, List.drop_zero] at h0 h1 h2 h3
  have hv : I64 v := (I64_iff_can_represent v).mpr (decodeInt_of_encode h0 (by decide)).2
  rw [encodeInt_i64 hv] at h0
  rw [encodeInt_i8 hb8] at h3
  obtain ⟨pl, hpl, tl, ml, -⟩ := optR_ptr h1
  obtain ⟨pr, hpr, -, -, nr⟩ := optR_ptr h2
  refine ⟨pl, pr, bs.drop 25, il, ir, ?_, by rw [List.length_drop, hlen], hv, by simp, hpl ▸ h1, hpr ▸ h2, tl, ml, nr⟩
  have split : ∀ n k : Nat, bs.drop n = (bs.drop n).take k ++ bs.drop (n + k) := fun n k => by
    rw [← List.drop_drop, List.take_append_drop]
  have s0 := split 0 8; have s1 := split 8 8; have s2 := split 16 8; have s3 := split 24 1
  simp only [List.drop_zero, Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  rw [← Except.ok.inj h0] at s0; rw [hpl] at s1; rw [hpr] at s2; rw [← Except.ok.inj h3] at s3
  simp only [nodeBytes, List.append_assoc]
  exact s0.trans (congrArg _ (s1.trans (congrArg _ (s2.trans (congrArg _ s3)))))

theorem nodeR_mk {v : Int} {l r : Option Tree} {b : Int8} {A : List Allocation} {il ir : List Nat} {pl pr : Option (Nat × Int)} {pad : Bytes}
    (hpad : pad.length = 7) (hv : I64 v) (h1 : optR l A il (optPtrBytes pl)) (h2 : optR r A ir (optPtrBytes pr)) :
    nodeR (.mk v l r b) A (il ++ ir) (nodeBytes v pl pr b.toInt pad) := by
  have hb8 := i8_of b
  rw [nodeR]
  have l0 := i64Bytes_length v
  have l1 := optPtrBytes_length pl
  have l2 := optPtrBytes_length pr
  refine ⟨by simp [nodeBytes, l0, l1, l2, hpad], [], il ++ ir, rfl, ⟨rfl, ?_⟩, il, ir, rfl, ?_, ir, [], by simp, ?_, [], [], rfl, ⟨rfl, ?_⟩, rfl⟩
  · show encodeInt _ v = .ok (((nodeBytes v pl pr b.toInt pad).drop 0).take 8)
    rw [encodeInt_i64 hv]; simp only [nodeBytes, List.append_assoc, List.drop_zero, List.take_left' l0]
  · show optR l A il (((nodeBytes v pl pr b.toInt pad).drop 8).take 8)
    simp only [nodeBytes, List.append_assoc, List.drop_left' l0, List.take_left' l1]; exact h1
  · show optR r A ir (((nodeBytes v pl pr b.toInt pad).drop 16).take 8)
    rw [show nodeBytes v pl pr b.toInt pad = (i64Bytes v ++ optPtrBytes pl) ++ (optPtrBytes pr ++ ([i8Byte b.toInt] ++ pad)) by simp [nodeBytes],
      List.drop_left' (by simp [l0, l1]), List.take_left' l2]
    exact h2
  · show encodeInt _ _ = .ok (((nodeBytes v pl pr b.toInt pad).drop 24).take 1)
    rw [show nodeBytes v pl pr b.toInt pad = (i64Bytes v ++ optPtrBytes pl ++ optPtrBytes pr) ++ ([i8Byte b.toInt] ++ pad) by simp [nodeBytes],
      List.drop_left' (by simp [l0, l1, l2])]
    exact encodeInt_i8 hb8

/-- The boxes of `rotate_left`'s arguments: a pointer to a node. -/
abbrev boxR (n : Tree) : RepV := fun A => Rep.box 32 8 evalR A (nodeR n)

/-- **A boxed node in memory.** -/
theorem boxR_parts {v : Int} {l r : Option Tree} {b : Int8} {A : List Allocation} {ids : List Nat} {bs : Bytes}
    (h : boxR (.mk v l r b) A ids bs) : ∃ k a pl pr pad il ir, bs = ptrBytes k a ∧ A[k]? = some (nodeAlloc v pl pr b.toInt pad a) ∧ BoxAddr a 32 ∧
      pad.length = 7 ∧ I64 v ∧ ids = k :: (il ++ ir) ∧ optR l A il (optPtrBytes pl) ∧ optR r A ir (optPtrBytes pr) ∧
      BoxTarget 32 A pl ∧ (∀ q, pl = some q → q.1 ∈ il) ∧ (r = none → pr = none) := by
  obtain ⟨k, a, d, ids', rfl, rfl, hk, h1, h2, h3, h4, hr⟩ := h
  obtain ⟨pl, pr, pad, il, ir, rfl, hp, hv, rfl, h'⟩ := nodeR_parts hr
  exact ⟨k, a, pl, pr, pad, il, ir, rfl, hk, ⟨h1, h2, h3⟩, hp, hv, rfl, h'⟩

theorem boxR_mk {v : Int} {l r : Option Tree} {b : Int8} {A : List Allocation} {il ir : List Nat} {k : Nat} {a : Int} {pl pr : Option (Nat × Int)} {pad : Bytes}
    (hk : A[k]? = some (nodeAlloc v pl pr b.toInt pad a)) (ha : BoxAddr a 32) (hp : pad.length = 7) (hv : I64 v)
    (hl : optR l A il (optPtrBytes pl)) (hr : optR r A ir (optPtrBytes pr)) : boxR (.mk v l r b) A (k :: (il ++ ir)) (ptrBytes k a) := by
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨k, a, _, _, rfl, rfl, hk, h1, h2, h3, by simp [nodeBytes, i64Bytes_length, optPtrBytes_length, hp], nodeR_mk hp hv hl hr⟩

/-! ## The entry function -/

/-- `Box<Node<i64>>`, as `root: &mut Box<Node<i64>>` points to it. -/
abbrev ptB : PointeeInfo := { layout := .Sized 8 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev boxT : Ty := .Ptr ptr
abbrev tyB : Ty := .Ptr (.Ref .Mutable ptB)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, tyB), (⟨2⟩, boxT)]
theorem safeB : SafePtr (.Ref .Mutable ptB) 8 8 := safePtr_ref rfl rfl
theorem sizeAlign_box : sizeAlign boxT = .ok (boxT.sizeN, 8) := rfl

abbrev fe : Function := Rotate.Node_rotate_left program.Rotate_names

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry fe unit_type lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

abbrev toV (n : Tree) : VG.Val := Problems.SV0001.Node.toV n
abbrev pl (n : Tree) : Pl := Pl.boxed nodeTy (nodePl n)

theorem encs_boxed (n : Tree) (h : Fits n) : Encs types 1 none (.box node) BN boxT (boxR n) (toV n) (pl n) :=
  encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (encs_node n none h)

theorem decs_boxed (n : Tree) : Decs types 1 none (.box node) BN boxT (boxR n) (toV n) :=
  decs_box (ty := BN) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl (n := 3) (by decide) (decs_node n none)

/-- The arguments as the adapter places them: `&mut x`, and `z` moved in. -/
abbrev es (x z : Tree) (hx : Fits x) (hz : Fits z) : List SliceSpec :=
  [.obj (refArg types 1 (.box node) BN boxT true (toV x) (pl x) (good_ref safeB sizeAlign_box (by decide +kernel) (encs_boxed x hx).good)),
   .obj (valueArg (toV z) (pl z) (encs_boxed z hz).good)]

theorem setup {x z : Tree} (hx : Fits x) (hz : Fits z) : SharedSetup impl (x, z) (es x z hx hz) fe unit_type lts { ty := unit_type } (.finalOf 0) := by
  refine EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin safeB)) (.cons (ownedArg_localOk (sizeAlign_thin safe)) .nil), ?_, ?_, rfl, rfl, rfl⟩
  · intro k p v e t hp hv he ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (encs_boxed x hx)
    | 1 =>
      cases hp; cases hv; cases he; cases ht
      exact valueArg_matches rfl rfl (by decide) (encs_boxed z hz)
    | k + 2 => simp [es] at he
  · simp only [es, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ownedArg_fits, ownedArg_fits⟩
  · exact (Nat.zero_le _ : 0 ≤ _)

/-- What the call leaves: the first argument's cell holds the box of `m`. -/
def Post (m : Tree) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (A : List Allocation) (a : Int) (k : Nat) (bs : Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ boxR m A ids bs ∧ ∀ al ∈ junk, al.live = false

/-- `Impl.Total` from the entry function's summary: the result is the first argument's final value. -/
theorem total {x z m : Tree} (hx : Fits x) (hz : Fits z) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program fe unit_type lts (sliceImage (es x z hx hz)) (Post m)) (hok : ok (toV m) [toV m, toV z]) : impl.Total (x, z) ok := by
  refine total_of_summary_delivered impl (x, z) ok (setup hx hz) (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl (hsum.mono ?_)
  rintro ps v cells nj junk ⟨rfl, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj⟩
  have hty : (toV m).hasTy .unit Problems.SV0001.problem.sig.ret = true := VG.Abstract.toVal_hasTy (α := Tree) m
  refine ⟨rfl, fun _ => toV m, ⟨Nat.zero_lt_succ _, hty⟩, ArgsOk.of_dead (fids := fun _ => ids) ?_ hj _, hok⟩
  refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h Bool.false_ne_true, trivial⟩
  · exact refArg_final (decs_boxed m) sizeAlign_box (Left.of_rep hA hp hc ha hnd hids (nodeR_good m).box hrep)
  · intro q hq
    cases hq
    exact hty

end MiniRust.VGTest.SV0001

namespace MiniRust.VGTest.SV0001
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SV0001.rust

/-- The rotated tree. -/
def rot (vx vz : Int) (a b c : Option Tree) (bz : Int8) : Tree :=
  .mk vz (some (.mk vx a b (if bz = 0 then 1 else 0))) c (if bz = 0 then -1 else 0)

/-! ### The arguments on the entry machine -/

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

section
variable {es : List SliceSpec} {n₀ : Nat} {addrs : List Int} {A : List Allocation} {j : Nat} {τ : Ty} {r : RepV} {v : VG.Val} {p : Pl}
  {cell : Nat → Option Nat} {bytes : Nat} {obs : Bool} {Final : After → Nat → VG.Val → List Nat → Prop}

/-- `owned_placed`, with the argument's first cell, `specN es j`. -/
theorem owned_at {h : p.Good τ r} (hP : CellsPlaced (specSS es 0) n₀ addrs A) (hj : es[j]? = some (.obj (ownedArg v p h cell bytes obs Final))) :
    ∃ (w : Val BasicMemory) (bs : Bytes) (ids : List Nat), ((sliceImage es).args (cellPtrs n₀ addrs))[argIdx es j]? = some w ∧
      τ.encode w = .ok bs ∧ r A ids bs ∧ InR ids (n₀ + specN es j) p.size := by
  obtain ⟨S, W, hN, hH⟩ := sliceImage_argN es j _ hj (cellPtrs n₀ addrs)
  obtain ⟨bs, h1, h2, -, h4⟩ := h.placed _ _ hH n₀ addrs hP.addrsOk
  obtain ⟨ids, hr, hi⟩ := h4 A hP.here
  exact ⟨_, bs, ids, hN.trans (congrArg some ((h.plain _).val _ S W)), h1, hr, hi⟩

/-- `celled_placed`, with the argument's first cell, `specN es j`. -/
theorem celled_at {kind : AllocationKind} {f : Nat → PV} {ρ : Ty} {r' : RepV} {al : Nat} {h : (Pl.celled kind τ p f).Good ρ r'}
    (hg : p.Good τ r) (hsa : sizeAlign τ = .ok (τ.sizeN, al)) (hP : CellsPlaced (specSS es 0) n₀ addrs A)
    (hj : es[j]? = some (.obj (ownedArg v (Pl.celled kind τ p f) h cell bytes obs Final))) :
    ∃ (a : Int) (bs : Bytes) (ids : List Nat),
      ((sliceImage es).args (cellPtrs n₀ addrs))[argIdx es j]? = some ((f (specN es j)).toValue (cellPtrs n₀ addrs) [] []) ∧
      (cellPtrs n₀ addrs).getD (specN es j) default = ⟨a, some (⟨n₀ + specN es j⟩, ())⟩ ∧ 0 < a ∧ a % al = 0 ∧ a + τ.sizeN < 18446744073709551616 ∧
      A[n₀ + specN es j]? = some ⟨bs.toArray, a, al, kind, true, ()⟩ ∧ r A ids bs ∧ InR ids (n₀ + specN es j + 1) p.size := by
  obtain ⟨S, W, hN, hH⟩ := sliceImage_argN es j _ hj (cellPtrs n₀ addrs)
  obtain ⟨h1, h2⟩ := celled_holds (ss₀ := specSS es 0) (N := specN es j) (kind := kind) (τ := τ) (p := p) (f := f) hH
  obtain ⟨a, bs, hpt, h0, hal, hlt, hbl, -, hA⟩ := cell_facts (f := fun ps => (p.pv (specN es j + 1)).toValue ps [] []) hP.addrsOk h1 hsa
    (hg.placed _ _ h2 n₀ addrs hP.addrsOk)
  obtain ⟨g1, ids, g2, g3⟩ := hA A hP.here
  exact ⟨a, bs, ids, hN.trans (congrArg some ((h.plain _).val _ S W)), hpt, h0, hal, hlt, g1, g2, g3⟩
end

theorem encode_unit : unit_type.encode (P := BasicProvenance) (.Tuple []) = .ok [] := by
  simp [unit_type, Ty.encode]; rfl

/-- The factor as the program stores it. -/
theorem toInt_ite (b x y : Int8) : (if b.toInt = 0 then x.toInt else y.toInt) = (if b = 0 then x else y).toInt := by
  have : b.toInt = 0 ↔ b = 0 := ⟨fun h => Int8.toInt_inj.mp h, fun h => by rw [h]; rfl⟩
  by_cases h : b = 0 <;> simp [h, this]

/-- **The entry function on the arguments' image**: the first argument's cell then holds the rotated tree. -/
theorem rotate_entry {vx vz : Int} {a b c : Option Tree} {bx bz : Int8} (hx : Fits (.mk vx a none bx)) (hz : Fits (.mk vz b c bz)) :
    EntrySummaryH program fe unit_type lts (sliceImage (es (.mk vx a none bx) (.mk vz b c bz) hx hz)) (Post (rot vx vz a b c bz)) := by
  have hS := setup hx hz
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out ch addrs raddr x0 xs nb ub A hfn _ hcells hA hAl hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have hP := cells_placed hS.shares hS.fits (Nat.zero_le _) program gp fp vp cf fe pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage (es (.mk vx a none bx) (.mk vz b c bz) hx hz)).cells.length := hcells.length_eq.symm
  obtain ⟨ao, bs0, ids0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := celled_at (j := 0) (encs_boxed _ hx).good sizeAlign_box hP rfl
  obtain ⟨w, bs1, ids1, k1, k2, k3, k4⟩ := owned_at (j := 1) hP rfl
  obtain ⟨kx, ax, pa, pn, px, ia, i0, rfl, hX, haX, hpx, hvx, rfl, ra, -, ta, ma, hn⟩ := boxR_parts g7
  obtain rfl := hn rfl
  obtain ⟨kz, az, pb, pc, pz, ib, ic, rfl, hZ, haZ, hpz, hvz, rfl, rb, rc, tb, mb, -⟩ := boxR_parts k3
  have hN0 : specN (es (.mk vx a none bx) (.mk vz b c bz) hx hz) 0 = 0 := rfl
  have hN1 : specN (es (.mk vx a none bx) (.mk vz b c bz) hx hz) 1 = (pl (.mk vx a none bx)).size + 1 := by
    show 1 + (pl _).size + 0 = _
    omega
  rw [hN0] at g1 g2 g6 g8
  rw [hN1] at k4
  simp only [Nat.add_zero] at g2 g6 g8
  have hargs : (sliceImage (es (.mk vx a none bx) (.mk vz b c bz) hx hz)).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩, w] := by
    obtain ⟨v0, v1, hv⟩ : ∃ v0 v1, (sliceImage (es (.mk vx a none bx) (.mk vz b c bz) hx hz)).args (cellPtrs pre.length addrs) = [v0, v1] := ⟨_, _, rfl⟩
    rw [hv] at g1 k1 ⊢
    have e0 : v0 = _ := Option.some.inj g1
    have e1 : v1 = _ := Option.some.inj k1
    rw [e0, e1]
    simp only [PV.toValue, thinAt_zero, g2]
  rw [hargs]
  have r0 : ∀ i ∈ kx :: (ia ++ i0), pre.length + 1 ≤ i ∧ i < pre.length + 1 + (pl (.mk vx a none bx)).size := fun i hi => g8.2 i hi
  have r1 : ∀ i ∈ kz :: (ib ++ ic), pre.length + 1 + (pl (.mk vx a none bx)).size ≤ i := fun i hi => by have := (k4.2 i hi).1; omega
  have n0 := List.nodup_cons.mp g8.1
  have n1 := List.nodup_cons.mp k4.1
  generalize (pl (.mk vx a none bx)).size = sx at r0 r1
  have rkx := r0 kx List.mem_cons_self
  have rkz := r1 kz List.mem_cons_self
  have ria : ∀ i ∈ ia, i ≠ kx ∧ i ≠ kz ∧ i ≠ pre.length := fun i hi => by
    have := r0 i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
    exact ⟨fun h => n0.1 (h ▸ List.mem_append_left _ hi), by omega, by omega⟩
  have rib : ∀ i ∈ ib ++ ic, i ≠ kx ∧ i ≠ kz ∧ i ≠ pre.length := fun i hi => by
    have := r1 i (List.mem_cons_of_mem _ hi)
    exact ⟨by omega, fun h => n1.1 (h ▸ hi), by omega⟩
  have hbz := i8_of bz
  have hB := program.Rotate_body
  have hsum := rotate_summary o program gp fp vp program.Rotate_names hB (Rotate.ptrs_of_fns hB hfn) vx vz bx.toInt bz.toInt pa pb pc px pz hbz hpx hpz
    (A ++ [⟨#[], raddr, 1, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 x2 acc cf callers nb ub ch out pre.length kx kz ao ax az .Stack
    (by simp) (by simp [RetSlot]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1) (AddrFit.bounds f2)
  have up : ∀ {i : Nat} {al : Allocation}, A[i]? = some al → (A ++ [⟨#[], raddr, 1, .Stack, true, ()⟩])[i]? = some al := fun h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hsum := hsum (up g6) ⟨g4, g3, g5⟩ (up hX) haX (up hZ) haZ (by omega) (tb.append _)
    (fun q hq => ⟨(rib _ (List.mem_append_left _ (mb q hq))).1, (rib _ (List.mem_append_left _ (mb q hq))).2.1⟩)
  have hm : argLocals lts [x1, x2] [.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩, w] =
      [⟨(ptrBytes pre.length ao).toArray, x1, 8, .Stack, true, ()⟩, ⟨(ptrBytes kz az).toArray, x2, 8, .Stack, true, ()⟩] := by
    have e1 : tyB.encode (P := BasicProvenance) (.Ptr ⟨⟨ao, some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length ao) := by
      have h1 : (0 : Int) ≤ ao := by omega
      have h2 : ao < 18446744073709551616 := by omega
      simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, LayoutStrategy.meta_kind, encode_ptr_bytes h1 h2]
    simp only [argLocals, encBytes, e1, k2]; rfl
  rw [hm]
  have lx := (List.getElem?_eq_some_iff.mp hX).1
  have lz := (List.getElem?_eq_some_iff.mp hZ).1
  have lo := (List.getElem?_eq_some_iff.mp g6).1
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  have e1 := toInt_ite bz 1 0
  have e2 := toInt_ite bz (-1) 0
  simp only [show (1 : Int8).toInt = 1 from rfl, show (0 : Int8).toInt = 0 from rfl, show (-1 : Int8).toInt = -1 from rfl] at e1 e2
  rw [e1, e2]
  -- the allocations after the call
  obtain ⟨P, hPd⟩ : ∃ P, P = ((A.set pre.length ⟨(ptrBytes kz az).toArray, ao, 8, .Stack, true, ()⟩).set kx
    (nodeAlloc vx pa pb (if bz = 0 then 1 else 0 : Int8).toInt px ax)).set kz (nodeAlloc vz (some (kx, ax)) pc (if bz = 0 then -1 else 0 : Int8).toInt pz az) := ⟨_, rfl⟩
  have hPl : P.length = A.length := by rw [hPd]; simp
  rintro m ⟨junk, acc', c', hj, rfl⟩
  rw [List.set_append_left _ _ lo, List.set_append_left _ _ (by simpa using lx), List.set_append_left _ _ (by simpa using lz), ← hPd]
  have hset : (P ++ [(⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)]).set A.length ⟨#[], raddr, 1, .Stack, true, ()⟩ = P ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] := by
    rw [← hPl, List.set_append_right _ _ (Nat.le_refl _)]; simp
  rw [hset]
  have pO : P[pre.length]? = some ⟨(ptrBytes kz az).toArray, ao, 8, .Stack, true, ()⟩ := by
    rw [hPd, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self lo]
  have pX : P[kx]? = some (nodeAlloc vx pa pb (if bz = 0 then 1 else 0 : Int8).toInt px ax) := by
    rw [hPd, List.getElem?_set_ne (by omega), List.getElem?_set_self (by simpa using lx)]
  have pZ : P[kz]? = some (nodeAlloc vz (some (kx, ax)) pc (if bz = 0 then -1 else 0 : Int8).toInt pz az) := by
    rw [hPd, List.getElem?_set_self (by simpa using lz)]
  have pN : ∀ i, i ≠ kx ∧ i ≠ kz ∧ i ≠ pre.length → P[i]? = A[i]? := fun i ⟨h1, h2, h3⟩ => by
    rw [hPd, List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h3)]
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  have c0 := cellP pre.length (Nat.le_refl _) (by omega)
  simp only [Nat.sub_self] at c0
  have hao : addrs[0]'(by omega) = ao := by
    rw [List.getD_eq_getElem?_getD, c0] at g2
    simpa using g2
  have hIn : (After.mk (cellPtrs pre.length addrs) (P.drop pre.length) (A.length + 1) junk).In (P ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ junk) := by
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  have hlt : ∀ i ∈ kz :: ((kx :: (ia ++ ib)) ++ ic), pre.length + 1 ≤ i ∧ i < A.length := by
    have la := (optR_good a).bound _ _ _ ra
    have lb := (optR_good b).bound _ _ _ rb
    have lc := (optR_good c).bound _ _ _ rc
    intro i hi
    simp only [List.mem_cons, List.mem_append, List.cons_append] at hi
    rcases hi with rfl | rfl | (hi | hi) | hi
    · omega
    · omega
    · exact ⟨(r0 i (by simp [hi])).1, la i hi⟩
    · exact ⟨by have := r1 i (by simp [hi]); omega, lb i hi⟩
    · exact ⟨by have := r1 i (by simp [hi]); omega, lc i hi⟩
  refine ⟨.Tuple [], [], P, junk, acc', out, c', hPl, fun i hi => pN i (by omega), ⟨rfl, _, ao, pre.length, ptrBytes kz az, kz :: ((kx :: (ia ++ ib)) ++ ic), hIn, ?_, g4, ?_,
    ?_, ?_, ?_, fun a ha => (hj a ha).1⟩, encode_unit, ?_⟩
  · rw [c0, hao]
  · rw [List.getElem?_drop, Nat.add_zero]; exact pO
  · have d0 := List.nodup_append.mp n0.2
    have d1 := List.nodup_append.mp n1.2
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or]
    refine ⟨⟨by omega, ⟨fun h => (ria _ h).2.1 rfl, fun h => n1.1 (List.mem_append_left _ h)⟩, fun h => n1.1 (List.mem_append_right _ h)⟩,
      ⟨⟨fun h => (ria _ h).1 rfl, fun h => (rib _ (List.mem_append_left _ h)).1 rfl⟩, fun h => (rib _ (List.mem_append_right _ h)).1 rfl⟩, ?_⟩
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨d0.1, d1.1, ?_⟩, d1.2.1, ?_⟩
    · intro i hi j hj h
      have := (r0 i (by simp [hi])).2; have := r1 j (by simp [hj]); omega
    · intro i hi j hj h
      rcases List.mem_append.mp hi with hi | hi
      · have := (r0 i (by simp [hi])).2; have := r1 j (by simp [hj]); omega
      · exact d1.2.2 i hi j hj h
  · intro i hi
    obtain ⟨h1, h2⟩ := hlt i hi
    exact .inl ⟨i - pre.length, _, by simp only [List.length_drop]; omega, cellP i (by omega) h2⟩
  · refine (nodeR_good _).box.local_ P _ _ _ (fun i hi => ?_) ?_
    · rw [List.append_assoc, List.getElem?_append_left (by have := (hlt i hi).2; omega)]
    · have qa : optR a P ia (optPtrBytes pa) := (optR_good a).local_ _ _ _ _ (fun i hi => pN i (ria i hi)) ra
      have qb : optR b P ib (optPtrBytes pb) := (optR_good b).local_ _ _ _ _ (fun i hi => pN i (rib i (List.mem_append_left _ hi))) rb
      have qc : optR c P ic (optPtrBytes pc) := (optR_good c).local_ _ _ _ _ (fun i hi => pN i (rib i (List.mem_append_right _ hi))) rc
      refine boxR_mk pZ haZ hpz hvz ?_ qc
      show optR (some _) P _ (ptrBytes kx ax)
      rw [optR]
      exact boxR_mk pX haX hpx hvx qa qb
  · rw [List.append_assoc]; rfl

end MiniRust.VGTest.SV0001

/-! ## The specification -/

namespace MiniRust.VGTest.SV0001
open Problems.SV0001

theorem forall_mk {T : Type} (p : Node T → Prop) (v : T) (l r : Option (Node T)) (b : Int8) :
    Node.forall p (.mk v l r b) ↔ p (.mk v l r b) ∧ Subtree.forall p l ∧ Subtree.forall p r := by
  rw [Node.forall]; exact Iff.rfl

theorem sub_inv (s : Option Tree) : Subtree.inv s ↔ Subtree.forall Node.invAux s := by
  cases s <;> simp [Subtree.inv, Node.inv]

theorem rot_ok {vx vz : Int} {a b c : Option Tree} {bx bz : Int8} (h : pre (.mk vx a none bx) (.mk vz b c bz)) :
    post (.mk vx a none bx) (.mk vz b c bz) (rot vx vz a b c bz) := by
  obtain ⟨ha, hz, ⟨hb, hl, hr⟩, h2, h0⟩ := h
  rw [Node.inv, forall_mk] at hz
  obtain ⟨⟨⟨zb, zl, zr⟩, z1, z2⟩, ib, ic⟩ := hz
  simp only [Node.balance_factor, Node.balanceFactor, Node.left, Node.right, Node.value, Subtree.height, Node.height, Subtree.v, Node.v,
    Set.mem_union, Set.mem_singleton_iff] at hb hl hr zb zl zr z1 z2
  have hzx : vx < vz := hr vz (.inl (.inl rfl))
  have hbx : ∀ x ∈ Subtree.v b, vx < x := fun x hx => hr x (.inl (.inr hx))
  have e1 : ((if bz = 0 then 1 else 0 : Int8).toInt = Subtree.height b - Subtree.height a) ∧
      ((if bz = 0 then -1 else 0 : Int8).toInt = Subtree.height c - (1 + max (Subtree.height a) (Subtree.height b) : Nat)) := by
    have hz : bz.toInt = 0 ↔ bz = 0 := ⟨fun h => Int8.toInt_inj.mp h, fun h => by rw [h]; rfl⟩
    by_cases h : bz = 0
    · have := hz.mpr h
      simp only [h, ite_true]
      refine ⟨?_, ?_⟩
      · show (1 : Int) = _; omega
      · show (-1 : Int) = _; omega
    · have := mt hz.mp h
      simp only [h, ite_false]
      refine ⟨?_, ?_⟩
      · show (0 : Int) = _; omega
      · show (0 : Int) = _; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Node.inv, rot, forall_mk]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ic⟩
    · simp only [Node.balance_factor, Node.balanceFactor, Node.left, Node.right, Subtree.height, Node.height]
      rw [e1.2]
    · simp only [Node.left, Node.value, Subtree.v, Node.v, Set.mem_union, Set.mem_singleton_iff]
      rintro x ((rfl | hx) | hx)
      · exact hzx
      · exact (hl x hx).trans hzx
      · exact zl x hx
    · exact zr
    · simp only [Node.balanceFactor, Node.left, Node.right, Subtree.height, Node.height]; omega
    · simp only [Node.balanceFactor, Node.left, Node.right, Subtree.height, Node.height]; omega
    · rw [Subtree.forall, forall_mk]
      refine ⟨⟨⟨?_, hl, hbx⟩, ?_, ?_⟩, (sub_inv a).mp ha, ib⟩
      · simp only [Node.balance_factor, Node.balanceFactor, Node.left, Node.right]
        rw [e1.1]
      · simp only [Node.balanceFactor, Node.left, Node.right]; omega
      · simp only [Node.balanceFactor, Node.left, Node.right]; omega
  · ext x
    simp only [rot, Node.v, Subtree.v, Set.mem_union, Set.mem_singleton_iff]
    tauto
  · simp only [rot, Node.height, Subtree.height]; omega

end MiniRust.VGTest.SV0001

/-! ## `Impl.Correct` -/

namespace MiniRust.VGTest.SV0001
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SV0001.rust

theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

theorem admits_int {o : Option Layout} {w : IntTy} {v : Int} (h : Layout.admits { shapes := false } o (.int w) (.int v) = true) : w.Fits v := by
  simp only [Layout.admits] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem admits_fields {l r : Option Tree} {v : Int} {b : Int8}
    (h : Layout.admitsList { shapes := false } (some node) [.int .i64, .option (.box .self), .option (.box .self), .int .i8]
      [.int v, Problems.SV0001.Node.optToV l, Problems.SV0001.Node.optToV r, .int b.toInt] = true) :
    IntTy.i64.Fits v ∧ Layout.admits { shapes := false } (some node) (.option (.box .self)) (Problems.SV0001.Node.optToV l) = true ∧
      Layout.admits { shapes := false } (some node) (.option (.box .self)) (Problems.SV0001.Node.optToV r) = true := by
  rw [Layout.admitsList, Layout.admitsList, Layout.admitsList] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨admits_int h.1, h.2.1, h.2.2.1⟩

mutual
theorem fits_node : ∀ n : Tree, Layout.admits { shapes := false } (some node) .self (toV n) = true → Fits n
  | .mk v l r b, h => by
    rw [toV, Problems.SV0001.Node.toV] at h
    have e : Layout.admits { shapes := false } (some node) .self (.ctor 0 [.int v, Problems.SV0001.Node.optToV l, Problems.SV0001.Node.optToV r, .int b.toInt]) =
      Layout.admitsList { shapes := false } (some node) [.int .i64, .option (.box .self), .option (.box .self), .int .i8]
        [.int v, Problems.SV0001.Node.optToV l, Problems.SV0001.Node.optToV r, .int b.toInt] := by
      simp only [node, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    obtain ⟨h1, h2, h3⟩ := admits_fields h
    rw [Fits]; exact ⟨h1, fits_kid l h2, fits_kid r h3⟩
theorem fits_kid : ∀ x : Option Tree, Layout.admits { shapes := false } (some node) (.option (.box .self)) (Problems.SV0001.Node.optToV x) = true → OptFits x
  | none, _ => by rw [OptFits]; trivial
  | some n, h => by
    rw [Problems.SV0001.Node.optToV, Layout.admits, Layout.admits] at h
    rw [OptFits]; exact fits_node n h
end

theorem fits_root (n : Tree) (h : Layout.admits { shapes := false } none (.box node) (toV n) = true) : Fits n := by
  obtain ⟨v, l, r, b⟩ := n
  have e : Layout.admits { shapes := false } none (.box node) (toV (.mk v l r b)) =
      Layout.admitsList { shapes := false } (some node) [.int .i64, .option (.box .self), .option (.box .self), .int .i8]
        [.int v, Problems.SV0001.Node.optToV l, Problems.SV0001.Node.optToV r, .int b.toInt] := by
    simp only [toV, Problems.SV0001.Node.toV, node, Layout.admits, List.map_cons, List.map_nil]
  rw [e] at h
  obtain ⟨h1, h2, h3⟩ := admits_fields h
  rw [Fits]; exact ⟨h1, fits_kid l h2, fits_kid r h3⟩

/-- **SV-0001**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨x, z⟩ hpre hadm
  have hx : Fits x := fits_root x (admits_param impl (x, z) hadm (k := 0) rfl rfl rfl rfl)
  have hz : Fits z := fits_root z (admits_param impl (x, z) hadm (k := 1) rfl rfl rfl rfl)
  have hpre : Problems.SV0001.pre x z := hpre
  obtain ⟨vx, a, rx, bx⟩ := x
  obtain ⟨vz, b, c, bz⟩ := z
  cases rx with
  | some _ => exact hpre.elim
  | none =>
    refine total hx hz _ (rotate_entry hx hz) ⟨rot vx vz a b c bz, (rot vx vz a b c bz, .mk vz b c bz), VG.Abstract.ofVal_toVal _,
      Problems.SV0001.problem.args.ofVals_toVals (rot vx vz a b c bz, .mk vz b c bz), ?_, rot_ok hpre⟩
    intro k p hk _ hobs hdel
    match k with
    | 0 => exact absurd rfl hdel
    | 1 => exact absurd hobs (by decide)
    | k + 2 => simp [Problems.SV0001.problem] at hk

end MiniRust.VGTest.SV0001
#print axioms MiniRust.VGTest.SV0001.correct
