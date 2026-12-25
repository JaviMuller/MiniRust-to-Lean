import Problems.SB0002.Problem
import Problems.SB0002.Spec
import Problems.SB0002.rust.Impl
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Proof.EntryCall
import VGRustAdapterEntry.OwnedUse
import SB0002.Base

/-! SB-0002: ropes as values of the specification. -/

/-! ## The specification's ropes and the proof's trees -/

namespace MiniRust.VGTest.SB0002
open Problems.SB0002 (Rope)
set_option maxRecDepth 100000

mutual
/-- The tree of a rope. -/
def ofRope : Rope → T
  | .mk l r v w => .node (ofOpt l) (ofOpt r) v w
def ofOpt : Option Rope → T
  | none => .nil
  | some x => ofRope x
end

/-- The rope of a tree. -/
def toOpt : T → Option Rope
  | .nil => none
  | .node l r v w => some (.mk (toOpt l) (toOpt r) v w)

theorem ofOpt_toOpt : ∀ t : T, ofOpt (toOpt t) = t
  | .nil => by rw [toOpt, ofOpt]
  | .node l r v w => by rw [toOpt, ofOpt, ofRope, ofOpt_toOpt l, ofOpt_toOpt r]

theorem ofRope_ne (x : Rope) : ofRope x ≠ .nil := by cases x; rw [ofRope]; exact fun h => nomatch h

mutual
theorem str_ofRope : ∀ x : Rope, (ofRope x).str = x.represents
  | .mk l r v w => by
    have h1 := str_ofOpt l
    have h2 := str_ofOpt r
    rw [ofRope, T.str, h1, h2]
    cases l <;> cases r <;> simp [Rope.represents]
theorem str_ofOpt : ∀ x : Option Rope, (ofOpt x).str = match x with | none => [] | some y => y.represents
  | none => rfl
  | some y => by rw [ofOpt]; exact str_ofRope y
end

mutual
theorem wf_ofRope : ∀ x : Rope, (ofRope x).Wf ↔ x.well_formed
  | .mk l r v w => by
    have h1 := wf_ofOpt l
    have h2 := wf_ofOpt r
    rw [ofRope]
    cases l with
    | none =>
      have e : (T.node (ofOpt none) (ofOpt r) v w).Wf ↔ (0 < v.length → ofOpt r = .nil) ∧ (ofOpt r).Wf ∧ w = v.length := by
        rw [ofOpt]; simp [T.Wf]
      rw [e, h2]
      cases r <;> simp [Rope.well_formed, ofOpt, ofRope_ne]
    | some l =>
      obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, ofRope l = .node a b c d := by cases l; exact ⟨_, _, _, _, by rw [ofRope]⟩
      have hs := str_ofRope l
      rw [ofOpt, e] at h1
      rw [e] at hs
      rw [ofOpt, e]
      have e' : (T.node (.node a b c d) (ofOpt r) v w).Wf ↔ (0 < v.length → False) ∧ (w = 0 → False) ∧ (T.node a b c d).Wf ∧ (ofOpt r).Wf ∧
          w = (T.node a b c d).str.length := by
        generalize hz : ofOpt r = z
        simp only [T.Wf, reduceCtorEq, false_and]
      rw [e', h1, h2, hs]
      cases r <;> simp [Rope.well_formed, Rope.str_len_spec]
theorem wf_ofOpt : ∀ x : Option Rope, (ofOpt x).Wf ↔ match x with | none => True | some y => y.well_formed
  | none => Iff.rfl
  | some y => by rw [ofOpt]; exact wf_ofRope y
end

/-- **`delete` on trees is the specification's.** -/
theorem del_ok {x : Rope} {i n : Nat} (h : Problems.SB0002.delete_precond x i n) :
    ∃ y, ofRope y = (ofRope x).del i n ∧ Problems.SB0002.delete_postcond x i n y h := by
  obtain ⟨h1, h2, h3⟩ := id h
  have hw := (wf_ofRope x).mpr h1
  have hs := str_ofRope x
  rw [Rope.str_len_spec, ← hs] at h2
  obtain ⟨c1, c2⟩ := hw.del h2
  obtain ⟨y, hy⟩ : ∃ y, toOpt ((ofRope x).del i n) = some y := by rw [T.del, T.cat, toOpt]; exact ⟨_, rfl⟩
  have e : ofRope y = (ofRope x).del i n := by
    have := ofOpt_toOpt ((ofRope x).del i n)
    rwa [hy, ofOpt] at this
  rw [← e] at c1 c2
  rw [str_ofRope, hs] at c2
  refine ⟨y, e, (wf_ofRope y).mp c1, ?_, ?_⟩
  · rw [c2, List.drop_zero, Rope.str_len_spec, List.take_length]
  · rw [hs] at h2
    rw [Rope.str_len_spec, Rope.str_len_spec, c2, List.length_append, List.length_take, List.length_drop]; omega

end MiniRust.VGTest.SB0002

/-! ## The layout of a rope, for the adapter -/

namespace MiniRust.VGTest.SB0002
open VG VG.Rust Problems.SB0002 Problems.SB0002.rust
open MiniRust (Rep BasicMemory)
open MiniRust.Entry (sizeAlign SafePtr RepV FV FieldsV StructV GoodV cellPtrs optPtrTy headL boxPtrTy)
set_option maxRecDepth 100000

minirust_types types from "types.json"

abbrev N : String := "translation::Rope"
abbrev BN : String := "std::boxed::Box<translation::Rope>"
abbrev ON : String := "std::option::Option<std::boxed::Box<translation::Rope>>"
abbrev V : String := "std::vec::Vec<u8>"
abbrev ptr : MiniRust.PtrType := boxPtrTy 48 8
abbrev optTy : MiniRust.Ty := optPtrTy ptr
abbrev u64T : MiniRust.Ty := .Int ⟨.Unsigned, 8⟩
abbrev u8T : MiniRust.Ty := .Int ⟨.Unsigned, 1⟩
abbrev vT : MiniRust.Ty := MiniRust.Entry.vecTy

/-- `Rope { value, left, right, weight }`. -/
abbrev nodeTy : MiniRust.Ty := .Tuple [(24, optTy), (32, optTy), (0, vT), (40, u64T)] (headL 48 8) none

example : (types.get? N).map (·.ty) = some nodeTy := rfl
example : (types.get? ON).map (·.ty) = some optTy := rfl

def vt : VecTable types V := vec_table
def ve : VecEnc vt := vec_enc

abbrev u8R : Rep Int := Rep.int ⟨.Unsigned, 1⟩
abbrev vR (v : List Int) : RepV := fun A => Rep.vec 1 1 u8R A v
abbrev wR (w : Nat) : RepV := fun A => Rep.int ⟨.Unsigned, 8⟩ A (w : Int)
abbrev vPl (v : List Int) : Pl := Pl.vec u8T 1 ((EE.of .int u8R (fun i => Pl.leaf (.int i)) v).map (EE.it u8T))

mutual
def nodeR : Rope → RepV
  | .mk l r v w => StructV 48 [⟨24, optTy, kidR l⟩, ⟨32, optTy, kidR r⟩, ⟨0, vT, vR v⟩, ⟨40, u64T, wR w⟩]
def kidR : Option Rope → RepV
  | none => noneBoxR
  | some n => fun A => Rep.box 48 8 MiniRust.Entry.evalR A (nodeR n)
end

mutual
def nodePl : Rope → Pl
  | .mk l r v w => Pl.tup [⟨optTy, kidR l, kidPl l⟩, ⟨optTy, kidR r, kidPl r⟩, ⟨vT, vR v, vPl v⟩, ⟨u64T, wR w, Pl.leaf (.int w)⟩]
def kidPl : Option Rope → Pl
  | none => (Pl.tup []).variant 0
  | some n => (Pl.tup [⟨.Ptr ptr, fun A => Rep.box 48 8 MiniRust.Entry.evalR A (nodeR n), Pl.boxed nodeTy (nodePl n)⟩]).variant 1
end

/-- The fields of a rope. -/
abbrev fields (l r : Option Rope) (v : List Int) (w : Nat) : List FE :=
  [⟨⟨"left", .option (.box .self), "left", ON, 24, optTy, kidR l, Rope.optToV l⟩, kidPl l⟩,
   ⟨⟨"right", .option (.box .self), "right", ON, 32, optTy, kidR r, Rope.optToV r⟩, kidPl r⟩,
   ⟨⟨"value", .vec (.int .u8), "value", V, 0, vT, vR v, .seq (v.map .int)⟩, vPl v⟩,
   ⟨⟨"weight", .int .usize, "weight", "usize", 40, u64T, wR w, .int w⟩, Pl.leaf (.int w)⟩]

mutual
/-- The bytes are `u8`, the weights `usize`, the `Vec`s no longer than an allocation can be. -/
def Fits : Rope → Prop
  | .mk l r v w => OptFits l ∧ OptFits r ∧ ((∀ x ∈ v, IntTy.u8.Fits x) ∧ v.length ≤ I64_MAX) ∧ IntTy.usize.Fits w
def OptFits : Option Rope → Prop
  | none => True
  | some n => Fits n
end

theorem safe : SafePtr ptr nodeTy.sizeN 8 := MiniRust.Entry.safePtr_box 48 8

theorem encs_vecV {v : List Int} {o : Ctx} (h : ∀ x ∈ v, IntTy.u8.Fits x) (hs : v.length ≤ I64_MAX) :
    Encs types 0 o (.vec (.int .u8)) V vT (vR v) (.seq (v.map .int)) (vPl v) :=
  encs_vec_of (n := 0) ve (by decide) rfl rfl rfl (by decide) (by decide) (by show 1 * _ ≤ _; omega) fun i hi => encs_int (h i hi)

theorem decs_vecV (v : List Int) (o : Ctx) : Decs types 1 o (.vec (.int .u8)) V vT (vR v) (.seq (v.map .int)) :=
  decs_vec (n := 1) (ty := V) (r := u8R) vt (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide)
    fun i _ => decs_int .u8 i (ty := "u8") (by decide +kernel)

/-- `Option<Box<Rope>>` from `Rope`. -/
theorem encs_opt {x : Option Rope} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ 62)
    (h : ∀ t, x = some t → Encs types n o l N nodeTy (nodeR t) (Rope.toV t) (nodePl t)) :
    Encs types 0 o (.option (.box l)) ON optTy (kidR x) (Rope.optToV x) (kidPl x) := by
  match x, h with
  | none, _ => exact encs_optionBox_none rfl rfl rfl
  | some t, h =>
    rw [kidR, kidPl, Rope.optToV]
    exact encs_optionBox_some (n := n + 1) (pf := ⟨⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Rope.toV t⟩, _⟩) safe (by omega) rfl rfl rfl rfl rfl rfl rfl
      (encs_box safe rfl (by decide +kernel) rfl rfl rfl rfl (h t rfl))

mutual
theorem encs_node : ∀ (n : Rope) (o : Ctx), Fits n → Encs types 0 o rope N nodeTy (nodeR n) (Rope.toV n) (nodePl n)
  | .mk l r v w, o, h => by
    rw [Fits] at h
    rw [nodeR, nodePl, Rope.toV]
    refine encs_record (n := 0) (gs := fields l r v w) (head := headL 48 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact encs_kid l h.1
    · exact encs_kid r h.2.1
    · exact encs_vecV h.2.2.1.1 h.2.2.1.2
    · exact encs_int h.2.2.2
theorem encs_kid : ∀ x : Option Rope, OptFits x → Encs types 0 (some rope) (.option (.box .self)) ON optTy (kidR x) (Rope.optToV x) (kidPl x)
  | none, _ => encs_opt (n := 0) (by decide) (by simp)
  | some n, h => encs_opt (n := 1) (by decide) fun t ht => by
    cases ht; rw [OptFits] at h; exact encs_self rfl (encs_node n _ h)
end

theorem decs_opt {x : Option Rope} {l : Layout} {o : Ctx} {n : Nat} (hn : n ≤ depthC types)
    (h : ∀ t, x = some t → Decs types n o l N nodeTy (nodeR t) (Rope.toV t)) :
    Decs types 2 o (.option (.box l)) ON optTy (kidR x) (Rope.optToV x) := by
  match x, h with
  | none, _ => exact (decs_optionBox_none (by decide +kernel) rfl rfl rfl).mono (by decide)
  | some t, h =>
    rw [kidR, Rope.optToV]
    exact decs_optionBox_some (n := 1) (pf := ⟨"0", .box l, "0", BN, 0, .Ptr ptr, _, Rope.toV t⟩) safe (by decide +kernel) rfl rfl rfl rfl rfl rfl
      (decs_box (ty := BN) safe rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl hn (h t rfl))

mutual
theorem decs_node : ∀ (n : Rope) (o : Ctx), Decs types 3 o rope N nodeTy (nodeR n) (Rope.toV n)
  | .mk l r v w, o => by
    rw [nodeR, Rope.toV]
    refine decs_record (n := 2) (gs := (fields l r v w).map FE.toFD) (head := headL 48 8) (by decide +kernel) rfl rfl (by shape [fields]) rfl ?_
    intro g hg
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact decs_kid l
    · exact decs_kid r
    · exact (decs_vecV v _).mono (by decide)
    · exact (decs_int .usize w (ty := "usize") (by decide +kernel)).mono (by decide)
theorem decs_kid : ∀ x : Option Rope, Decs types 2 (some rope) (.option (.box .self)) ON optTy (kidR x) (Rope.optToV x)
  | none => decs_opt (n := 0) (by decide) (by simp)
  | some n => decs_opt (n := 4) (by decide) fun t ht => by
    cases ht; exact decs_self (by decide +kernel) rfl (decs_node n _)
end

mutual
theorem nodeR_good : ∀ n : Rope, GoodV (nodeR n)
  | .mk l r v w => by
    rw [nodeR]
    refine .struct ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨kidR_good l, kidR_good r, .of_good (Rep.vec_good (Rep.pure_good _)) v, intRep_good _⟩
theorem kidR_good : ∀ x : Option Rope, GoodV (kidR x)
  | none => by rw [kidR]; exact GoodV.noneBox
  | some n => by rw [kidR]; exact (nodeR_good n).box
end

theorem wR_eq {w : Nat} (h : w < U64_MOD) :
    wR w = fun _ ids bs => ids = [] ∧ bs = (MiniRust.u64Bytes w).toList := by
  funext A ids bs
  have := MiniRust.Entry.encodeInt_u64 (x := (w : Int)) (by omega) (by omega)
  simp only [wR, Rep.int, Rep.pure, this, Except.ok.injEq, eq_iff_iff]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩)

mutual
/-- The adapter's layout and the proof's are the same. -/
theorem nodeR_eq : ∀ n : Rope, (ofRope n).Wf → (ofRope n).str.length < OBJECT_BYTES_SUP → nodeR n = ropeR (ofRope n)
  | .mk l r v w, h, hs => by
    rw [ofRope] at h hs ⊢
    have hO : Ok (.node (ofOpt l) (ofOpt r) v w) := ⟨h, hs⟩
    have hw := hO.weight
    rw [nodeR, ropeR, kidR_eq l hO.left.1 hO.left.2, kidR_eq r hO.right.1 hO.right.2, wR_eq (by omega)]
    rfl
theorem kidR_eq : ∀ x : Option Rope, (ofOpt x).Wf → (ofOpt x).str.length < OBJECT_BYTES_SUP → kidR x = optR (ofOpt x)
  | none, _, _ => rfl
  | some n, h, hs => by
    rw [ofOpt] at h hs ⊢
    rw [kidR, nodeR_eq n h hs]
    obtain ⟨l, r, v, w⟩ := n
    rw [ofRope, optR, ropeR]
end

end MiniRust.VGTest.SB0002
