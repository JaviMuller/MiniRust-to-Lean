import MiniRustStd.Drop.Own
import MiniRustStd.Vec.OwnedCalls
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Stage
import MiniRustTools.Types.TypedHeap
import SB0023.Model

/-!
# SB-0023: what the proofs of the program's functions share

Trees and forests as values that a function owns (`Own`): their bytes by name, their types, a tree as its rank, its root and the `Vec` of
its children. `NODES` bounds the nodes of the input, hence every length and rank.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The bound on the nodes of the input: VerificationGym's restriction on its size. -/
notation "NODES" => 140737488355328

/-- A tree and a forest, as owned values. -/
abbrev treeV (t : Tr) : RepV := fun A => trR A t
abbrev forestV (ts : List Tr) : RepV := fun A => forestR A ts

theorem treeV_good (t : Tr) : GoodV (treeV t) := .of_good trR_good t
theorem forestV_good (ts : List Tr) : GoodV (forestV ts) := .of_good forestR_good ts

/-- Trees as elements of a `Vec`. -/
theorem trR_elem : ElemRep treeTy 40 trR := ⟨trR_good, fun _ _ _ _ h => trR_length h, fun A t ids bs h => trR_typed A t ids bs h (trR_length h)⟩

/-- A value without safe pointers has its type in every memory. -/
theorem _root_.MiniRust.TypedBytes.typedH {ty : Ty} {v : Val BasicMemory} {bs : Bytes} (h : TypedBytes ty v bs) : TypedH [] ty v bs := by
  refine ⟨h.decode, h.encode, fun Z _ => ?_, h.abi, h.retag⟩
  simpa only [List.append_nil] using (h.at Z).check []

theorem tree_typed {X : List Allocation} {t : Tr} {bs : Bytes} (h : ∃ ids, treeV t X ids bs) : ∃ v, TypedH [] treeTy v bs := by
  obtain ⟨ids, h⟩ := h
  obtain ⟨v, hv⟩ := trR_elem.typed _ _ _ _ h
  exact ⟨v, hv.typedH⟩

theorem forest_typed {X : List Allocation} {ts : List Tr} {bs : Bytes} (h : ∃ ids, forestV ts X ids bs) : ∃ v, TypedH [] vecTy v bs := by
  obtain ⟨ids, h⟩ := h
  obtain ⟨v, hv⟩ := forestR_typed h
  exact ⟨v, hv.typedH⟩

theorem forest_length {X : List Allocation} {ts : List Tr} {bs : Bytes} (h : ∃ ids, forestV ts X ids bs) : bs.length = 24 := forestR_length h.choose_spec
theorem tree_length {X : List Allocation} {t : Tr} {bs : Bytes} (h : ∃ ids, treeV t X ids bs) : bs.length = 40 := trR_length h.choose_spec

theorem node_bytes {X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {bs : Bytes} (h : ∃ ids, treeV (.node r x ts) X ids bs) :
    ∃ vb : Bytes, bs = vb ++ ((u64Bytes r).toList ++ i64Bytes x) ∧ vb.length = 24 ∧ (r : Int) < 18446744073709551616 ∧ I64 x := by
  obtain ⟨ids, h⟩ := h
  obtain ⟨vb, h1, h2, h3, h4, h5⟩ := trR_node.mp h
  exact ⟨vb, h1, h2, h4, h5⟩

/-- **A tree is its rank, its root and its children**: who owns the tree owns the forest of the children. -/
theorem holds_node {X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {bs : Bytes} {es : List (RepV × Bytes)} {S : List Nat}
    (h : Holds X ((treeV (.node r x ts), bs) :: es) S) : ∃ vb : Bytes, bs = vb ++ ((u64Bytes r).toList ++ i64Bytes x) ∧ vb.length = 24 ∧
      (r : Int) < 18446744073709551616 ∧ I64 x ∧ Holds X ((forestV ts, vb) :: es) S := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  obtain ⟨vb, rfl, h5, h6, h7, h8⟩ := trR_node.mp h3
  exact ⟨vb, rfl, h5, h7, h8, i, j, h1, forestV_good ts, h6, h4⟩

theorem holds_mk {X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {vb : Bytes} {es : List (RepV × Bytes)} {S : List Nat}
    (hr : (r : Int) < 18446744073709551616) (hx : I64 x) (h : Holds X ((forestV ts, vb) :: es) S) :
    Holds X ((treeV (.node r x ts), vb ++ ((u64Bytes r).toList ++ i64Bytes x)) :: es) S := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  exact ⟨i, j, h1, treeV_good _, trR_node.mpr ⟨vb, rfl, forestR_length h3, h3, hr, hx⟩, h4⟩

/-- `holds_node` and `holds_mk` for the values that a function owns. -/
theorem own_kids {c : List Nat} {pre X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {vb : Bytes} {es : List (RepV × Bytes)} (hl : vb.length = 24)
    (h : Own c pre X ((treeV (.node r x ts), vb ++ ((u64Bytes r).toList ++ i64Bytes x)) :: es)) : Own c pre X ((forestV ts, vb) :: es) :=
  h.of_holds fun S hS => by
    obtain ⟨vb', e, l, -, -, h⟩ := holds_node hS
    obtain ⟨rfl, -⟩ := List.append_inj e (hl.trans l.symm)
    exact ⟨S, .refl _, h⟩

theorem own_mk {c : List Nat} {pre X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {vb : Bytes} {es : List (RepV × Bytes)}
    (hr : (r : Int) < 18446744073709551616) (hx : I64 x) (h : Own c pre X ((forestV ts, vb) :: es)) :
    Own c pre X ((treeV (.node r x ts), vb ++ ((u64Bytes r).toList ++ i64Bytes x)) :: es) :=
  h.of_holds fun S hS => ⟨S, .refl _, holds_mk hr hx hS⟩

/-- The bytes of a tree that a function owns. -/
theorem own_bytes {c : List Nat} {pre X : List Allocation} {r : Nat} {x : Int} {ts : List Tr} {bs : Bytes} {es : List (RepV × Bytes)} (h : Own c pre X es)
    (he : (treeV (.node r x ts), bs) ∈ es) : ∃ vb : Bytes, bs = vb ++ ((u64Bytes r).toList ++ i64Bytes x) ∧ vb.length = 24 ∧ (r : Int) < 18446744073709551616 ∧ I64 x ∧
      ∃ v, TypedH [] vecTy v vb := by
  obtain ⟨ids, h⟩ := h.has he
  obtain ⟨vb, h1, h2, h3, h4, h5⟩ := trR_node.mp h
  exact ⟨vb, h1, h2, h4, h5, forest_typed ⟨ids, h3⟩⟩

/-- A return slot of 40 bytes, the bytes named. -/
theorem _root_.MiniRust.RetSlot.elim40 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat} (h : RetSlot pre r addr 40 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19
      b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
        b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
        b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  iterate 40
    obtain _ | ⟨_, bs⟩ := bs
    · simp at hs
    simp only [List.length_cons, Nat.reduceEqDiff] at hs
  obtain rfl := List.length_eq_zero_iff.mp hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, h1, h2⟩

theorem bytes24 {b : Bytes} (h : b.length = 24) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23, b = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  iterate 24
    obtain _ | ⟨_, b⟩ := b
    · simp at h
    simp only [List.length_cons, Nat.reduceEqDiff] at h
  obtain rfl := List.length_eq_zero_iff.mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem bytes40 {b : Bytes} (h : b.length = 40) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39, b = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39] := by
  iterate 40
    obtain _ | ⟨_, b⟩ := b
    · simp at h
    simp only [List.length_cons, Nat.reduceEqDiff] at h
  obtain rfl := List.length_eq_zero_iff.mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

end MiniRust.VGTest.SB0023
