import MiniRustStd.Vec.CloneD
import SB0023.Tactic

/-!
# SB-0023: `get_min_rest`, its code and the statement

It returns a tree and a forest, 64 bytes. It clones the rest of the forest (`ClonesOwned`: the clone as a call that takes nothing).
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Min from "program.json" fn 5 leaving 4, 6, 11, 12, 13, 14, 15, 16

/-- `(Tree, Vec<Tree>)`. -/
abbrev pairTy : Ty := .Tuple [(0, treeTy), (40, vecTy)] ⟨64, 8, none⟩ none

theorem pair_typed {vt vf : Val BasicMemory} {bt bf : Bytes} (h1 : TypedH [] treeTy vt bt) (h2 : TypedH [] vecTy vf bf) (l1 : bt.length = 40)
    (l2 : bf.length = 24) : ∃ v, TypedH [] pairTy v (bt ++ bf) := by
  have hl : (bt ++ bf).length = 64 := by rw [List.length_append]; omega
  refine TypedH.of_at fun Z hZ => ⟨_, TypedAt.tuple (vs := [vt, vf]) hl ?_ ?_⟩
  · refine FieldsAt.cons (h1.at hZ) (n := 40) rfl (by omega) ?_ (FieldsAt.cons (h2.at hZ) (n := 24) rfl (by omega) ?_ trivial)
    · rw [List.drop_zero, List.take_left' l1]
    · rw [List.drop_left' l1, List.take_of_length_le (Nat.le_of_eq l2)]
  · intro i hi hf
    rw [hl] at hi
    exfalso
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false,
      show treeTy.sizeN = 40 from rfl, show vecTy.sizeN = 24 from rfl] at hf
    omega

/-- A return slot of 64 bytes, the bytes named. -/
theorem _root_.MiniRust.RetSlot.elim64 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat} (h : RetSlot pre r addr 64 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  iterate 64
    obtain _ | ⟨_, bs⟩ := bs
    · simp at hs
    simp only [List.length_cons, Nat.reduceEqDiff] at hs
  obtain rfl := List.length_eq_zero_iff.mp hs
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, h1, h2⟩

/-- A tree and a forest in 64 bytes. -/
abbrev pairV (t : Tr) (ts : List Tr) : RepV := MiniRust.Entry.StructV 64 [⟨0, treeTy, treeV t⟩, ⟨40, vecTy, forestV ts⟩]

theorem pairV_good (t : Tr) (ts : List Tr) : GoodV (pairV t ts) := by
  refine .struct fun f hf => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact .of_good trR_good t
  · exact forestV_good ts

theorem own_pair {c : List Nat} {pre X : List Allocation} {t : Tr} {ts : List Tr} {b1 b2 : Bytes} {es : List (RepV × Bytes)}
    (h : Own c pre X ((treeV t, b1) :: (forestV ts, b2) :: es)) : Own c pre X ((pairV t ts, b1 ++ b2) :: es) := by
  have l1 := tree_length (h.has List.mem_cons_self)
  have l2 := forest_length (h.has (List.mem_cons_of_mem _ List.mem_cons_self))
  refine h.of_holds ?_
  rintro S ⟨i, _, rfl, -, h1, j, k, rfl, -, h2, h3⟩
  refine ⟨_, .refl _, i ++ j, k, by simp, pairV_good t ts, ⟨by simp [l1, l2], i, j, rfl, ?_, j, [], by simp, ?_, rfl⟩, h3⟩
  · show treeV t X i (((b1 ++ b2).drop 0).take 40)
    rw [List.drop_zero, List.take_left' l1]; exact h1
  · show forestV ts X j (((b1 ++ b2).drop 40).take 24)
    rw [List.drop_left' l1, List.take_of_length_le (Nat.le_of_eq l2)]; exact h2

theorem own_unpair {c : List Nat} {pre X : List Allocation} {t : Tr} {ts : List Tr} {b : Bytes} {es : List (RepV × Bytes)}
    (h : Own c pre X ((pairV t ts, b) :: es)) : ∃ b1 b2, b = b1 ++ b2 ∧ Own c pre X ((treeV t, b1) :: (forestV ts, b2) :: es) := by
  have hl : b.length = 64 := (h.has List.mem_cons_self).choose_spec.1
  refine ⟨b.take 40, b.drop 40, (List.take_append_drop 40 b).symm, h.of_holds ?_⟩
  rintro S ⟨i, k, rfl, -, ⟨-, i1, i2, rfl, h1, j1, j2, rfl, h2, rfl⟩, h3⟩
  refine ⟨_, .refl _, i1, j1 ++ k, by simp, .of_good trR_good t, ?_, j1, k, rfl, forestV_good ts, ?_, h3⟩
  · have h1 : treeV t X i1 ((b.drop 0).take 40) := h1
    rwa [List.drop_zero] at h1
  · have h2 : forestV ts X j1 ((b.drop 40).take 24) := h2
    rwa [List.take_of_length_le (by rw [List.length_drop]; omega)] at h2

mutual
/-- The allocations of a tree are on the heap. -/
theorem tree_heap : ∀ (t : Tr) (A : List Allocation) (ids : List Nat) (bs : Bytes), trR A t ids bs → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap
  | .node _ _ ts, A, ids, bs, h => by
    obtain ⟨vb, -, -, h, -⟩ := trR_node.mp h
    exact Rep.vec_heap (trees_heap ts) h
theorem trees_heap : ∀ (ts : List Tr), ∀ t ∈ ts, ∀ (A : List Allocation) (ids : List Nat) (bs : Bytes), trR A t ids bs → ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap
  | [], _, ht => by simp at ht
  | t :: ts, u, ht => by
    rcases List.mem_cons.mp ht with e | ht
    · rw [e]; exact tree_heap t
    · exact trees_heap ts u ht
end

theorem forest_heap {A : List Allocation} {ts : List Tr} {ids : List Nat} {bs : Bytes} (h : forestR A ts ids bs) : ∀ i ∈ ids, ∃ a, A[i]? = some a ∧ a.kind = .Heap :=
  Rep.vec_heap (trees_heap ts) h

/-- `Vec::new()`: the empty forest. -/
theorem own_new {c : List Nat} {pre X : List Allocation} {es : List (RepV × Bytes)} (h : Own c pre X es) :
    Own c pre X ((forestV [], vecHdr 0 (vecPtr 8 none) 0) :: es) :=
  h.of_holds fun S hS => ⟨S, .refl _, [], S, rfl, forestV_good _, .inl ⟨rfl, rfl, rfl⟩, hS⟩

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`n` is `Vec::<Tree>::clone`**, called on the forest `ts` in the caller's local `kx`: it takes nothing and returns another copy. -/
def ClonesOwned (n : FnName) (ts : List Tr) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ ls bl st, FnIn prog n (refFn vecTy (sharedRefTy 24 8) ls bl st) ∧
  ∀ (pre : List Allocation) (b : Bytes), (∃ ids, forestV ts pre ids b) →
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (kx : Nat) (ax : Int),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨b.toArray, ax, 8, .Stack, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      Reaches o (CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(forestV ts, bs)]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (refFn vecTy (sharedRefTy 24 8) ls bl st) st k x0 x1 nb ub r raddr :: cf :: callers) out ch)

/-- **`get_min_rest ts`**. -/
abbrev MinTakes (ns : Min.Names) (ts : List Tr) : Prop :=
  Takes1At o prog gp fp vp (Min.translation_get_min_rest ns) 31 64 24 (forestV ts) (fun bs es => es = [(pairV (getMinRest ts).1 (getMinRest ts).2, bs)])
end

theorem ClonesOwned.of {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {n : FnName} {ts : List Tr}
    (h : RefCloneTo o prog gp fp vp n vecTy 24 8 forestR ts) {ls : Map LocalName Ty} {bl : Map BbName BasicBlock} {st : Nat}
    (hf : FnIn prog n (refFn vecTy (sharedRefTy 24 8) ls bl st)) : ClonesOwned o prog gp fp vp n ts := by
  obtain ⟨h1, f, ls', bl', st', e, hn, H⟩ := h
  have e1 : f = refFn vecTy (sharedRefTy 24 8) ls bl st := by
    unfold FnIn at hn hf
    rw [hn] at hf
    exact Option.some.inj hf
  refine ⟨h1, ls, bl, st, hf, ?_⟩
  rintro pre b ⟨ids, hb⟩ k r raddr x0 x1 acc cf callers nb ub ch out kx ax hk hs hr h0 h2 hX hax hne
  have hl := forest_length ⟨_, hb⟩
  have hr' : r ∉ ids := fun hi => by
    obtain ⟨a, g1, g2⟩ := forest_heap hb r hi
    obtain ⟨_, -, -, g⟩ := hs.elim
    rw [g] at g1; cases g1; cases g2
  have h := H pre k r raddr x0 x1 acc cf callers nb ub ch out kx ax 8 .Stack [] b [] ids hk hs hr h0 h2 (by simpa using hX)
    (by simpa using hax.1) ⟨Int.emod_one _, hax.2.1, by simpa [hl] using hax.2.2⟩ hne hb hl hr'
  rw [e1] at e
  obtain ⟨rfl, rfl, rfl⟩ : ls = ls' ∧ bl = bl' ∧ st = st' := by simpa [refFn] using e
  subst e1
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at h
  refine h.mono ?_ fun _ _ h => h
  rintro m ⟨ids', res, g1, g2, g3, g4⟩
  exact CallExitH.owned forestR_good (fun A ids bs h => forest_heap h) hk ⟨ids', res, 24, g1, g2, g3, g4⟩

end MiniRust.VGTest.SB0023
