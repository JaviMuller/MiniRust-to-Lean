import SB0023.Tactic

/-!
# SB-0023: `merge`, its code, the statement, and the two cases with an empty forest

`merge` first looks at the ranks of the two first trees, in the buffers of the two `Vec`s: `forest_head` gives their bytes.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Mer from "program.json" fn 8 leaving 4, 12, 13, 15, 16, 18, 19, 20

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`merge ts us`**. -/
abbrev MerTakes (ns : Mer.Names) (ts us : List Tr) : Prop :=
  Takes2At o prog gp fp vp (Mer.translation_merge ns) 48 24 24 24 (forestV ts) (forestV us) (fun bs es => es = [(forestV (merge ts us), bs)])

end

/-- The buffer of a forest that is not empty: the bytes of its first tree up to the rank, then the others `R`. -/
theorem forest_head {X : List Allocation} {r : Nat} {x : Int} {ks ts : List Tr} {b : Bytes} (h : ∃ ids, forestV (.node r x ks :: ts) X ids b) :
    ∃ (kb : Nat) (ab : Int) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : AbstractByte BasicProvenance) (R d : Bytes),
      d = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: y9 :: y10 :: y11 :: y12 :: y13 :: y14 :: y15 :: y16 :: y17 :: y18 :: y19 :: y20 :: y21 :: y22 :: y23 :: ((u64Bytes r).toList ++ R) ∧ VecAt 40 X b kb ab d (ts.length + 1) ∧ X[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ ∧
      8 ≤ R.length ∧ (r : Int) < 18446744073709551616 ∧ ab % 8 = 0 ∧ 0 < ab ∧ ab + 32 + R.length < 18446744073709551616 := by
  obtain ⟨ids, h⟩ := h
  obtain ⟨kb, ab, d, i, h1, h2, h3⟩ := Rep.vec_head h
  obtain ⟨vb, e, h4, h5⟩ := node_bytes ⟨i, h3⟩
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := bytes24 h4
  have e2 : d = d.take 40 ++ d.drop 40 := (List.take_append_drop 40 d).symm
  rw [e] at e2
  have hl : (i64Bytes x).length = 8 := i64Bytes_length x
  have hu : (u64Bytes (r : Int)).toList.length = 8 := by simp [u64Bytes]
  obtain ⟨cap, g1, g2, g3⟩ := id h1
  obtain ⟨-, -, f3, ⟨f4, f5, f6⟩, -⟩ := g3
  refine ⟨kb, ab, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, i64Bytes x ++ d.drop 40, d, ?_, h1, f3, by rw [List.length_append]; omega, h5.1, f4, f5, ?_⟩
  · simpa only [List.cons_append, List.nil_append, List.append_assoc] using e2
  · have := congrArg List.length e2
    simp only [List.length_append, List.length_cons, List.length_nil, hl, hu] at this ⊢
    omega

theorem mer_nil {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Mer.Names} (hb : Mer.Body prog ns) (hp : Mer.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) (ts : List Tr) :
    MerTakes o prog gp fp vp ns ts [] := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [merge_nil]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE1 := hE _ _ _ _ hv
  clear hE hv
  name24 (o.has List.mem_cons_self) with t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  bytes_norm at t1 t2 o hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  replace o := Own.front o (es := [_]) (fs := [])
  own_drop hD 2 at 34 0
  own_run 60
  own_end

theorem nil_mer {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Mer.Names} (hb : Mer.Body prog ns) (hp : Mer.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) (u : Tr) (us : List Tr) :
    MerTakes o prog gp fp vp ns [] (u :: us) := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [nil_merge]
  own_init
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE1 := hE _ _ _ _ hv
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hE2 := hE _ _ _ _ hv
  clear hE hv
  name24 (o.has List.mem_cons_self) with t1
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  bytes_norm at t1 t2 o hE1 hE2 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE2 entering 2
  norm_goal
  bytes_norm at ⊢
  own_drop hD 1 at 36 0
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
