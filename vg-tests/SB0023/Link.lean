import SB0023.Base

/-!
# SB-0023: `link`

The tree with the smaller root gets the other as its first child.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Link from "program.json" fn 19 leaving 4, 15

/-- **`link`**. -/
theorem link_takes {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Link.Names} (hb : Link.Body prog ns) (hp : Link.Ptrs fp ns)
    (hI : VecInsert0To o prog gp fp vp ns.Vec_insert treeTy 40 trR) (a b : Tr) (ha : Rk a) (hn : a.nodes + b.nodes ≤ NODES) :
    Takes2At o prog gp fp vp (Link.translation_link ns) 11 40 40 40 (treeV a) (treeV b) (fun bs es => es = [(treeV (link a b), bs)]) := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  have o := Own.start hN hH hh
  have hrc : r ∉ c := fun h => by obtain ⟨_, -, -, hR⟩ := hslot.elim; have := hh r h _ hR; cases this
  clear hH hN
  obtain ⟨v1, t1⟩ := tree_typed (o.has (e := (treeV a, b1)) (by simp))
  obtain ⟨v2, t2⟩ := tree_typed (o.has (e := (treeV b, b2)) (by simp))
  obtain ⟨⟨q, hq⟩, ls, bl, st, hf, hI⟩ := hI
  obtain ⟨ra, xa, ts⟩ := a
  obtain ⟨rb, xb, us⟩ := b
  have la := Tr.length_le_nodesL ts
  have lb := Tr.length_le_nodesL us
  simp only [Rk, Tr.rank, Tr.nodes] at ha hn
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, hrl, hR, hR'⟩ := hslot.elim40
  simp only [FnIn, FnAt, Map.get?] at hq hf
  minirust_open hb hp
  obtain ⟨va, rfl, l1, ra1, I1, v3, t3⟩ := own_bytes o List.mem_cons_self
  obtain ⟨vb, rfl, l2, rb1, I2, v4, t4⟩ := own_bytes o (List.mem_cons_of_mem _ List.mem_cons_self)
  have ra0 : (0 : Int) ≤ ra := by omega
  have rb0 : (0 : Int) ≤ rb := by omega
  have ra2 : (ra : Int) + 1 < 18446744073709551616 := by omega
  have hI1 := hI (.node rb xb us) ts (by unfold growCap minCap; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; omega)
  have hI2 := hI (.node ra xa ts) us (by unfold growCap minCap; simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]; omega)
  clear hI ha hn la lb
  by_cases hle : xa ≤ xb
  · -- `b` below `a`
    have hlk : link (.node ra xa ts) (.node rb xb us) = .node (ra + 1) xa (.node rb xb us :: ts) := by rw [link, ite_eq_left hle]
    rw [hlk]
    clear hI2 hlk t4 v4
    replace o := own_kids l1 o
    obtain ⟨hx1, hx1'⟩ := id I1
    obtain ⟨hx2, hx2'⟩ := id I2
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := bytes24 l1
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, rfl⟩ := bytes24 l2
    generalize hRa : (ra : Int) = Ra at *
    have hR1 : PLift (((ra + 1 : Nat) : Int) = Ra + 1) := ⟨by omega⟩
    generalize (rb : Int) = Rb at *
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at t1 t2 t3 o ⊢
    minirust_steps_to_top [MiniRust.fn3]
    own_call o 4
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.ownedL (es := [(forestV ts, _), (treeV (.node rb xb us), _)]) (fs := []) o
    minirust_call_h (hI1 _ _ _ _ q1 q2 q3) entering 4
    obtain ⟨_, w, _, M, acc1, c1, ⟨rfl, rfl⟩, hL, rfl⟩ := hexit
    clear t1 t2 t3
    obtain ⟨X', J, rfl, ⟨_, hS⟩, nJ, o'⟩ := q4 (by omega) (by omega) (by minirust_lookup; rfl) rfl rfl (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 o
    norm_exit at hS
    seg_split hS caller hP
    have hR2 := Remains.slot hP hR rfl
    norm_exit at o'
    norm_goal
    simp only [soloMachine]
    obtain ⟨_, hw⟩ := o'.has List.mem_cons_self
    obtain ⟨v5, t5⟩ := forest_typed ⟨_, hw⟩
    replace o' := own_mk (r := ra + 1) (x := xa) (by have := hR1.down; omega) I1 o'
    obtain ⟨v6, t6⟩ := tree_typed (o'.has List.mem_cons_self)
    rw [hR1.down] at o' t6
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ := bytes24 (forestR_length hw)
    clear hw
    simp only [u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.toList_toArray, List.cons_append, List.nil_append] at t5 t6 o'
    minirust_facts
    minirust_run 60
    at_exit
    own_return_seg o' hR hP
  · -- `a` below `b`
    have hlk : link (.node ra xa ts) (.node rb xb us) = .node (ra + 1) xb (.node ra xa ts :: us) := by rw [link, ite_eq_right hle]
    rw [hlk]
    clear hI1 hlk t3 v3
    replace o := Own.front (es := [(treeV (.node ra xa ts), _)]) (fs := []) o
    simp only [List.append_nil] at o
    replace o := own_kids l2 o
    obtain ⟨hx1, hx1'⟩ := id I1
    obtain ⟨hx2, hx2'⟩ := id I2
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := bytes24 l1
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, rfl⟩ := bytes24 l2
    generalize hRa : (ra : Int) = Ra at *
    have hR1 : PLift (((ra + 1 : Nat) : Int) = Ra + 1) := ⟨by omega⟩
    generalize (rb : Int) = Rb at *
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at t1 t2 t4 o ⊢
    minirust_steps_to_top [MiniRust.fn3]
    own_call o 4
    obtain ⟨_, q1, q2, q3, q4⟩ := Own.ownedL (es := [(forestV us, _), (treeV (.node ra xa ts), _)]) (fs := []) o
    minirust_call_h (hI2 _ _ _ _ q1 q2 q3) entering 4
    obtain ⟨_, w, _, M, acc1, c1, ⟨rfl, rfl⟩, hL, rfl⟩ := hexit
    clear t1 t2 t4
    obtain ⟨X', J, rfl, ⟨_, hS⟩, nJ, o'⟩ := q4 (by omega) (by omega) (by minirust_lookup; rfl) rfl rfl (by minirust_lookup; rfl) rfl rfl hL
    clear hL q1 q2 q3 q4 o
    norm_exit at hS
    seg_split hS caller hP
    have hR2 := Remains.slot hP hR rfl
    norm_exit at o'
    norm_goal
    simp only [soloMachine]
    obtain ⟨_, hw⟩ := o'.has List.mem_cons_self
    obtain ⟨v5, t5⟩ := forest_typed ⟨_, hw⟩
    replace o' := own_mk (r := ra + 1) (x := xb) (by have := hR1.down; omega) I2 o'
    obtain ⟨v6, t6⟩ := tree_typed (o'.has List.mem_cons_self)
    rw [hR1.down] at o' t6
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ := bytes24 (forestR_length hw)
    clear hw
    simp only [u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.toList_toArray, List.cons_append, List.nil_append] at t5 t6 o'
    minirust_facts
    minirust_run 60
    at_exit
    own_return_seg o' hR hP

end MiniRust.VGTest.SB0023
