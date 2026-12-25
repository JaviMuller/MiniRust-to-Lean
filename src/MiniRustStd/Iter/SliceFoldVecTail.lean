import MiniRustStd.Iter.SliceFoldVecMem
import MiniRustStd.Bundles.FoldVec
import MiniRustStd.Iter.SliceFoldLoop
import MiniRustTools.Types.Literals

/-!
# A round of `slice::Iter::fold`'s loop with a `Vec` as accumulator: behind the closure's return

For the last round the return of the fold, for the others the way back to the head of the loop.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The end of the last round of `slice::Iter::fold` with a `Vec` as accumulator: from the closure's return, with the new accumulator `cb` in local 27, to the fold's return. -/
theorem sliceFoldVec_tail_last (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hea : ElemAlign ea) (hes : es ≤ I64_MAX) (hesa : es % ea = 0)
    (P J0 J1 JK D : List Allocation) (ib a0 eb ab cb d28 d29 d30 d31 : Bytes) (hib : ib.length = 16) (ha0 : a0.length = 24) (heb : eb.length = es)
    (hab : ab.length = 24) (hcb : cb.length = 24) (g28 : d28.length = 8) (g29 : d29.length = 32) (g30 : d30.length = 24) (g31 : d31.length = 8)
    (hva : ∃ v, ∀ L, TypedAt L vecV.ty v cb) (i n : Nat) (hne : (i : Int) + 1 = n) (hin : (i : Int) < n) (hn : (n : Int) < TWO_POW_63)
    (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 a27 a28 a29 a30 a31 : Int) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (h27 : LocalAddr a27 8 24) (h28 : LocalAddr a28 8 8) (h29 : LocalAddr a29 8 32) (h30 : LocalAddr a30 8 24) (h31 : LocalAddr a31 8 8)
    (raddr : Int) (r : Nat) (hslot : RetSlot P r raddr 24 8) (hr : LocalAddr raddr 8 24)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 : Nat) (e0 : l0 = P.length) (e1 : l1 = P.length + 1) (e2 : l2 = P.length + 2) (e3 : l3 = P.length + 3) (e4 : l4 = P.length + 4) (e5 : l5 = P.length + 5) (e6 : l6 = P.length + 6) (e7 : l7 = P.length + 7) (e8 : l8 = P.length + 8) (e9 : l9 = P.length + 9) (e10 : l10 = P.length + (J0.length + 10)) (e11 : l11 = P.length + (J0.length + 11)) (e12 : l12 = P.length + (J0.length + 12)) (e13 : l13 = P.length + (J0.length + (J1.length + 3) + 10)) (e14 : l14 = P.length + (J0.length + (J1.length + (JK.length + 1) + 3) + 10)) (e15 : l15 = P.length + (J0.length + (J1.length + (JK.length + 2) + 3) + 10)) (e16 : l16 = P.length + (J0.length + (J1.length + (JK.length + 3) + 3) + 10)) (e17 : l17 = P.length + (J0.length + (J1.length + (JK.length + 4) + 3) + 10)) (e18 : l18 = P.length + (J0.length + (J1.length + (JK.length + 5) + 3) + 10))
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) (acc : List Access) (c : Nat)
    (Q : Machine BasicMemory → Prop)
    (hQ : ∀ (L1 L2 L3 T5 T3 : List Allocation) (acc : List Access) (c : Nat), L1.length = 10 → L2.length = 3 → L3.length = 1 → T5.length = 5 →
      (∀ a ∈ L1, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ L2, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ L3, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T5, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T3, a.live = false ∧ a.kind = .Stack) →
      Q (soloMachine prog gp fp vp (P.set r ⟨cb.toArray, raddr, 8, .Stack, true, ()⟩ ++ (L1 ++ (J0 ++ (L2 ++ (J1 ++ (L3 ++ (JK ++ (T5 ++ (D ++ T3))))))))) acc
        ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ (⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨ib.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨a0.toArray, x2, 8, .Stack, true, ()⟩ :: ⟨eb.toArray, x3, ea, .Stack, true, ()⟩ ::
          ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a44, 1, .Stack, true, ()⟩ ::
          ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ :: (J0 ++ (⟨ab.toArray, a15, 8, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
          (J1 ++ (⟨#[], a25, 1, .Stack, true, ()⟩ :: (JK ++ (⟨cb.toArray, a27, 8, .Stack, true, ()⟩ :: ⟨d28.toArray, a28, 8, .Stack, true, ()⟩ :: ⟨d29.toArray, a29, 8, .Stack, true, ()⟩ ::
          ⟨d30.toArray, a30, 8, .Stack, true, ()⟩ :: ⟨d31.toArray, a31, 8, .Stack, true, ()⟩ :: D)))))))) acc
        ({ func := (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI), locals := [(⟨0⟩, ⟨x0, some (⟨l0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨l1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨l2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨l3⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨l4⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨l5⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨l6⟩, ())⟩), (⟨43⟩, ⟨a43, some (⟨l7⟩, ())⟩), (⟨44⟩, ⟨a44, some (⟨l8⟩, ())⟩), (⟨45⟩, ⟨a45, some (⟨l9⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨l10⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨l11⟩, ())⟩), (⟨17⟩, ⟨a17, some (⟨l12⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨l13⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨l14⟩, ())⟩), (⟨28⟩, ⟨a28, some (⟨l15⟩, ())⟩), (⟨29⟩, ⟨a29, some (⟨l16⟩, ())⟩), (⟨30⟩, ⟨a30, some (⟨l17⟩, ())⟩), (⟨31⟩, ⟨a31, some (⟨l18⟩, ())⟩)],
           stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨16⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  obtain ⟨va, hva⟩ := hva
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  replace hQ : Unit → _ := fun _ => hQ
  minirust_open hb hp
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  subst heb
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour ha0
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ := Bytes.twentyfour hab
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, rfl⟩ := Bytes.twentyfour hcb
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva P
  clear hva
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  dsimp only [vecV, Entry.vecTy] at *
  try simp only [FnIn, FnAt, Map.get?] at *
  simp only [soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc]
  minirust_facts
  minirust_run 24 then
    refine Reaches.here (M := BasicMemory) ?_
    exact hQ () [_, _, _, _, _, _, _, _, _, _] [_, _, _] [_] [_, _, _, _, _] _ _ _ rfl rfl rfl rfl (by minirust_junk_parts) (by minirust_junk_parts) (by minirust_junk_parts) (by minirust_junk_parts) (by minirust_junk_parts)

/-- The end of the other rounds of `slice::Iter::fold` with a `Vec` as accumulator: from the closure's return to the head of the loop. -/
theorem sliceFoldVec_tail_round (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hea : ElemAlign ea) (hes : es ≤ I64_MAX) (hesa : es % ea = 0)
    (P J0 J1 JK D : List Allocation) (ib a0 eb ab cb d28 d29 d30 d31 : Bytes) (hib : ib.length = 16) (ha0 : a0.length = 24) (heb : eb.length = es)
    (hab : ab.length = 24) (hcb : cb.length = 24) (g28 : d28.length = 8) (g29 : d29.length = 32) (g30 : d30.length = 24) (g31 : d31.length = 8)
    (hva : ∃ v, ∀ L, TypedAt L vecV.ty v cb) (i n : Nat) (hne : ¬ ((i : Int) + 1 = n)) (hin : (i : Int) < n) (hn : (n : Int) < TWO_POW_63)
    (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 a27 a28 a29 a30 a31 : Int) (hx0 : LocalAddr x0 8 24) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 24) (hx3 : LocalAddr x3 ea es)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 8 24) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (h27 : LocalAddr a27 8 24) (h28 : LocalAddr a28 8 8) (h29 : LocalAddr a29 8 32) (h30 : LocalAddr a30 8 24) (h31 : LocalAddr a31 8 8)
    (raddr : Int) (r : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 : Nat) (e0 : l0 = P.length) (e1 : l1 = P.length + 1) (e2 : l2 = P.length + 2) (e3 : l3 = P.length + 3) (e4 : l4 = P.length + 4) (e5 : l5 = P.length + 5) (e6 : l6 = P.length + 6) (e7 : l7 = P.length + 7) (e8 : l8 = P.length + 8) (e9 : l9 = P.length + 9) (e10 : l10 = P.length + (J0.length + 10)) (e11 : l11 = P.length + (J0.length + 11)) (e12 : l12 = P.length + (J0.length + 12)) (e13 : l13 = P.length + (J0.length + (J1.length + 3) + 10)) (e14 : l14 = P.length + (J0.length + (J1.length + (JK.length + 1) + 3) + 10)) (e15 : l15 = P.length + (J0.length + (J1.length + (JK.length + 2) + 3) + 10)) (e16 : l16 = P.length + (J0.length + (J1.length + (JK.length + 3) + 3) + 10)) (e17 : l17 = P.length + (J0.length + (J1.length + (JK.length + 4) + 3) + 10)) (e18 : l18 = P.length + (J0.length + (J1.length + (JK.length + 5) + 3) + 10))
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) (acc : List Access) (c : Nat)
    (Q : Machine BasicMemory → Prop)
    (hQ : ∀ (T5 T3 : List Allocation) (acc : List Access) (c : Nat), T5.length = 5 → (∀ a ∈ T5, a.live = false ∧ a.kind = .Stack) → (∀ a ∈ T3, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ (sliceFoldVecLocals ib a0 cb eb ea (i + 1 : Nat) n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 ++ (JK ++ (T5 ++ (D ++ T3))))) acc
          (sliceFoldFrame (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) P.length J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 nb ub r raddr :: cf :: callers) out c)) :
    ReachesF o (callers.length + 2) Q (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (P ++ (⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩ :: ⟨ib.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨a0.toArray, x2, 8, .Stack, true, ()⟩ :: ⟨eb.toArray, x3, ea, .Stack, true, ()⟩ ::
          ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a44, 1, .Stack, true, ()⟩ ::
          ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ :: (J0 ++ (⟨ab.toArray, a15, 8, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
          (J1 ++ (⟨#[], a25, 1, .Stack, true, ()⟩ :: (JK ++ (⟨cb.toArray, a27, 8, .Stack, true, ()⟩ :: ⟨d28.toArray, a28, 8, .Stack, true, ()⟩ :: ⟨d29.toArray, a29, 8, .Stack, true, ()⟩ ::
          ⟨d30.toArray, a30, 8, .Stack, true, ()⟩ :: ⟨d31.toArray, a31, 8, .Stack, true, ()⟩ :: D)))))))) acc
        ({ func := (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI), locals := [(⟨0⟩, ⟨x0, some (⟨l0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨l1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨l2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨l3⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨l4⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨l5⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨l6⟩, ())⟩), (⟨43⟩, ⟨a43, some (⟨l7⟩, ())⟩), (⟨44⟩, ⟨a44, some (⟨l8⟩, ())⟩), (⟨45⟩, ⟨a45, some (⟨l9⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨l10⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨l11⟩, ())⟩), (⟨17⟩, ⟨a17, some (⟨l12⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨l13⟩, ())⟩), (⟨27⟩, ⟨a27, some (⟨l14⟩, ())⟩), (⟨28⟩, ⟨a28, some (⟨l15⟩, ())⟩), (⟨29⟩, ⟨a29, some (⟨l16⟩, ())⟩), (⟨30⟩, ⟨a30, some (⟨l17⟩, ())⟩), (⟨31⟩, ⟨a31, some (⟨l18⟩, ())⟩)],
           stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨16⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  obtain ⟨va, hva⟩ := hva
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  replace hQ : Unit → _ := fun _ => hQ
  minirust_open hb hp
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  subst heb
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour ha0
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ := Bytes.twentyfour hab
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, rfl⟩ := Bytes.twentyfour hcb
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva P
  clear hva

  dsimp only [vecV, Entry.vecTy] at *
  try simp only [FnIn, FnAt, Map.get?] at *
  simp only [soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc]
  minirust_facts
  minirust_steps_to_block 13 0
  simp only [sliceFoldVecLocals, Array.replicate, List.replicate_succ, List.replicate_zero, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, List.append_assoc, Int.natCast_add, Int.natCast_one, Nat.cast_add, Nat.cast_one] at hQ
  exact hQ () [_, _, _, _, _] _ _ _ rfl (by minirust_junk_parts) (by minirust_junk_parts)

end MiniRust.Library
