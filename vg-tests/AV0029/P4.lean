import AV0029.State
import AV0029.Tac2
/-! From the head of the outer loop to the head of the inner one. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix
open scoped MiniRust.Rules.SetLookup

theorem outer_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns) (R : Machine BasicMemory → Prop)
    (C : Ctx) (hC : C.Ok) (A : List Allocation) (s s' : Int) (x' : Bool) (d : Bytes) (m : Machine BasicMemory)
    (hm : OInv prog gp fp vp ns C A s false d m) (hs0 : 0 ≤ s)
    (hn : (s < C.cap ∧ s' = s + 1 ∧ x' = false) ∨ (s = C.cap ∧ s' = C.cap ∧ x' = true))
    (hR : ∀ I m', I.Ok C → IInv prog gp fp vp ns C A I s' x' s 0 d m' → R m') :
    Reaches o R (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨M, acc, ch, hB, hr, hD, rfl⟩ := hm
  replace hR := fun I (hI : I.Ok C) M' acc' ch' (h : Same (C.i14 + 1) (oX C) M M') (h1 : Dead C (iDead C I) M') h2 h3 h4 =>
    hR _ _ hI (IInv.enter (prog := prog) (gp := gp) (fp := fp) (vp := vp) (ns := ns) (acc := acc') (ch := ch') (s := s') (x := x') (c := s) hC hB h h1 h2 h3 h4)
  obtain ⟨kw, kv, k, r, i6, kb, i10, i11, i14, aw, av, x0, x1, x2, x3, a9, a15, a20, a21, a31, a32, a37, a38, a53, a54, a55, a58, a59, a60, a4, a6, ab, a10, a11, a14, raddr, n, cap, dW, dV, nb, ub, cf, callers, out⟩ := C
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, haw, hav, h0, h1, h2, h3, h9, h15, h20, h21, h31, h32, h37, h38, h53, h54, h55, h58, h59, h60, h4, h6a, hab0, hab1, hab2, h10a, h11a, h14a⟩ := hC
  obtain ⟨keep, len, dl, lw, lv, s0, s1, s2, s3, s9, s15, s20, s21, s31, s32, s37, s38, s53, s54, s55, s58, s59, s60, s4, s6, b, s10, s11⟩ := hB
  simp only at *
  obtain ⟨_, _, _, _, _, _, _, _, s20⟩ := s20.e8
  obtain ⟨_, _, _, _, _, _, _, _, s31⟩ := s31.e8
  obtain ⟨_, _, _, _, _, _, _, _, s37⟩ := s37.e8
  obtain ⟨_, s38⟩ := s38.e1
  obtain ⟨_, _, _, _, _, _, _, _, s53⟩ := s53.e8
  obtain ⟨_, s54⟩ := s54.e1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s55⟩ := s55.e16
  obtain ⟨_, _, _, _, _, _, _, _, s58⟩ := s58.e8
  obtain ⟨_, s59⟩ := s59.e1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s60⟩ := s60.e16
  simp only [Stk] at *
  replace haw := (⟨haw.1, haw.2.1⟩ : aw % (8 : Nat) = 0 ∧ 0 < aw)
  replace hav := (⟨hav.1, hav.2.1⟩ : av % (8 : Nat) = 0 ∧ 0 < av)
  clear hdW hdV
  have hs1 : s < 288230376151711744 := by omega
  have hrs : (rng s cap false).size = 24 := by simp [rng, u64Bytes]
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, oFrame] at ⊢
  simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at s1 s2 s3 s4
  minirust_walk_to [RangeInclusiveNext.range_next]
  mcall (kNext' o prog gp fp vp ns.RangeInclusiveNext h_RangeInclusiveNext p_RangeInclusiveNext i14 a14 s cap s' x' h14a hs0 (by omega) hn) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to_block 12 0
  refine Reaches.here ?_
  refine hR ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ?_ _ _ _ ?_ ?_ ?_ ?_ ?_
  ·
    constructor
    all_goals simp only
    all_goals first | (clear * - len; omega) | minirust_call_side | fail
  ·
    msame
  ·
    mdead
  ·
    clear * - keep len b hkw hkv h6 hb' h10 h11 h14
    mlook
  ·
    clear * - keep len b hkw hkv h6 hb' h10 h11 h14
    mlook
  ·
    constructor
    all_goals simp only
    all_goals first
      | (clear * - len; simp only [List.length_append, List.length_set, List.length_cons, List.length_nil]; omega)
      | mfind
      | mfindAny
      | fail
end AV0029
