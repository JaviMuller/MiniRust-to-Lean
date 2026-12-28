import AV0029.State
import AV0029.Tac
/-! The exit of the inner loop, back to the head of the outer one. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix
open scoped MiniRust.Rules.SetLookup

theorem inner_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns) (R : Machine BasicMemory → Prop)
    (C : Ctx) (hC : C.Ok) (A : List Allocation) (I : Inn) (hI : I.Ok C) (s : Int) (xx : Bool) (c j : Int) (d : Bytes) (m : Machine BasicMemory)
    (hm : IInv prog gp fp vp ns C A I s xx c j d m)
    (hc0 : 0 ≤ c) (hc1 : c < C.cap + 1) (hj : j = C.n)
    (hR : ∀ m', OInv prog gp fp vp ns C A s xx d m' → R m') :
    Reaches o R (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨M, acc, ch, hB, hr, hIM, hD, rfl⟩ := hm
  replace hR := fun M' acc' ch' (h : Same I.i16 (iX C I) M M') (h1 : Dead C (oDead C) M') h2 =>
    hR _ (OInv.next (prog := prog) (gp := gp) (fp := fp) (vp := vp) (ns := ns) (acc := acc') (ch := ch') (c := c) (j := j) hC hI hB hr h h1 h2)
  obtain ⟨kw, kv, k, r, i6, kb, i10, i11, i14, aw, av, x0, x1, x2, x3, a9, a15, a20, a21, a31, a32, a37, a38, a53, a54, a55, a58, a59, a60, a4, a6, ab, a10, a11, a14, raddr, n, cap, dW, dV, nb, ub, cf, callers, out⟩ := C
  obtain ⟨i16, i17, i19, i22, i23, i26, a16, a17, a19, a22, a23, a26⟩ := I
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, haw, hav, h0, h1, h2, h3, h9, h15, h20, h21, h31, h32, h37, h38, h53, h54, h55, h58, h59, h60, h4, h6a, hab0, hab1, hab2, h10a, h11a, h14a⟩ := hC
  obtain ⟨g16, g17, g19, g22, g23, g26, g16a, g17a, g19a, g22a, g23a, g26a⟩ := hI
  obtain ⟨keep, len, dl, lw, lv, s0, s1, s2, s3, s9, s15, s20, s21, s31, s32, s37, s38, s53, s54, s55, s58, s59, s60, s4, s6, b, s10, s11⟩ := hB
  obtain ⟨ilen, s16, s17, s19, s22, s23, s26⟩ := hIM
  simp only at *
  obtain ⟨_, _, _, _, _, _, _, _, s31⟩ := s31.e8
  obtain ⟨_, _, _, _, _, _, _, _, s37⟩ := s37.e8
  obtain ⟨_, s38⟩ := s38.e1
  obtain ⟨_, _, _, _, _, _, _, _, s53⟩ := s53.e8
  obtain ⟨_, s54⟩ := s54.e1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s55⟩ := s55.e16
  obtain ⟨_, _, _, _, _, _, _, _, s58⟩ := s58.e8
  obtain ⟨_, s59⟩ := s59.e1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s60⟩ := s60.e16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s17⟩ := s17.e16
  obtain ⟨_, _, _, _, _, _, _, _, s19⟩ := s19.e8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s23⟩ := s23.e16
  simp only [Stk] at *
  replace haw := (⟨haw.1, haw.2.1⟩ : aw % (8 : Nat) = 0 ∧ 0 < aw)
  replace hav := (⟨hav.1, hav.2.1⟩ : av % (8 : Nat) = 0 ∧ 0 < av)
  clear hdW hdV
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, iFrame] at ⊢
  simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at s1 s2 s3 s4 s22
  minirust_walk_to [RangeNext.range_next]
  minirust_call2 (rangeNext_none_summary o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext j n (by omega) (by omega) (by omega)) entering 2
  simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to_block 6 0
  refine Reaches.here (hR _ _ _ ?_ ?_ ?_)
  · msame
  · mdead
  all_goals
    clear * - keep len b ilen hkw hkv h6 hb' h10 h11 h14 g16 g17 g19 g22 g23 g26
  · mlook
end AV0029
