import AV0029.State
import AV0029.Tac2
/-! The exit of the outer loop: the result is read, the table dropped. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix
open scoped MiniRust.Rules.SetLookup

theorem outer_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns) (R : Machine BasicMemory → Prop)
    (C : Ctx) (hC : C.Ok) (A : List Allocation) (s : Int) (xx : Bool) (d : Bytes) (m : Machine BasicMemory)
    (hm : OInv prog gp fp vp ns C A s xx d m) (hs0 : 0 ≤ s) (hs1 : s < C.cap + 2) (hn : xx = true ∨ C.cap < s)
    (hs : SliceNop o prog gp fp vp ns.DropVec.ptr_drop_in_place_103)
    (hr8 : Any A C.r C.raddr 8 8) (hra : LocalAddr C.raddr 8 8) (hrk : C.r < C.k)
    (y : Int) (hy0 : 0 ≤ y) (hy1 : y < 288230376151711744) (hd1 : List.take 8 (List.drop (8 * C.cap).toNat d) = (u64Bytes y).toList)
    (hR : ∀ M' acc ch, (∀ j, j < C.k → j ≠ C.r → M'[j]? = A[j]?) → C.k ≤ M'.length → LiveIn (fun j => j < C.k) 0 M' → M'[C.r]? = some ⟨u64Bytes y, C.raddr, 8, .Stack, true, ()⟩ →
      R (soloMachine prog gp fp vp M' acc ({ C.cf with next_block := C.nb, next_stmt := 0 } :: C.callers) C.out ch)) :
    Reaches o R (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨M, acc, ch, hB, hr, hD, rfl⟩ := hm
  replace hR := fun M' acc ch (h : Same C.k (fun j => j = C.r) M M') =>
    hR M' acc ch (fun j h1 h2 => (h.keep j h1 (by have := hB.len; have := hC.h6; have := hC.hb; have := hC.h10; have := hC.h11; have := hC.h14; omega) h2).trans (hB.keep j h1))
      (by have := h.len; have := hB.len; have := hC.h6; have := hC.hb; have := hC.h10; have := hC.h11; have := hC.h14; omega)
  obtain ⟨_, _, _, _, _, _, _, _, hr8⟩ := hr8.e8
  rw [← hB.keep C.r hrk] at hr8
  obtain ⟨kw, kv, k, r, i6, kb, i10, i11, i14, aw, av, x0, x1, x2, x3, a9, a15, a20, a21, a31, a32, a37, a38, a53, a54, a55, a58, a59, a60, a4, a6, ab, a10, a11, a14, raddr, n, cap, dW, dV, nb, ub, cf, callers, out⟩ := C
  obtain ⟨hn0, hn1, hk0, hk1, hdW, hdV, hkw, hkv, h6, hb', h10, h11, h14, haw, hav, h0, h1, h2, h3, h9, h15, h20, h21, h31, h32, h37, h38, h53, h54, h55, h58, h59, h60, h4, h6a, hab0, hab1, hab2, h10a, h11a, h14a⟩ := hC
  obtain ⟨keep, len, dl, lw, lv, s0, s1, s2, s3, s9, s15, s20, s21, s31, s32, s37, s38, s53, s54, s55, s58, s59, s60, s4, s6, b, s10, s11⟩ := hB
  simp only at *
  obtain ⟨_, _, _, _, _, _, _, _, s20⟩ := s20.e8
  obtain ⟨_, _, _, _, _, _, _, _, s0⟩ := s0.e8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s9⟩ := s9.e16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s11⟩ := s11.e24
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
  have hrs : (rng s cap xx).size = 24 := by simp [rng, u64Bytes]
  have hhs : (hdr kb ab (cap + 1)).size = 24 := by simp [hdr, vecHdr, u64Bytes, ptrBytes]
  have hab3 : LocalAddr ab 8 d.length := ⟨hab0, hab1, by omega⟩
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, oFrame] at ⊢
  simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at s1 s2 s3 s4 hd1
  minirust_walk_to [RangeInclusiveNext.range_next]
  mcall (kNone' o prog gp fp vp ns.RangeInclusiveNext h_RangeInclusiveNext p_RangeInclusiveNext i14 a14 s cap xx h14a hs0 (by omega) (by omega) (by omega) hn) entering 2
  simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [VecIndex.Vec_index]
  mcall (kIndex' o prog gp fp vp ns.VecIndex h_VecIndex p_VecIndex i6 a6 kb ab (cap + 1) cap d dl hk1 hab3 h6a (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_walk_to [DropVec.ptr_drop_in_place]
  mcallz (kDrop o prog gp fp vp ns.DropVec h_DropVec p_DropVec hs i6 a6 kb ab (cap + 1) d dl hk1 hab3 h6a (by omega) (by omega)) entering 2
  simp only [soloMachine] at ⊢
  minirust_run 60 then skip
  refine Reaches.here (hR _ _ _ ?_ ?_ ?_)
  · skip
    clear * - len hrk h6 hb' h10 h11 h14 hr8
    msameD
  · skip
    mlive
  · skip
    clear * - len hrk h6 hb' h10 h11 h14 hr8
    mlook
end AV0029
