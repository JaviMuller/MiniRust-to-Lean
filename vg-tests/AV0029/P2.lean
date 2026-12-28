import AV0029.Tac2
/-! One iteration of the inner loop that takes the item. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix
open scoped MiniRust.Rules.SetLookup

/-- A `u64` written at element `c`. -/
theorem wr8 (d : Bytes) (c v : Int) (h0 : 0 ≤ c) (h : 8 * c + 8 ≤ d.length) :
    ((((((((d.set (8 * c).toNat (.Init (UInt8.ofNat (v.toNat % 256)) none)).set ((8 * c).toNat + 1) (.Init (UInt8.ofNat (v.toNat / 256 % 256)) none)).set
      ((8 * c).toNat + 2) (.Init (UInt8.ofNat (v.toNat / 65536 % 256)) none)).set ((8 * c).toNat + 3) (.Init (UInt8.ofNat (v.toNat / 16777216 % 256)) none)).set
      ((8 * c).toNat + 4) (.Init (UInt8.ofNat (v.toNat / U32_MOD % 256)) none)).set ((8 * c).toNat + 5) (.Init (UInt8.ofNat (v.toNat / 1099511627776 % 256)) none)).set
      ((8 * c).toNat + 6) (.Init (UInt8.ofNat (v.toNat / 281474976710656 % 256)) none)).set ((8 * c).toNat + 7) (.Init (UInt8.ofNat (v.toNat / 72057594037927936)) none)) =
      List.take (8 * c).toNat d ++ ((u64Bytes v).toList ++ List.drop (8 * c + 8).toNat d) := by
  rw [List.set8 _ _ _ _ _ _ _ _ _ _ (by omega), List.append_assoc, show (8 * c + 8).toNat = (8 * c).toNat + 8 by omega]; rfl

theorem inner_take (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns) (R : Machine BasicMemory → Prop)
    (C : Ctx) (hC : C.Ok) (A : List Allocation) (I : Inn) (hI : I.Ok C) (s : Int) (xx : Bool) (c j : Int) (d : Bytes) (m : Machine BasicMemory)
    (hm : IInv prog gp fp vp ns C A I s xx c j d m)
    (hc0 : 0 ≤ c) (hc1 : c < C.cap + 1) (hj0 : 0 ≤ j) (hj1 : j < C.n)
    (wl wr : Bytes) (w : Int) (hW : C.dW = wl ++ (u64Bytes w).toList ++ wr) (hwl : (wl.length : Int) = 8 * j) (hw0 : 0 ≤ w) (hwc : w ≤ c)
    (vl vr : Bytes) (v x y : Int) (hV : C.dV = vl ++ (u64Bytes v).toList ++ vr) (hvl : (vl.length : Int) = 8 * j)
    (hv0 : 0 ≤ v) (hv1 : v < 288230376151711744) (hx0 : 0 ≤ x) (hx1 : x < 288230376151711744) (hy0 : 0 ≤ y) (hy1 : y < 288230376151711744)
    (hd1 : List.take 8 (List.drop (8 * c).toNat d) = (u64Bytes x).toList) (hd2 : List.take 8 (List.drop (8 * (c - w)).toNat d) = (u64Bytes y).toList)
    (hR : ∀ m', IInv prog gp fp vp ns C A I s xx c (j + 1) (List.take (8 * c).toNat d ++ ((u64Bytes (max x (y + v))).toList ++ List.drop (8 * c + 8).toNat d)) m' → R m') :
    Reaches o R (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨M, acc, ch, hB, hr, hIM, hD, rfl⟩ := hm
  replace hR := fun M' acc' ch' (h : Same (I.i26 + 1) (iX C I) M M') (h1 : Dead C (iDead C I) M') h0 h2 h3 =>
    hR _ (IInv.next (prog := prog) (gp := gp) (fp := fp) (vp := vp) (ns := ns) (acc := acc') (ch := ch') (d' := _) (j' := j + 1) hC hI hB hr hIM h h1 h0 h2 h3)
  have hdl := hB.dl
  replace hR := fun M' acc' ch' h h1 => hR M' acc' ch' h h1 (by
    simp only [List.length_append, List.length_take, List.length_drop, u64Bytes_toList_length]; omega)
  rw [← wr8 d c _ hc0 (by omega)] at hR
  clear hdl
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
  subst hW
  subst hV
  simp only [Stk] at *
  have hwr : (wl.length : Int) + wr.length + 8 = 8 * n := by
    simp only [List.length_append, u64Bytes_toList_length] at hdW; omega
  replace haw : LocalAddr aw 8 (8 * n).toNat := by
    simp only [List.length_append, u64Bytes_toList_length] at haw
    rw [show (8 * n).toNat = wl.length + 8 + wr.length by omega]; exact haw
  have haw2 : aw + 8 * n < U64_MOD := by have := haw.2.2; omega
  replace haw := (⟨haw.1, haw.2.1⟩ : aw % (8 : Nat) = 0 ∧ 0 < aw)
  obtain ⟨haw0, haw1⟩ := haw
  clear hdW
  have hvr : (vl.length : Int) + vr.length + 8 = 8 * n := by
    simp only [List.length_append, u64Bytes_toList_length] at hdV; omega
  have hav2 : av + 8 * n < U64_MOD := by
    have := hav.2.2; simp only [List.length_append, u64Bytes_toList_length] at this; omega
  replace hav := (⟨hav.1, hav.2.1⟩ : av % (8 : Nat) = 0 ∧ 0 < av)
  obtain ⟨hav0, hav1⟩ := hav
  clear hdV
  have hvd : List.drop (j * 8).toNat vl = [] := List.drop_eq_nil_of_le (by omega)
  have hhs : (hdr kb ab (cap + 1)).size = 24 := by simp [hdr, vecHdr, u64Bytes, ptrBytes]
  have hwd : List.drop (j * 8).toNat wl = [] := List.drop_eq_nil_of_le (by omega)
  minirust_open hb hp
  minirust_facts
  simp only [soloMachine, iFrame] at ⊢
  simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at s1 s2 s3 s4 s22 lw lv hd1 hd2
  minirust_walk_to [RangeNext.range_next]
  minirust_call2 (rangeNext_some_summary o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext j n (by omega) (by omega) (by omega)) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [VecIndex.Vec_index]
  mcallN (kIndex' o prog gp fp vp ns.VecIndex h_VecIndex p_VecIndex i6 a6 kb ab (cap + 1) c d dl hk1 ⟨hab0, hab1, by omega⟩ h6a hc0 hc1) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_walk_to [VecIndex.Vec_index]
  mcallN (kIndex' o prog gp fp vp ns.VecIndex h_VecIndex p_VecIndex i6 a6 kb ab (cap + 1) (c - w) d dl hk1 ⟨hab0, hab1, by omega⟩ h6a (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_walk_to [U64Max.u64_max]
  skip
  minirust_split_allocs 3
  apply Reaches.call
  case hd => minirust_depth_le
  case summary =>
    apply (kMax' o prog gp fp vp ns.U64Max h_U64Max p_U64Max x (y + v) hx0 (by omega) (by omega) (by omega))
    · skip
      mside
    · skip
      mside
    · skip
      mside
    · skip
      refine Any.ret (Any.mk' (look_eq (look_app (look_there (look_there (look_there (look_there (look_app
        (look_there (look_there (look_there (look_there (look_there look_here))))))))))) ?idx) ?sz)
      case idx =>
        simp only [List.length_set] <;> (clear * -; omega)
      case sz => rfl
    · skip
      mside
    · skip
      mside
    · skip
      mside
    · skip
      mside
  intro _ hexit
  unfold CallExit at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  have hnoheap := CallExit.junk_noHeap hjunk
  simp only [soloMachine, u64Bytes] at ⊢
  skip
  minirust_walk_to [VecIndexMut.Vec_index_mut]
  skip
  mcallN (kIndexMut' o prog gp fp vp ns.VecIndexMut h_VecIndexMut p_VecIndexMut i6 a6 kb ab (cap + 1) c d dl hk1 ⟨hab0, hab1, by omega⟩ h6a hc0 hc1) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  skip
  minirust_walk_to_block 12 0
  skip
  refine Reaches.here (hR _ _ _ ?_ ?_ ?_ ?_)
  · skip
    msame
  · skip
    mdead
  all_goals
    clear * - keep len b ilen hkw hkv h6 hb' h10 h11 h14 g16 g17 g19 g22 g23 g26
  · skip
    mlook
  · skip
    mlook
end AV0029
