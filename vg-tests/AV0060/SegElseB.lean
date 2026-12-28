import AV0060.SegElseA
import AV0060.SegDead
import AV0060.SegClean
import AV0060.SegNode
import MiniRustStd.Int.Cmp
import MiniRustStd.Drop.BoxGlue
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

noncomputable def else2 : { R : Prop // R → else1.1 } := by
  refine ⟨?R, fun hRest => ?_⟩
  swap
  seg_enter else1
  have F1 := h_I64Max.i64_max
  obtain ⟨w1, F2⟩ := p_I64Max.i64_max
  simp only [FnIn, FnAt, Map.get?] at F1 F2
  obtain ⟨F2, F3⟩ := F2
  have hrid0 := hrid
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append, not_or, ne_eq] at hnd hrid
  obtain ⟨⟨n1, n2, n3⟩, n4, ⟨n5, n6⟩, n7⟩ := hnd
  obtain ⟨m1, m2, m3, m4⟩ := hrid
  have hQR := (hQ' r m4).trans hR
  have hrq : r < Q.length := by omega
  have hQR' := fun hh : r < Q.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hQR)
  have hQl := (hQ' kl n3).trans hkl
  have hlq : kl < Q.length := by omega
  have hQl' := fun hh : kl < Q.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hQl)
  have hQr := (hQ' kr n5).trans hkr
  have hrq2 : kr < Q.length := by omega
  have hQr' := fun hh : kr < Q.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hQr)
  have hU := ST.repN_congr (fun j hj => hQ' j (fun h => n7 j hj j (.inr h) rfl)) hrl
  have hUl := ST.repN_len hU
  have hbS := ST.repN_len hrr
  obtain ⟨oU, oU', hUb, hTU⟩ := ST.repN_typed htl hU
  have TU := hTU Q (fun _ _ => rfl)
  have hftS := ST.mod_fits (i := i) ⟨gx, gx'⟩ htr
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hrp hin1 hjk1
  obtain ⟨oS, oS', hSb, hTS⟩ := typed_mid hftS hrp hin1
  have hSl := ST.repN_len (hrp (List.replicate 56 ⟨#[], 0, 1, .Stack, false, ()⟩) (List.length_replicate ..))
  have hSv : bs1.take 8 = i64Bytes (ST.mod i x r').v := by rw [hSb]; rfl
  have hUv : dl.take 8 = i64Bytes (l).v := by rw [hUb]; rfl
  obtain ⟨⟨fS1, fS1'⟩, -, -⟩ := hftS.parts
  obtain ⟨⟨fU1, fU1'⟩, -, -⟩ := htl.parts
  clear hSb hUb hTU hR hR' hkl hkr hrlt hkl' hkr' hkl1 hkr1 hTr hTl hdecl hencl hchkl habil hretl hdlt hdln hdl16 hdl1 hdl2 hdl3 hdl4 hdr1 hdr2 hdr3 hdr4 h_Leaf p_Leaf hslot
  generalize nVal _ _ _ oU oU' = vU at TU
  generalize nVal _ _ _ oS oS' = vS at hTS
  have TS := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 L => hTS [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55] L rfl
  have TS0 := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 => hTS [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55] [] rfl
  clear hTS
  simp only [List.cons_append, List.nil_append, List.append_nil] at TS TS0
  have hchkS := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 L => (TS a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 L).check []
  have hchkS0 := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 => (TS0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55).check []
  obtain ⟨hdecS, hencS, -, habiS, hretS⟩ := TS0 ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩ ⟨#[], 0, 1, .Stack, false, ()⟩
  obtain ⟨hdecU, hencU, hchkU, habiU, hretU⟩ := id TU
  simp only [nTy, Entry.optPtrTy, Entry.boxPtrTy, Entry.headL, List.append_nil] at hdecS hencS hchkS hchkS0 habiS hretS hdecU hencU hchkU habiU hretU
  have hS1 : bs1.length ≤ 40 := by omega
  have hS2 : 40 ≤ bs1.length := by omega
  have hS3 : @List.length (Byte BasicMemory) bs1 ≤ 40 := hS1
  have hS4 : 40 ≤ @List.length (Byte BasicMemory) bs1 := hS2
  have hSt : bs1.take 40 = bs1 := List.take_of_length_le (by omega)
  have hSn : bs1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu1 : dl.length ≤ 40 := by omega
  have hu2 : 40 ≤ dl.length := by omega
  have hu3 : @List.length (Byte BasicMemory) dl ≤ 40 := hu1
  have hu4 : 40 ≤ @List.length (Byte BasicMemory) dl := hu2
  have hut : dl.take 40 = dl := List.take_of_length_le (by omega)
  have hun : dl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hd1 : dr.length ≤ 40 := by omega
  have hd2 : 40 ≤ dr.length := by omega
  have hd3 : @List.length (Byte BasicMemory) dr ≤ 40 := hd1
  have hd4 : 40 ≤ @List.length (Byte BasicMemory) dr := hd2
  have hdt : dr.take 40 = dr := List.take_of_length_le (by omega)
  have hdn : dr ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := pair_rules (a := dl) (b := bs1) (by omega) (by omega)
  have hP1' : ∀ X : List (Byte BasicMemory), List.take 40 ((dl : List (Byte BasicMemory)) ++ X) = _ := hP1
  have hP2' : ∀ X : List (Byte BasicMemory), List.drop 40 ((dl : List (Byte BasicMemory)) ++ X) = _ := hP2
  have hP3' : List.take 80 ((dl : List (Byte BasicMemory)) ++ (bs1 : List (Byte BasicMemory))) = _ := hP3
  have hP4' : ∀ X : List (Byte BasicMemory), List.drop (40 + @List.length (Byte BasicMemory) bs1) ((dl : List (Byte BasicMemory)) ++ List.drop (@List.length (Byte BasicMemory) dl) X) = _ := hP4
  clear hUl hbS hSl
  obtain ⟨vs, hvs⟩ : ∃ vs, (ST.mod i x r').v = vs := ⟨_, rfl⟩
  obtain ⟨vu, hvu⟩ : ∃ vu, (l).v = vu := ⟨_, rfl⟩
  rw [hvs] at hSv fS1 fS1'
  rw [hvu] at hUv fU1 fU1'
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hSv hUv
  simp only [← hQ, soloMachine, Nat.add_sub_cancel_left, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  seg_forget
  minirust_steps_to [I64Max.i64_max]
  minirust_call' (i64Max_summary o prog gp fp vp ns.I64Max h_I64Max p_I64Max) entering 3
  rename_i jm accm chm hjm hnhm
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  seg_forget
  seg_clean2
  seg_cut hRest
end MiniRust.VGTest.AV0060
