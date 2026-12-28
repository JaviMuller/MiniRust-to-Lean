import AV0060.SegClean
import AV0060.SegNode
import AV0060.SegModLeaf
import MiniRustStd.Int.Cmp
import MiniRustStd.Drop.BoxGlue
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

noncomputable def else1 : { R : Prop // R → ∀ (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ModF.Names) (hb : ModF.Body prog ns) (hp : ModF.Ptrs fp ns)
    (i x v lo hi : Int) (l r' : ST) (gx : I64 x) (gi : I64 i) (ht : (ST.node v lo hi l r').Fits)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.NodeF.BoxNew.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩) (hag : 0 < ag) (hag' : ag < U64_MOD)
    (IH : ModSpec o prog gp fp vp ns i x r') (hlt : ¬ i < l.hi), ModSpec o prog gp fp vp ns i x (.node v lo hi l r') } := by
  refine ⟨?R, fun hRest => ?_⟩
  swap
  intro o prog gp fp vp ns hb hp i x v lo hi l r' gx gi ht ag kg hg hag hag' IH hlt
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out ids bs hk hslot hr h0 h1 h2 h3 hrep hnd hrid
  subst hk
  obtain ⟨kl, al, dl, il, kr, ar, dr, ir, rfl, rfl, hkl, ⟨hal0, hal1, hal2⟩, hrl, hkr, ⟨har0, har1, har2⟩, hrr⟩ := hrep
  obtain ⟨⟨f1, f1'⟩, ⟨f2, f2'⟩, ⟨f3, f3'⟩, htl, htr⟩ := ht
  obtain ⟨gx, gx'⟩ := gx
  obtain ⟨gi, gi'⟩ := gi
  obtain ⟨⟨fl1, fl1'⟩, -, ⟨fl2, fl2'⟩⟩ := htl.parts
  obtain ⟨⟨fr1, fr1'⟩, -, -⟩ := htr.parts
  have IHc := IH.inner hrr (by simp only [List.cons_append, List.nodup_cons, List.nodup_append] at hnd; exact hnd.2.2.1.2)
  have hdl := ST.repN_len hrl
  have hdr := ST.repN_len hrr
  obtain ⟨ol, ol', hdlb, hTl⟩ := ST.repN_typed htl hrl
  obtain ⟨or, or', hdrb, hTr⟩ := ST.repN_typed htr hrr
  have hdl16 : (dl.drop 16).take 8 = i64Bytes l.hi := by rw [hdlb]; rfl
  have hdl1 : dl.length ≤ 40 := by omega
  have hdl2 : 40 ≤ dl.length := by omega
  have hdl3 : @List.length (Byte BasicMemory) dl ≤ 40 := hdl1
  have hdl4 : 40 ≤ @List.length (Byte BasicMemory) dl := hdl2
  have hdr1 : dr.length ≤ 40 := by omega
  have hdr2 : 40 ≤ dr.length := by omega
  have hdr3 : @List.length (Byte BasicMemory) dr ≤ 40 := hdr1
  have hdr4 : 40 ≤ @List.length (Byte BasicMemory) dr := hdr2
  have hkl1 : kl < pre.length := (List.getElem?_eq_some_iff.mp hkl).1
  have hkr1 : kr < pre.length := (List.getElem?_eq_some_iff.mp hkr).1
  have hkl' := fun hh : kl < pre.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hkl)
  have hkr' := fun hh : kr < pre.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hkr)
  have hdlt : dl.take 40 = dl := List.take_of_length_le (by omega)
  have hdln : dl ≠ [] := List.ne_nil_of_length_pos (by omega)
  generalize nVal l.v l.lo l.hi ol ol' = vl at hTl
  obtain ⟨hdecl, hencl, hchkl, habil, hretl⟩ := hTl pre (fun _ _ => rfl)
  simp only [nTy, Entry.optPtrTy, Entry.boxPtrTy, Entry.headL] at hdecl hencl hchkl habil hretl
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at hdl16
  have hdrt : dr.take 40 = dr := List.take_of_length_le (by omega)
  have hdrn : dr ≠ [] := List.ne_nil_of_length_pos (by omega)
  generalize nVal r'.v r'.lo r'.hi or or' = vr at hTr
  obtain ⟨hdecr, hencr, hchkr, habir, hretr⟩ := hTr pre (fun _ _ => rfl)
  simp only [nTy, Entry.optPtrTy, Entry.boxPtrTy, Entry.headL] at hdecr hencr hchkr habir hretr
  clear hdl hdr hdlb hdrb
  have hlt0 := hlt
  generalize l.hi = lh at hdl16 hlt fl2 fl2'
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrlt, hR, hR'⟩ := elim40 hslot
  minirust_facts
  simp only [callFrame3, soloMachine, nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to_rec [ModF.translation_modify]
  minirust_call_h IHc entering 4
  obtain ⟨Q, J, bs1, ids1, acc1, c1, hQ, hQ', hrp, hnd1, hin1, hjk1, rfl⟩ := hexit
  seg_clean2
  clear IH IHc
  seg_cut hRest
end MiniRust.VGTest.AV0060
