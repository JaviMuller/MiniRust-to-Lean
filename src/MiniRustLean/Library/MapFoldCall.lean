import MiniRustLean.Library.BundlesIter
import MiniRustLean.Proof.RefCallIn

/-!
# The closures `collect` folds with

`Vec::extend_trusted` writes each item through three nested closures: `map_fold`'s calls the mapped closure and gives its result to `for_each`'s, which
calls the writer. The mapped closure is any (`ClosureTo`). The drop of these closures writes the `Vec`'s length.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The environment of `extend_trusted`'s writer: the place of the length and the buffer are live. -/
theorem extendEnv_typed {pre : List Allocation} {kx : Nat} {ax : Int} {ab al : Nat} {kd : AllocationKind} {dl dr : Bytes} {n m : Nat}
    {p : Option (Nat × Int)}
    (hk : pre[kx]? = some ⟨(dl ++ ((u64Bytes m).toList ++ dr)).toArray, ax, ab, kd, true, ()⟩)
    (hal : (ax + (dl.length : Int)) % 8 = 0) (hax : LocalAddr ax 1 (dl.length + 8 + dr.length)) (hn : n < 18446744073709551616)
    (hp0 : 0 < vecAddr al p) (hp1 : vecAddr al p < 18446744073709551616) :
    ∃ v, TypedAt pre writerV.ty v (extendEnv kx (ax + dl.length) n (vecPtr al p)) := by
  have h1 := TypedAt.ref (sz := 8) (al := 8) hk rfl (by omega) (by omega) hal hax .Mutable
  have h2 : TypedAt pre (.Int ⟨.Unsigned, 8⟩) (.Int n) (u64Bytes n).toList :=
    TypedAt.int pre (Entry.encodeInt_u64 (by omega) (by exact_mod_cast hn)) (by decide)
  have h3 : TypedAt pre (.Ptr (.Raw .None)) (.Ptr ⟨match p with | none => ⟨al, none⟩ | some (k, a) => ⟨a, some (⟨k⟩, ())⟩, none⟩) (vecPtr al p) := by
    rcases p with _ | ⟨k, a⟩
    · exact TypedAt.raw (Entry.encode_ptr_none (by simp only [vecAddr] at hp0; omega) hp1)
    · exact TypedAt.raw (Entry.encode_ptr_bytes (by simp only [vecAddr] at hp0; omega) hp1)
  have hl3 := vecPtr_length al p
  obtain ⟨v12, h12⟩ : ∃ v, TypedAt pre (.Tuple [(0, mutUsizeTy), (8, .Int ⟨.Unsigned, 8⟩)] ⟨16, 8, none⟩ none) v
      (ptrBytes kx (ax + dl.length) ++ (u64Bytes n).toList) := ⟨_,
    TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons h1 (n := 8) rfl (by simp [ptrBytes, u64Bytes]) rfl
      (FieldsAt.cons h2 (n := 8) rfl (by simp [ptrBytes, u64Bytes]) rfl (show FieldsAt pre _ [] [] from trivial))) (hpad := by
        intro i hi hf
        simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
        have e1 : mutUsizeTy.sizeN = 8 := rfl
        have e2 : (Ty.Int ⟨.Unsigned, 8⟩).sizeN = 8 := rfl
        rw [e1, e2] at hf
        simp [ptrBytes, u64Bytes] at hi; omega)⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hq⟩ := Bytes.eight hl3
  rw [hq] at h3
  refine ⟨_, TypedAt.tuple (hl := ?_) (hf := FieldsAt.cons h3 (n := 8) rfl ?_ ?_
      (FieldsAt.cons h12 (n := 16) rfl ?_ ?_ (show FieldsAt pre _ [] [] from trivial))) (hpad := ?_)⟩
  · rw [hq]; rfl
  · rw [hq]; simp [extendEnv, ptrBytes, u64Bytes]
  · rw [hq]; rfl
  · rw [hq]; simp [extendEnv, ptrBytes, u64Bytes]
  · rw [hq]; rfl
  · intro i hi hf
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
    have e1 : (Ty.Ptr (.Raw .None)).sizeN = 8 := rfl
    have e2 : (Ty.Tuple [(0, mutUsizeTy), (8, .Int ⟨.Unsigned, 8⟩)] ⟨16, 8, none⟩ none).sizeN = 16 := rfl
    rw [e1, e2] at hf
    rw [hq] at hi; simp [extendEnv, ptrBytes, u64Bytes] at hi; omega

/-- **The closure `collect` folds with**: it writes the item `y` behind the `n` elements in the buffer. -/
theorem extendCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendCall.Names) (pt : Ty) (sz al : Nat) (hb : ExtendCall.Body prog ns pt sz al sz) (hp : ExtendCall.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hsa : sz % al = 0)
    (pre : List Allocation) (v : Val BasicMemory) (y : Bytes) (hl : y.length = sz) (hT : TypedAt pre pt v y)
    (kx : Nat) (hx : Int) (hhx : LocalAddr hx 8 8) (n : Nat) (kb : Nat) (ab : Int) (kd : AllocationKind) (d : Bytes)
    (hK : pre[kb]? = some ⟨d.toArray, ab, al, kd, true, ()⟩) (hab : LocalAddr ab al d.length)
    (hd : d.length ≤ 9223372036854775807) (hn : sz * n + sz ≤ d.length) :
    FoldClosureTo o prog gp fp vp ns.call__closure_0_ 24 8 unitV ⟨pt, sz, al⟩ (extendEnv kx hx n (ptrBytes kb ab)) [] y pre []
      (extendEnv kx hx (n + 1) (ptrBytes kb ab))
      (pre.set kb ⟨(d.take (sz * n) ++ (y ++ d.drop (sz * n + sz))).toArray, ab, al, kd, true, ()⟩) := by
  minirust_open hb hp
  refine ⟨by simp, by simp [extendEnv, ptrBytes, u64Bytes], ?_⟩
  refine ⟨⟨_, by constructor <;> assumption⟩, ExtendCall.call__closure_0_ ns pt sz al sz, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab' kd' dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr h0 h1 h2 h3
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨hE, hea, heb⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE).1
  replace hT := (hT.append L).append L2
  replace hK := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hK)
  replace hE := getElem?_append_of_some (l₂ := L2) hE
  rw [← List.set_append_left (t := L) _ _ hkbl, ← List.set_append_left (t := L2) _ _ (by simpa using hkel),
    ← List.set_append_left (t := L2) _ _ (by simp; omega)]
  have hker : ke ≠ r := hrl0.2
  replace hrl0 := hrl0.1
  have hkb1 : kb ≠ r := by omega
  have hkb2 : kb ≠ ke := by omega
  clear hke hrl0 hkel hkbl
  generalize pre ++ L ++ L2 = pre at *
  have hkbl : kb < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  subst hk
  obtain ⟨data, hsz0, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  have hT0 := hT
  have hT1 := hT.tuple1 hpt0 hal.pos hsa hl
  subst hl
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hT1
  have hkel : ke < pre.length := (List.getElem?_eq_some_iff.mp hE).1
  have hoa : y.length * n % al = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hoff : ((n : Nat) : Int) * (y.length : Nat) = ((y.length * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
  have hn' : (n : Int) ≤ d.length := by
    have := Nat.le_mul_of_pos_left n hsz
    omega
  have hea' : (ae + (dl.length : Int)) % 8 = 0 := by exact_mod_cast hea
  have hel0 : (24 : Nat) = (extendEnv kx hx n (ptrBytes kb ab)).length := by simp [extendEnv, ptrBytes, u64Bytes]
  rw [← hel0] at heb
  have hpad : (y.length + al - 1) / al * al = y.length := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsa
    have h0 := hal.pos
    rw [hq, show al * q + al - 1 = al - 1 + al * q by omega, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt (by omega), Nat.zero_add,
      Nat.mul_comm]
  have hpadi : ((y.length + al - 1 : Nat) : Int) / (al : Int) * (al : Int) = (y.length : Int) := by exact_mod_cast hpad
  generalize hof : y.length * n = off at *
  simp only [extendEnv, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hE
  minirust_facts
  simp only [callFrame3, soloMachine, ptrBytes, Array.replicate, List.replicate_zero] at ⊢
  minirust_steps_to [MutPtrAdd.mut_ptr_add]
  minirust_call2 (mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd y.length h_MutPtrAdd p_MutPtrAdd al hal n off (by omega) (by omega) hsz2 (by omega) hoff) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite y.length al hpt0 hsz hsz2 hal v y rfl off) entering 3
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_facts
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  simp only [extendEnv, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, Int.natCast_add,
    Int.cast_ofNat_Int]
  refine CallExit.unit_junk ?_ ?_
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact hR
  · minirust_junk_parts

/-- **`map_fold`'s closure**, with the accumulator `()`: the item goes to the closure `f`, its result to `g`. The
environment holds that of `g` (24 bytes), then that of `f` and padding. -/
theorem mapFoldCallUnit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldCallUnit.Names) (fl : List (Nat × Ty)) (fs fa tot : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : MapFoldCallUnit.Body prog ns fl fs fa tot xt rt rs ral rs) (hp : MapFoldCallUnit.Ptrs fp ns)
    (hxt : xt.layout T = .Sized 8 8) (hrt : rt.layout T = .Sized rs ral) (hrs : 0 < rs) (hrs2 : rs ≤ 9223372036854775807)
    (hral : ElemAlign ral) (hrsa : rs % ral = 0) (hfa : ElemAlign fa) (hfs : fs % fa = 0) (hfs2 : fs ≤ 9223372036854775807)
    (gE gE' fE fE' pad x res : Bytes) (vx vr : Val BasicMemory) (pre m post : List Allocation)
    (hgE : gE.length = 24) (hfE : fE.length = fs) (htot : 24 + fs + pad.length = tot) (htot8 : tot % 8 = 0) (htot2 : tot ≤ 9223372036854775807)
    (hxl : x.length = 8) (hx : TypedAt pre xt vx x) (hrl : res.length = rs) (hr : TypedAt m rt vr res)
    (hf : ClosureTo o prog gp fp vp ns.range_three__closure_0_ fs fa ⟨xt, 8, 8⟩ ⟨rt, rs, ral⟩ fE x pre res fE' m)
    (hg : FoldClosureTo o prog gp fp vp ns.ExtendCall.call__closure_0_ 24 8 unitV ⟨rt, rs, ral⟩ gE [] res m [] gE' post) :
    FoldClosureTo o prog gp fp vp ns.map_fold__closure_0_ tot 8 unitV ⟨xt, 8, 8⟩ (gE ++ (fE ++ pad)) [] x pre []
      (gE' ++ (fE' ++ pad)) post := by
  minirust_open hb hp
  minirust_forget ExtendCall
  have hf1 := hf.1
  have hf2 := hf.2.1
  have hg1 := hg.1
  have hg2 := hg.2.1
  refine ⟨by omega, by simp; omega, ⟨_, by constructor <;> assumption⟩, MapFoldCallUnit.map_fold__closure_0_ ns fl fs fa tot xt rt rs ral rs,
    _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
  have hrke : ke ≠ r := hrl0.2
  replace hrl0 := hrl0.1
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE.1).1
  rw [← List.set_append_left (t := L2) _ _ (by simp at hkel ⊢; omega)]
  rw [List.append_assoc pre L L2] at hk hslot ⊢
  rw [List.append_assoc post L L2, show dl ++ ((gE' ++ (fE' ++ pad)) ++ dr) = dl ++ (gE' ++ (fE' ++ (pad ++ dr))) by simp]
  have hk' := hk
  have hE1 : EnvIn (pre ++ (L ++ L2)) ke ae ab kd (dl ++ gE) fE (pad ++ dr) fa := by
    obtain ⟨h1, h2, h3⟩ := hE
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.append_assoc]
      simpa [List.append_assoc] using getElem?_append_of_some (l₂ := L2) h1
    · rw [List.length_append, hgE]
      rcases hfa with rfl | rfl | rfl | rfl <;> push_cast <;> omega
    · unfold LocalAddr at h3 ⊢
      simp only [List.length_append] at h3 ⊢
      omega
  obtain ⟨-, -, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HF⟩ := hf
  have hF := HF (L ++ L2) ke ae ab kd (dl ++ gE) (pad ++ dr) hke hE1
  clear HF
  have hA1 : ((m ++ (L ++ L2)).set ke ⟨(dl ++ gE ++ (fE' ++ (pad ++ dr))).toArray, ae, ab, kd, true, ()⟩).take m.length = m := by
    rw [List.set_append_right _ _ (by omega), List.take_left]
  have hkl : ke < (m ++ (L ++ L2)).length := by simp at hkel ⊢; omega
  have hE2 : EnvIn ((m ++ (L ++ L2)).set ke ⟨(dl ++ gE ++ (fE' ++ (pad ++ dr))).toArray, ae, ab, kd, true, ()⟩) ke ae ab kd dl gE
      (fE' ++ (pad ++ dr)) 8 := by
    obtain ⟨h1, h2, h3⟩ := hE
    refine ⟨?_, h2, ?_⟩
    · rw [List.getElem?_set_self hkl]; simp only [List.append_assoc]
    · unfold LocalAddr at h3 ⊢
      simp only [List.length_append] at h3 ⊢
      omega
  obtain ⟨⟨pg, hpg⟩, _, lsg, blg, stg, rfl, hng, hG⟩ := hg.at hA1 (ke := ke) (by omega) hE2
  rw [set_env_append (by omega) (by omega)] at hG
  have hT := hx.append (L ++ L2)
  have hR := hr.of_take hA1
  have hslot1 : RetSlot ((m ++ (L ++ L2)).set ke ⟨(dl ++ gE ++ (fE' ++ (pad ++ dr))).toArray, ae, ab, kd, true, ()⟩) r raddr 0 1 := by
    have := hslot.swap (P' := m) hf1 (by omega)
    unfold RetSlot at this ⊢
    rwa [List.getElem?_set_ne hrke]
  have hslot2 : RetSlot ((post ++ (L ++ L2)).set ke ⟨(dl ++ (gE' ++ (fE' ++ (pad ++ dr)))).toArray, ae, ab, kd, true, ()⟩) r raddr 0 1 := by
    have := hslot.swap (P' := post) (by omega) (by omega)
    unfold RetSlot at this ⊢
    rwa [List.getElem?_set_ne hrke]
  have hE1' := hE1.1
  have hE2' := hE2.1
  have hea : (ae + (dl.length : Int)) % 8 = 0 := by exact_mod_cast hE.2.1
  have heb := hE.2.2
  have hea1 := hE1.2.1
  have hl1 : ((m ++ (L ++ L2)).set ke ⟨(dl ++ gE ++ (fE' ++ (pad ++ dr))).toArray, ae, ab, kd, true, ()⟩).length = (pre ++ (L ++ L2)).length := by
    simp; omega
  have hl2 : ((post ++ (L ++ L2)).set ke ⟨(dl ++ (gE' ++ (fE' ++ (pad ++ dr)))).toArray, ae, ab, kd, true, ()⟩).length =
      ((m ++ (L ++ L2)).set ke ⟨(dl ++ gE ++ (fE' ++ (pad ++ dr))).toArray, ae, ab, kd, true, ()⟩).length := by simp; omega
  have hkA : ke < (pre ++ (L ++ L2)).length := by simp at hkel ⊢; omega
  have hptr : ae + ((dl ++ gE).length : Nat) = ae + dl.length + 24 := by simp [hgE]; omega
  have hebl : dl.length + (gE ++ (fE ++ pad)).length + dr.length = dl.length + tot + dr.length := by simp; omega
  rw [hebl] at heb
  simp only [List.append_assoc, hptr] at hE1' hE2' hF hG hR hslot1 hslot2 hl1 hl2 hea1 hkA
  clear hE hE1 hE2 hg hx hr hslot hkl hA1
  generalize pre ++ (L ++ L2) = A0 at *
  generalize (m ++ (L ++ L2)).set ke ⟨(dl ++ (gE ++ (fE' ++ (pad ++ dr)))).toArray, ae, ab, kd, true, ()⟩ = A1 at *
  generalize (post ++ (L ++ L2)).set ke ⟨(dl ++ (gE' ++ (fE' ++ (pad ++ dr)))).toArray, ae, ab, kd, true, ()⟩ = A2 at *
  subst hk
  obtain ⟨dd, hsz0, hrl', hRR⟩ := hslot2.elim
  obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
  clear hslot2
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7, x = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    match x, hxl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
  subst hrl
  have hrne : res ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ep := hfa.pow2
  have ep' := hral.pow2
  have e0 : (0 : Int) < fa := by exact_mod_cast hfa.pos
  have e1 : (fa : Int) ≤ 8 := by exact_mod_cast hfa.le
  have e2 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e3 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have hmkx := Ty.meta_kind_of_sized hxt
  have hmkr := Ty.meta_kind_of_sized hrt
  simp only [T, x86_64] at hxt hrt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨hdec', henc', hchk', habi', hret'⟩ := hR
  dsimp only [Run2, Run3, unitV] at hF hG
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame3, soloMachine, ptrBytes, Array.replicate, List.replicate_zero] at ⊢
  minirust_steps_to_top [MiniRust.fn2, MiniRust.fn3]
  minirust_call2 hF entering 3
  simp only [callFrame2, callFrame3, soloMachine, ptrBytes, ← hl1] at ⊢
  minirust_steps_to_top [MiniRust.fn2, MiniRust.fn3]
  minirust_call2 hG entering 4
  simp only [callFrame2, callFrame3, soloMachine, ptrBytes, ← hl2] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit_junk hRR ?_
  minirust_junk_parts

/-- **The drop of `map_fold`'s closure**: only the `SetLenOnDrop` in it has a drop, which writes the length `n` into the
`Vec`'s header, at `(kx, ax + hl.length)`. -/
theorem mapFoldDrop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapFoldDrop.Names) (fl : List (Nat × Ty)) (fs fa tot : Nat) (hb : MapFoldDrop.Body prog ns fl fs fa tot) (hp : MapFoldDrop.Ptrs fp ns)
    (htot8 : tot % 8 = 0) (htot : tot ≤ 9223372036854775807)
    (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (hl hr : Bytes) (n0 n : Nat) (hn : n < 18446744073709551616) (q rest : Bytes)
    (hX : pre[kx]? = some ⟨(hl ++ ((u64Bytes n0).toList ++ hr)).toArray, ax, 8, kd, true, ()⟩) (hax : LocalAddr ax 8 (hl.length + 8 + hr.length))
    (hhl : hl.length % 8 = 0) (hq : q.length = 8) (hrest : 24 + rest.length = tot) :
    EnvDropsTo o prog gp fp vp ns.ptr_drop_in_place 8 (extendEnv kx (ax + hl.length) n q ++ rest) pre
      (pre.set kx ⟨(hl ++ ((u64Bytes n).toList ++ hr)).toArray, ax, 8, kd, true, ()⟩) := by
  minirust_open hb hp
  refine ⟨by simp, ⟨_, by constructor <;> assumption⟩, MapFoldDrop.ptr_drop_in_place ns fl fs fa tot, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd' dl dr hke hE L2 k x0 x1 acc cf callers nb ub c out hk h0 h1
  obtain ⟨hE, hea, heb⟩ := hE
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkne : kx ≠ ke := by omega
  replace hX := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hX)
  replace hE := getElem?_append_of_some (l₂ := L2) hE
  rw [← List.set_append_left (t := L) _ _ hkxl, ← List.set_append_left (t := L2) _ _ (by simp; omega)]
  clear hke hkxl
  generalize pre ++ L ++ L2 = pre at *
  subst hk
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := Bytes.eight hq
  have hea' : (ae + (dl.length : Int)) % 8 = 0 := by exact_mod_cast hea
  have hel : (extendEnv kx (ax + hl.length) n [q0, q1, q2, q3, q4, q5, q6, q7] ++ rest).length = tot := by
    simp [extendEnv, ptrBytes, u64Bytes]; omega
  rw [hel] at heb
  clear hea
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [extendEnv, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hE hX
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExitZ
  simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append]
  refine ⟨_, _, _, ?_, rfl⟩
  minirust_junk_parts

end MiniRust.Library
