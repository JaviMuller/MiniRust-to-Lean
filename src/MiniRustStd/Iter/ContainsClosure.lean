import MiniRustStd.Iter.PushNewDefs
import MiniRustStd.Slice.ContainsEmpty

/-!
# `<[i64]>::contains` for the closure of `distinct`

The two summaries of `contains`, of a slice with and without an allocation, in the one form that `PushNew` uses (`ContainsI64`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem getD_zero_eq {l : List Int} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by simp [List.getD, h]

theorem anyEq_contains (l : List Int) (x : Int) : anyEq (fun i => l.getD i 0) x l.length = l.contains x := by
  rw [Bool.eq_iff_iff, anyEq_iff, List.contains_iff_mem, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, by rw [← e, getD_zero_eq hi]⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, by rw [← e, getD_zero_eq hi]⟩

/-- **`<[i64]>::contains`** on the elements `l` of a `Vec`'s buffer, one that was never allocated included. -/
theorem containsI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns .Signed (.Int ⟨.Signed, 8⟩) 8 8 .Bool [(0, sharedRefTy 8 8)]) (hp : SliceContains.Ptrs fp ns) (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE .Signed)
    (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.SliceFold.fold_none__closure_0_ = nsE.slice_contains__closure_0_) :
    ContainsI64 o prog gp fp vp ns.slice_contains := by
  refine ⟨?_, SliceContains.slice_contains ns .Signed (.Int ⟨.Signed, 8⟩) 8 8 .Bool [(0, sharedRefTy 8 8)], _, _, 2, rfl, ?_, ?_⟩
  · minirust_open hb hp
    exact ⟨_, by assumption, by assumption⟩
  · minirust_open hb hp
    assumption
  · have hib : intBytes .Signed = i64Bytes := rfl
    intro A l x q cap D kX aX hl hx hB hn hD hX hax k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hkr
    have hXA : IntAt .Signed A kX aX x := ⟨aX, 8, .Stack, [], [], ⟨by simpa [hib] using hX, by simpa using hax.1, by have := hax.2; rw [intBytes_length]; simpa [LocalAddr] using this⟩, by simp⟩
    rcases q with _ | ⟨ks, a⟩
    · have hc : cap = 0 := hB.1
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact contains_empty o prog gp fp vp .Signed ns hb hp kX aX x hx A k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hkr hXA
    · have hsl : SliceRef 8 8 A l.length (some (ks, a)) := hB.sliceRef hn
      have hks : ks ≠ r := fun h => hB.ne_slot hslot ks a rfl h.symm
      obtain ⟨-, -, hbk, ⟨a0, a1, a2⟩, hDl⟩ := hB
      have hdt : D = l.flatMap i64Bytes ++ D.drop (8 * l.length) := by rw [← hD, List.take_append_drop]
      have hel : ∀ i, i < l.length → IntAt .Signed A ks (a + 8 * (i : Nat)) (l.getD i 0) := fun i hi => by
        have h := IntAt.of_data (sg := .Signed) (A := A) (k := ks) (sa := a) (als := 8) (kd := .Heap) (sl := []) (sr := D.drop (8 * l.length)) (xs := l)
          (by rw [hbk, hib, List.nil_append, ← hdt]) (by simpa using a0) ⟨by omega, a1, by simp only [List.length_nil, List.length_drop]; push_cast at a2 ⊢; omega⟩ i hi
        rw [getD_zero_eq hi]; simpa using h
      have hc := contains_summary o prog gp fp vp .Signed ns hb hp nsE hbE hpE hcl l.length ks kX a aX x (fun i => l.getD i 0) hx
        (fun i hi => by show I64 (l.getD i 0); rw [getD_zero_eq hi]; exact hl _ (List.getElem_mem hi)) A k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hks hkr hsl hXA hel
      rw [anyEq_contains] at hc
      exact hc

end MiniRust.Library
