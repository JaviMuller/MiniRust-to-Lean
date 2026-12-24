import MiniRustLean.Proof.Tidy
import MiniRustLean.Library.BundlesFold
import MiniRustLean.Library.SliceIterNext
import MiniRustLean.Library.NextRow
import MiniRustLean.Proof.RefCallIn
import MiniRustLean.Proof.SliceRef
/-!
# `next` of `s.iter().map(f)` for a slice of `i64`s

For a closure without an environment, given by one `ClosureTo`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<Map<slice::Iter<i64>, F> as Iterator>::next`**, the closure without an environment and with `i64` as its result, with an element left:
`Some` of the closure's result, the iterator over the others. -/
theorem mapSliceNext_some (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MapSliceNext.Names) (hb : MapSliceNext.Body prog ns [] 0 1 16 8 (.Int ⟨.Signed, 8⟩) 8) (hp : MapSliceNext.Ptrs fp ns)
    (pre : List Allocation) (ks : Nat) (a : Int) (m : Nat) (hs : SliceRef 8 8 pre (m + 1) (some (ks, a))) (v : Int) (hv : I64 v)
    (hc : ClosureTo o prog gp fp vp ns.map_max__closure_0_ 0 1 ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ [] (ptrBytes ks a) pre (i64Bytes v) [] pre) :
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int),
      (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
      (pre ++ L)[kx]? = some ⟨(ptrBytes ks a ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 16 →
      pre.length ≤ kx → kx ≠ r → ks ≠ r →
      Reaches o (CallExit prog gp fp vp ((pre ++ L).set kx ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩) r raddr 8
          (someI64 v).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (MapSliceNext.Map_next ns [] 0 1 16 8 (.Int ⟨.Signed, 8⟩) 8) 4 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 acc cf callers nb ub c out kx ax hk hslot hr h0 h1 hX hax hkx hxr hsr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hkl : kx < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hX).1
  have hsk : ks ≠ kx := by
    obtain ⟨sa, als, kd, sl, S, sr, e1, -⟩ := hs
    have := (List.getElem?_eq_some_iff.mp e1).1
    omega
  obtain ⟨hv1, hv2⟩ := I64.bounds hv
  have hbox : BoxAddr ax (([] : Bytes).length + 16 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using hax
  have hend : a + ((8 : Nat) : Int) * ((m : Int) + 1) = a + 8 * (m + 1) := rfl
  have hn1 : a + ((8 : Nat) : Int) = a + 8 := rfl
  have hXs : Unit → _ := fun _ => hX
  -- the memory after `next` of the inner iterator
  obtain ⟨j, hj⟩ : ∃ j, kx = pre.length + j := ⟨kx - pre.length, by omega⟩
  have hset : (pre ++ L).set kx ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩
      = pre ++ L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩ := by
    rw [hj, List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hs1 : SliceRef 8 8 (pre ++ L) (m + 1) (some (ks, a)) := hs.append L
  have hs2 := hs.append (L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩)
  have HN := fun (M : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) (h8 : ks ≠ r) =>
    sliceIterNext_some o prog gp fp vp ns.SliceIterNext (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) (pre ++ L ++ M) k r raddr x0 x1 acc cf callers
      nb ub c out kx ax .Stack [] [] ks a m h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl, hend]; simpa using hXs ()) rfl hbox h7 (hs1.append M) h8 hsk
  simp only [List.length_nil, Int.natCast_zero, Int.add_zero, List.nil_append, List.append_nil, hend, hn1, List.set_append_left _ _ hkl] at HN
  have hP1 : (pre ++ L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩)[kx]? = some ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩ := by
    rw [← hset]; exact List.getElem?_set_self hkl
  have hR1 : (pre ++ L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩)[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], raddr, 8, .Stack, true, ()⟩ := by
    rw [← hset, List.getElem?_set_ne hxr]; exact hR
  have hPl : (pre ++ L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩).length = (pre ++ L).length := by
    rw [← hset, List.length_set]
  -- the closure, in that memory
  obtain ⟨-, -, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HC⟩ := hc
  have H := HC (L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩) kx ax 8 .Stack
    (ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))) [] hkx ⟨by simpa using hP1, by simp [ptrBytes], by simpa [LocalAddr, ptrBytes] using hax.2⟩
  clear HC
  have hself : ∀ X, (pre ++ L.set j X)[kx]? = some X → (pre ++ L.set j X).set kx X = pre ++ L.set j X := fun X h => List.set_eq_self_of_getElem? h
  have hlen : ((ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1)) : Bytes).length : Int) = 16 := rfl
  simp only [List.append_nil, hself _ hP1, hlen] at H
  rw [hset] at HN ⊢
  have hpl : pre.length ≤ (pre ++ L).length := by simp
  generalize pre ++ L.set j ⟨(ptrBytes ks (a + 8) ++ ptrBytes ks (a + 8 * (m + 1))).toArray, ax, 8, .Stack, true, ()⟩ = P1 at *
  generalize pre ++ L = P at *
  clear hself hset hs hs1 hXs hj
  obtain ⟨sa, als, kd, sl, S, sr, hS, hSl, ha, hal, ⟨ha0, ha1, ha2⟩, hsz⟩ := hs2
  have hS0 : P1.length = P.length := hPl
  have hap : 0 < a ∧ a + 8 * ((m : Int) + 1) < 18446744073709551616 := by
    subst ha; push_cast [hSl] at ha2; omega
  obtain ⟨hap1, hap2⟩ := hap
  subst ha
  dsimp only [Run2, someI64] at *
  simp only [FnIn, FnAt, Map.get?] at *
  simp only [ptrBytes, List.cons_append, List.nil_append] at hX hP1
  minirust_facts
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
  minirust_walk_to [SliceIterNext.Iter_next]
  minirust_call2 HN entering 2
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ← hPl] at ⊢
  minirust_walk_to [MiniRust.fn2]
  minirust_call2 H entering 3
  simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢
  minirust_walk_to []
  all_goals
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_nil, List.append_assoc] at ⊢)
      first | with_reducible rfl | (minirust_simp; done) | (minirust_simp; with_reducible rfl)
    on_goal 1 => minirust_junk_parts

end MiniRust.Library
