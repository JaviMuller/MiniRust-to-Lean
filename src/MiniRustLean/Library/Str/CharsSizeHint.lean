import MiniRustLean.Library.Bundles.Chars
import MiniRustLean.Library.Slice.Basic
import MiniRustLean.Proof.Return

/-!
# `<str::Chars as Iterator>::size_hint`

The bounds that `Vec::from_iter` and `Vec::extend` use for the capacity.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`<Chars as Iterator>::size_hint(&self)`** with `m` bytes left: at least `m / 4` characters rounded up, at most `m`. -/
theorem charsSizeHint_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CharsSizeHint.Names) (hb : CharsSizeHint.Body prog ns) (hp : CharsSizeHint.Ptrs fp ns) (m : Nat) (hm : m < 9223372036854775804) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (D : Bytes) (sp : Int),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(ptrBytes ks sp ++ ptrBytes ks (sp + m)).toArray, ax, 8, kd, true, ()⟩ →
      LocalAddr ax 8 16 →
      kx ≠ r →
      pre[ks]? = some ⟨D.toArray, sa, als, kks, true, ()⟩ →
      LocalAddr sa 1 D.length →
      sa ≤ sp →
      sp + m ≤ sa + D.length →
      ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (((m + 3) / 4 : Nat) : Int) ++ (u64Bytes 1 ++ u64Bytes m)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (CharsSizeHint.Chars_size_hint ns) 3 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd ks sa als kks D sp hk hslot hr h0 h1 hX hax hrk hS has hs0 hs1 hkr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := hslot.elim24
  have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  obtain ⟨-, has1, has2⟩ := has
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  simp only [ptrBytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  obtain ⟨u, v, hv, rfl⟩ : ∃ u v : Nat, v < 4 ∧ m = 4 * u + v := ⟨m / 4, m % 4, by omega, by omega⟩
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · have e1 : (4 * u + 0 + 3) / 4 = u := by omega
    have e2 : ((4 * u + 0 : Nat) : Int).tmod 4 = 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
    have e3 : ((4 * u + 0 : Nat) : Int).tdiv 4 = u := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [e1]
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 48 then (
      refine Reaches.here (M := BasicMemory) ?_
      try minirust_exec
      apply CallExit.of_bytes
      on_goal 1 =>
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts
      all_goals minirust_bytes_eq)
  · have e1 : (4 * u + v + 3) / 4 = u + 1 := by omega
    have e2 : ((4 * u + v : Nat) : Int).tmod 4 = v := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
    have e3 : ((4 * u + v : Nat) : Int).tdiv 4 = u := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [e1]
    minirust_facts
    simp only [soloMachine, callFrame1, vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_run 48 then (
      refine Reaches.here (M := BasicMemory) ?_
      try minirust_exec
      apply CallExit.of_bytes
      on_goal 1 =>
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts
      all_goals minirust_bytes_eq)

end MiniRust.Library
