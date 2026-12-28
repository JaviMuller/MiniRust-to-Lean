import AV0029.Tac
import AV0029.Drop
/-! Tactics for one step of the loops: lookups by address, side conditions of the calls, what stays alive. -/
namespace AV0029
open MiniRust MiniRust.Library

theorem look_eq {L : List Allocation} {i j : Nat} {x : Allocation} (h : L[j]? = some x) (hi : i = j) : L[i]? = some x := hi ▸ h
theorem look_here {l : List Allocation} {x : Allocation} : (x :: l)[0]? = some x := rfl
theorem look_hereD {l : List Allocation} {D D' : Array (AbstractByte BasicProvenance)} {a : Int} {al : Nat} {kd : AllocationKind} (h : D = D') :
    ((⟨D, a, al, kd, true, ()⟩ : Allocation) :: l)[0]? = some ⟨D', a, al, kd, true, ()⟩ := h ▸ rfl
theorem look_there {l : List Allocation} {j : Nat} {a x : Allocation} (h : l[j]? = some x) : (a :: l)[j + 1]? = some x := h
theorem look_app {l l' : List Allocation} {j : Nat} {x : Allocation} (h : l[j]? = some x) : (l' ++ l)[l'.length + j]? = some x := by
  rw [List.getElem?_append_right (by omega)]; simpa using h

macro "mfindIdx" : tactic => `(tactic| (
    try simp only [List.length_append, List.length_set, List.length_cons, List.length_nil]
    try (clear * -; omega)))

/-- A lookup among allocations written out, found by the allocation's address; its number by `omega`. -/
macro "mfind" : tactic => `(tactic| (
  refine look_eq (j := ?j) ?look ?idx
  case look =>
    repeat' first
      | with_reducible exact look_here
      | with_reducible refine look_hereD ?_
      | with_reducible refine look_app (j := ?_) ?_
      | with_reducible refine look_there (j := ?_) ?_
      | (with_reducible show @Eq (Array _) _ _
         rfl)
  case idx =>
    try simp only [List.length_append, List.length_set, List.length_cons, List.length_nil]
    try (clear * -; omega)))

theorem Any.mk' {M : List Allocation} {i : Nat} {a : Int} {sz al : Nat} {D : Array (AbstractByte BasicProvenance)}
    (h : M[i]? = some (Stk D a al)) (hs : D.size = sz) : Any M i a sz al := ⟨D, hs, h⟩

macro "mfindAny" : tactic => `(tactic| (
  refine Any.mk' (D := ?D) ?look0 ?sz
  case look0 => mfind
  case sz => rfl))

theorem Any.ret {M : List Allocation} {i : Nat} {a : Int} {sz al : Nat} (h : Any M i a sz al) : RetSlot M i a sz al := by
  obtain ⟨D, hs, h⟩ := h; simp [RetSlot, h, hs]

/-- `msame` when most writes are deaths of blocks from `N` on. -/
macro "msameD" : tactic => `(tactic| (
  repeat' first
    | with_reducible exact Same.refl
    | with_reducible refine Same.app ?_
    | with_reducible refine Same.set2 (by omega) ?_
    | (refine Same.set' (by assumption) ?_ ?_ ?_
       · first | (simp [rng, u64Bytes]; done) | rfl
       · simp [iX, oX])))

/-- The side conditions of a call, by kind. -/
macro "mside" : tactic => `(tactic| first
  | mlen
  | (with_reducible show LocalAddr _ _ _; first | assumption | (refine ⟨?_, ?_, ?_⟩ <;> first | assumption | omega))
  | (with_reducible show RetSlot _ _ _ _ _; refine Any.ret ?_; mfindAny; done)
  | (with_reducible show @Eq (Option Allocation) _ _; mlook; done)
  | minirust_call_side)

/-- `minirust_call2` for a summary whose first conditions are the numbers of the callee's locals. -/
macro "mcallN " h:term " entering " k:num : tactic => `(tactic| (
      minirust_split_allocs $k
      apply Reaches.call
      case hd => minirust_depth_le
      case summary =>
        apply $h <;> mside
      intro _ hexit
      unfold CallExit at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm
      have hnoheap := CallExit.junk_noHeap hjunk))

/-- `mdead` for a goal `LiveIn P 0 M'`. -/
macro "mlive" : tactic => `(tactic| (
  repeat' first
    | with_reducible exact LiveIn.nil
    | (with_reducible refine LiveIn.cons (.inl ?_) ?_; rfl)
    | (with_reducible refine LiveIn.setd ?_ ?_; rfl)
    | with_reducible refine LiveIn.set ?_ ?_
    | with_reducible exact LiveIn.junk (by assumption)
    | (with_reducible refine LiveIn.mono (Dead.iff.1 (by assumption)) ?_
       intro j hj
       simp only [oDead, List.mem_cons, List.not_mem_nil, or_false] at hj
       omega)
    | with_reducible refine LiveIn.append ?_ ?_
    | omega))

/-- A lookup among the new allocations. -/
macro "mnew" : tactic => `(tactic| (
  rw [List.getElem?_append_right (by simp only [List.length_set]; omega)]
  simp only [List.length_set, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_succ, List.getElem?_cons_zero]
  first
    | done
    | with_reducible rfl
    | (rw [List.getElem?_append_right (by omega)]
       simp only [List.length_set, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem?_cons_succ, List.getElem?_cons_zero]
       first | done | with_reducible rfl)))

/-- `mcall` for `kDrop`. -/
macro "mcallz " h:term " entering " k:num : tactic => `(tactic| (
      minirust_split_allocs $k
      apply Reaches.call
      case hd => minirust_depth_le
      case summary =>
        apply $h <;> first | mlen | minirust_call_side
      intro _ hexit
      unfold CallExitZ at hexit
      obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
      subst hm))
end AV0029
