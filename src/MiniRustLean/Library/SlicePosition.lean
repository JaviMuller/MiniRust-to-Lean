import MiniRustLean.Library.SlicePositionLoop
import MiniRustLean.Proof.Tidy

/-!
# `slice::Iter::position`, for every element type and every closure

`it.position(p)` calls `p` on the pointers to the elements in order until it returns `true`, and gives the index of that element, counted
from the iterator's first; `None` if `p` returned `false` for all. The iterator is left behind the last element looked at. What the calls
do is a hypothesis (`PosRow`, `SlicePositionLoop.lean`): each may change the closure's environment and the memory that lies before the
iterator's allocation. `slicePosition_elems`: an iterator over the elements of a slice (over none: `SlicePositionNil.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`it.position(p)`** on an iterator over the `n` elements of a slice, for any closure `p` whose calls are given by a `PosRow`: the number
of the first element for which `p` returned `true`; the iterator is left behind it (behind the last one if there is none). -/
theorem slicePosition_elems (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0) (hsz2 : sz ≤ 9223372036854775807)
    :
    ∀ (n : Nat) (ks : Nat) (a : Int) (res : Option Nat) (P post L : List Allocation) (jx : Nat) (ax : Int) (kd : AllocationKind) (dl dr eb : Bytes)
      (vE : Val BasicMemory) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      (P ++ L).length = k → RetSlot (P ++ L) r raddr 16 8 → P.length ≤ r →
      LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 → LocalAddr x2 ea es →
      L[jx]? = some ⟨(dl ++ (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) ++ dr).toArray, ax, 8, kd, true, ()⟩ → P.length + jx ≠ r →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) →
      SliceRef sz al P n (some (ks, a)) →
      eb.length = es → TypedAt P (.Tuple fl ⟨es, ea, none⟩ none) vE eb →
      PosRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.main__closure_0_ es ea ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res post n 0 eb P →
      Reaches o (CallExit prog gp fp vp (post ++ L.set jx (posIter sz ks a n ax kd dl dr (res.elim n (· + 1)))) r raddr 8
          (optU64Bytes (Option.map (fun (i : Nat) => (i : Int)) res)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ L ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
              ⟨(ptrBytes (P.length + jx) (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
              ⟨eb.toArray, x2, ea, .Stack, true, ()⟩])
          acc (callFrame2 (SlicePosition.Iter_position ns es ea pt sz al fl sz) 17 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro n ks a res P post L jx ax kd dl dr eb vE k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hrl hr h0 h1 h2 hL hrx hdl hax hS heb hE hrow
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  have hlp := hrow.length_eq
  have hjx : jx < L.length := (List.getElem?_eq_some_iff.mp hL).1
  have hX : (P ++ L)[P.length + jx]? = some ⟨(dl ++ (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hL]
  have hA : P ++ L = P ++ L.set jx (posIter sz ks a n ax kd dl dr 0) := by
    congr 1
    obtain ⟨h, h'⟩ := List.getElem?_eq_some_iff.mp hL
    simp only [posIter, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    rw [← h', List.set_getElem_self]
  have hslot' : RetSlot (post ++ L) r raddr 16 8 := hslot.swap hlp hrl
  replace hS := hS.append L
  replace hE := hE.append L
  have hebs : (es = 0 ∧ eb = []) ∨ (eb ≠ [] ∧ es = eb.length) := by
    rcases eb with _ | ⟨b, eb⟩
    · exact .inl ⟨heb.symm, rfl⟩
    · exact .inr ⟨List.cons_ne_nil _ _, heb.symm⟩
  clear heb
  rcases hebs with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
  all_goals
    minirust_open hb hp
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
    rw [← hlp] at hX hrx ⊢
    have hrl' : post.length ≤ r := by omega
    generalize P ++ L = A at hk hslot hX hA hS hdec henc hchk habi hret ⊢
    subst hk
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, ha, hsl, has, hszn⟩ := hS
    simp only [T, x86_64] at hpt
    have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
    have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
    have e2 : (sz : Int) ≤ 9223372036854775807 := by exact_mod_cast hsz2
    have ep := hal.pow2
    obtain ⟨N, hN⟩ : ∃ N : Int, N = (n : Int) := ⟨_, rfl⟩
    have hSl : (S.length : Int) = sz * N := by rw [hN]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * N < 9223372036854775808 := by rw [hN]; exact_mod_cast Nat.lt_succ_of_le hszn
    have m0 : N ≤ sz * N := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
      omega
    have hN0 : 0 ≤ N := by omega
    have hdiv : (sz : Int) * N / sz = N := Int.mul_ediv_cancel_left _ (by omega)
    have hmod : (sz : Int) * N % sz = 0 := Int.mul_emod_right _ _
    have hdivt : ((sz : Int) * N).tdiv sz = N := Int.mul_tdiv_cancel_left _ (by omega)
    have hmodt : ((sz : Int) * N).tmod sz = 0 := Int.mul_tmod_right _ _
    obtain ⟨has0, has1, has2⟩ := has
    subst ha
    rw [← hN] at hX
    have hNs : Unit → _ := fun _ => hN
    have hrows : Unit → _ := fun _ => hrow
    have hAs : Unit → _ := fun _ => hA
    have hslots : Unit → _ := fun _ => hslot'
    clear hN hrow hSl0 hszn hA hslot' hL
    have hep := hea.pow2
    have he0 := hea.pos
    have he1 := hea.le
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, Array.replicate,
      List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_to_block 6 0
    obtain rfl := hNs ()
    refine slicePosition_start o prog gp fp vp ns _ ea pt sz al fl hb0 hp0 hpt0 hsz hsa hal hea hes hesa n ks _ res post P L jx hjx ax kd dl dr hdl hax
      46 A.length r raddr x0 x1 x2 _ _ _ _ _ _ _ _ hr h0 h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf callers nb ub out (hslots ()) hrl' hrx _ A _ _ _ (hAs ()) rfl rfl
      ?_ ?_ ?_ (hrows ()) (by omega) (by omega) (by omega)
    all_goals first | rfl | (refine ⟨?_, ?_, ?_⟩ <;> omega) | (simp; done)

end MiniRust.Library
