import MiniRustStd.Concat.Defs

/-!
# `<&[T] as Borrow<[T]>>::borrow`

The sequences of `concat` are read through `borrow`; here for slices.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<&[T] as Borrow<[T]>>::borrow(&self)`**: the slice itself. -/
theorem sliceRefBorrow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceRefBorrow.Names) (pt : Ty) (sz al : Nat) (hb : SliceRefBorrow.Body prog ns sz al pt) (hp : SliceRefBorrow.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al)
    (pre : List Allocation) (kx : Nat) (ax : Int) (xal : Nat) (kd : AllocationKind) (dl dr : Bytes) (q : Option (Nat × Int)) (n : Nat)
    (hX : pre[kx]? = some ⟨(dl ++ (vecPtr al q ++ (u64Bytes n).toList) ++ dr).toArray, ax, xal, kd, true, ()⟩) (hdl : (ax + dl.length) % 8 = 0)
    (hax : LocalAddr ax 1 (dl.length + 16 + dr.length)) (hQ : SliceRef sz al pre n q) :
    Fn1To o prog gp fp vp ns.__i64__borrow ⟨sharedRefTy 16 8, 8, 8⟩ (sliceRefV sz al) (ptrBytes kx (ax + dl.length)) pre (vecPtr al q ++ (u64Bytes n).toList) pre := by
  minirust_open hb hp
  refine ⟨rfl, ⟨_, by constructor <;> assumption⟩, SliceRefBorrow.__i64__borrow ns sz al pt, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl0 hslot hr h0 h1
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hrk : kx ≠ r := by unfold Behind at hrl0; omega
  dsimp only [sliceRefV] at *
  replace hX := (List.getElem?_append_left (l₂ := L) hkx).trans hX
  replace hQ := hQ.append L
  clear hrl0 hkx
  generalize pre ++ L = A at *
  subst hk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have ez : (al : Int) % al = 0 := Int.emod_self
  simp only [T, x86_64] at hpt
  rcases q with _ | ⟨ks, a⟩
  · obtain rfl : n = 0 := hQ
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX ⊢
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)
  · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, rfl, hsm, ⟨hsa1, hsa2, hsa3⟩, hszn⟩ := hQ
    have hSI : (S.length : Int) = sz * n := by exact_mod_cast hSl
    have hSJ : (S.length : Int) ≤ (n : Int) * sz ∧ (n : Int) * sz ≤ S.length := by rw [hSI, Int.mul_comm]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    obtain ⟨hSJ1, hSJ2⟩ := hSJ
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := sizeFacts hsz hszn
    simp only [callFrame1, soloMachine, vecHdr, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX ⊢
    minirust_facts
    minirust_run 24 then (first | minirust_return | minirust_return_junk)

end MiniRust.Library
