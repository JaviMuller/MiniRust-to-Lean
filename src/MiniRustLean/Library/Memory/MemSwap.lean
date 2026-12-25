import MiniRustLean.Library.Bundles.Box
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.TypedCopy
import MiniRustLean.Proof.ElemAlign
import MiniRustLean.Library.Rc.WeakCounts
import MiniRustLean.Proof.Return

/-!
# `mem::swap`, for every `T`

`mem::swap::<T>(x, y)` exchanges the values of two places in different allocations. `T` is any sized type whose
values the places hold (`TypedAt`); the bytes around them stay.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.ElemAlign

minirust_generic_library MemSwap from "../rust/swap.json" fn 2 also 4, 5, 7, 9

/-- **`mem::swap::<T>(x, y)`**, `x` and `y` pointing to values `v` and `w` of `T` in different allocations whose places
do not overlap: the two values are exchanged, nothing else changes. The places hold the bytes `bv` and `bw`, and get the
values' representations `pw` and `pv` (the padding of a struct is not copied). `v` is written after `w`, so it must also be
valid once `x` holds `w`. -/
theorem memSwap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MemSwap.Names) (pt : Ty) (sz al : Nat) (hb : MemSwap.Body prog ns pt sz al sz) (hp : MemSwap.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al)
    (v w : Val BasicMemory) (pv pw bv bw : Bytes) (hlv : pv.length = sz) (hlw : pw.length = sz)
    (hbv : bv.length = sz) (hbw : bw.length = sz) (hdbv : pt.decode bv = .ok (some v)) (hdbw : pt.decode bw = .ok (some w)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx ky : Nat) (ax ay : Int) (alx aly : Align) (kdx kdy : AllocationKind) (dx ex dy ey : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      TypedAt pre pt v pv → TypedAt pre pt w pw →
      TypedAt (pre.set kx ⟨(dx ++ pw ++ ex).toArray, ax, alx, kdx, true, ()⟩) pt v pv →
      pre[kx]? = some ⟨(dx ++ bv ++ ex).toArray, ax, alx, kdx, true, ()⟩ →
      pre[ky]? = some ⟨(dy ++ bw ++ ey).toArray, ay, aly, kdy, true, ()⟩ →
      LocalAddr (ax + dx.length) al sz → LocalAddr (ay + dy.length) al sz →
      (ax + dx.length + sz ≤ ay + dy.length ∨ ay + dy.length + sz ≤ ax + dx.length) →
      kx ≠ ky → kx ≠ r → ky ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(dx ++ pw ++ ex).toArray, ax, alx, kdx, true, ()⟩).set ky ⟨(dy ++ pv ++ ey).toArray, ay, aly, kdy, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dy.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (MemSwap.mem_swap ns pt sz al sz) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ky ax ay alx aly kdx kdy dx ex dy ey hk hslot hr h0 h1 h2 hv hw
    hv' hX hY hax hay hdis hxy hrx hry
  subst hk
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have ep := hal.pow2
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  replace hv' := hv'.check
  obtain ⟨hdv, hev, hcv, habi, hrv⟩ := hv
  obtain ⟨hdw, hew, hcw, -, hrw⟩ := hw
  subst hlv
  have hne : pv ≠ [] := List.ne_nil_of_length_pos hsz
  have hne' : pw ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnv : bv ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnw : bw ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv1 : bv.take pv.length = bv := List.take_of_length_le (by omega)
  have hv2 : bv.drop pv.length = [] := List.drop_eq_nil_of_le (by omega)
  have hv3 : bv.drop pw.length = [] := List.drop_eq_nil_of_le (by omega)
  have hw3 : bw.drop pw.length = [] := List.drop_eq_nil_of_le (by omega)
  have hw1 : bw.take pv.length = bw := List.take_of_length_le (by omega)
  have hw2 : bw.drop pv.length = [] := List.drop_eq_nil_of_le (by omega)
  have ht1 : pw.take pv.length = pw := List.take_of_length_le (by omega)
  have ht2 : pw.drop pv.length = [] := List.drop_eq_nil_of_le (by omega)
  minirust_facts
  simp only [soloMachine, callFrame2, ptrBytes, List.append_assoc] at *
  rcases hdis with hdis | hdis <;> (minirust_run 24 then minirust_return_unit)

end MiniRust.Library
