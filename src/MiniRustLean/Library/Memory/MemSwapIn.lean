import MiniRustLean.Library.Slice.IndexRange
import MiniRustLean.Library.Memory.MemSwap
import MiniRustLean.Library.Vec.Push
import MiniRustLean.Library.Vec.ToVec
import MiniRustLean.Proof.TypedAppend

/-!
# `mem::swap(x, y)` of two places in one allocation

`x` before `y`, for every type: what `slice::reverse` calls for two elements of a slice.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

/-- `TypedBeside` of an allocation: what it holds does not matter. -/
theorem _root_.MiniRust.TypedBeside.set {pre : List Allocation} {kx : Nat} {ty : Ty} {v : Val BasicMemory} {bs : Bytes}
    (h : TypedBeside pre kx none ty v bs) (e : Allocation) : TypedBeside (pre.set kx e) kx none ty v bs := by
  intro A hl hA
  refine h A (by simpa using hl) fun i h1 h2 => ?_
  rw [hA i h1 h2, List.getElem?_set_ne (Ne.symm h1)]

theorem _root_.MiniRust.TypedBeside.set_self {pre : List Allocation} {kx : Nat} {ty : Ty} {v : Val BasicMemory} {bs : Bytes}
    (h : TypedBeside pre kx none ty v bs) (e : Allocation) : TypedAt (pre.set kx e) ty v bs := (h.set e).self

/-- **`mem::swap(x, y)`** of two places in one allocation, `x` before `y`: the values `v` and `w` change places. -/
theorem memSwapIn_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MemSwap.Names) (pt : Ty) (sz al : Nat) (hb : MemSwap.Body prog ns pt sz al sz) (hp : MemSwap.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz) (hal : ElemAlign al)
    (v w : Val BasicMemory) (pv pw : Bytes) (hlv : pv.length = sz) (hlw : pw.length = sz)
    (kx : Nat) (ax : Int) (alx : Align) (kdx : AllocationKind) (dx dm dy : Bytes) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (px py : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      TypedBeside pre kx none pt v pv → TypedBeside pre kx none pt w pw →
      pre[kx]? = some ⟨(dx ++ (pv ++ (dm ++ (pw ++ dy)))).toArray, ax, alx, kdx, true, ()⟩ →
      px = ax + dx.length → py = ax + (dx.length + sz + dm.length) →
      LocalAddr px al sz → LocalAddr py al sz →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨(dx ++ (pw ++ (dm ++ (pv ++ dy)))).toArray, ax, alx, kdx, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx px).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx py).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (MemSwap.mem_swap ns pt sz al sz) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out px py hk hslot hr h0 h1 h2 hv0 hw0 hX hpx hpy hax hay hrx
  subst hk hpx hpy
  have hv := hv0.self
  have hw := hw0.self
  have hv' := hv0.set_self ⟨(dx ++ (pw ++ (dm ++ (pw ++ dy)))).toArray, ax, alx, kdx, true, ()⟩
  clear hv0 hw0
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
  have ht1 : pw.take pv.length = pw := List.take_of_length_le (by omega)
  have ht2 : pw.drop pv.length = [] := List.drop_eq_nil_of_le (by omega)
  have ht3 : pv.drop pw.length = [] := List.drop_eq_nil_of_le (by omega)
  -- facts about lists, not about numbers: the executor simplifies with them
  have hD : ((dx.length : Int) + pv.length + dm.length).toNat = dx.length + (pv.length + dm.length) := by omega
  have t1 : ∀ l : Bytes, List.drop ((dx.length : Int) + pv.length + dm.length).toNat (dx ++ (pv ++ (dm ++ l))) = l := fun l => by
    have : ((dx.length : Int) + pv.length + dm.length).toNat = (dx ++ (pv ++ dm)).length := by simp only [List.length_append]; omega
    rw [this, show dx ++ (pv ++ (dm ++ l)) = (dx ++ (pv ++ dm)) ++ l by simp only [List.append_assoc], List.drop_left]
  have t2 : ∀ l : Bytes, List.drop ((dx.length : Int) + pv.length + dm.length).toNat (dx ++ (pw ++ (dm ++ l))) = l := fun l => by
    have : ((dx.length : Int) + pv.length + dm.length).toNat = (dx ++ (pw ++ dm)).length := by simp only [List.length_append]; omega
    rw [this, show dx ++ (pw ++ (dm ++ l)) = (dx ++ (pw ++ dm)) ++ l by simp only [List.append_assoc], List.drop_left]
  have t4 : ∀ l : Bytes, List.take ((dx.length : Int) + pv.length + dm.length).toNat (dx ++ (pw ++ (dm ++ l))) = dx ++ (pw ++ dm) := fun l => by
    have : ((dx.length : Int) + pv.length + dm.length).toNat = (dx ++ (pw ++ dm)).length := by simp only [List.length_append]; omega
    rw [this, show dx ++ (pw ++ (dm ++ l)) = (dx ++ (pw ++ dm)) ++ l by simp only [List.append_assoc], List.take_left]
  have t5 : ∀ l : Bytes, List.drop (((dx.length : Int) + pv.length + dm.length).toNat + pv.length) (dx ++ (pw ++ (dm ++ (pw ++ l)))) = l := fun l => by
    have : ((dx.length : Int) + pv.length + dm.length).toNat + pv.length = (dx ++ (pw ++ (dm ++ pw))).length := by simp only [List.length_append]; omega
    rw [this, show dx ++ (pw ++ (dm ++ (pw ++ l))) = (dx ++ (pw ++ (dm ++ pw))) ++ l by simp only [List.append_assoc], List.drop_left]
  clear hD
  minirust_facts
  simp only [soloMachine, callFrame2, ptrBytes, List.append_assoc] at *
  minirust_run 24 then minirust_return_unit

end MiniRust.Library
