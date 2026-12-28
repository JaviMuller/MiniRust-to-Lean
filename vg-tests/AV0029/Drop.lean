import AV0029.Calls2
/-! `drop_in_place::<Vec<u64>>` on the table. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option linter.unusedVariables false

/-- What the drop of the elements needs: `u64` has no drop glue. -/
def SliceNop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (n : FnName) : Prop :=
  ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (m : Int) (d : Bytes),
    VecBuf 8 8 pre cap p d → 0 ≤ m → m ≤ cap → DropsSliceTo o prog gp fp vp n (vecPtr 8 p) m pre pre

theorem kDrop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : DropVec.Names)
    (hb : DropVec.Body prog ns 8 8) (hp : DropVec.Ptrs fp ns) (hs : SliceNop o prog gp fp vp ns.ptr_drop_in_place_103)
    (kx : Nat) (ax : Int) (kb : Nat) (ab N : Int) (d : Bytes) (hd : (d.length : Int) = 8 * N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (hax : LocalAddr ax 8 24) (hN0 : 0 < N) (hkk : kx ≠ kb) :
    ∀ (pre : List Allocation) (k0 k1 : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨hdr kb ab N, ax, 8, .Stack, true, ()⟩ →
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      Reaches o (CallExitZ prog gp fp vp (pre.set kb ⟨d.toArray, ab, 8, .Heap, false, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := DropVec.ptr_drop_in_place ns 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨1, none⟩
                 next_block := ⟨5⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 x0 x1 acc cf callers nb ub c out h0 h1 hx0 hx1 hX hB
  subst h0 h1
  have hV : VecBuf 8 8 pre N.toNat (some (kb, ab)) d := vecBuf_of hd (by omega) hN1 hab hB
  have hX' : pre[kx]? = some ⟨(([] : Bytes) ++ vecHdr N.toNat (vecPtr 8 (some (kb, ab))) N ++ []).toArray, ax, 8, .Stack, true, ()⟩ := by
    rw [show ((N.toNat : Nat) : Int) = N by omega]; simpa [hdr, vecPtr] using hX
  have hD := dropVec o prog gp fp vp ns 8 8 hb hp (by omega) (by omega) (by unfold ElemAlign; omega) kx ax .Stack .Stack [] [] [] [] pre pre
    (some (kb, ab)) N.toNat N d hX' hX' rfl rfl rfl ⟨hax.1, hax.2.1, by simpa using hax.2.2⟩ (by rintro _ _ ⟨⟩; exact hkk) (by omega) (by omega)
    hV (hs pre _ _ _ _ hV (by omega) (by omega))
  obtain ⟨-, hlen, f, ls, bl, st, hf, hin, hc⟩ := hD
  have hff : f = DropVec.ptr_drop_in_place ns 8 8 := by
    have h1 : prog.functions.get? ns.ptr_drop_in_place = some f := hin
    have h2 : prog.functions.get? ns.ptr_drop_in_place = some (DropVec.ptr_drop_in_place ns 8 8) := hb.ptr_drop_in_place
    exact Option.some.inj (h1.symm.trans h2)
  have h := hc [] _ x0 x1 acc cf callers nb ub c out rfl hx0 hx1
  subst hff
  have hst : st = 5 := by
    have h := congrArg (fun g : Function => g.start.id) hf
    exact h.symm
  subst hst
  simpa [vecFree, dropFrame1] using h
end AV0029
