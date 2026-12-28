import AV0029.Defs

/-! The calls of `solve_knapsack_unbounded` that read memory, for its types. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- `<[u64]>::len` of a slice that is a whole allocation. -/
theorem kLen (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : SliceLen.Names)
    (hb : SliceLen.Body prog ns Knap.c6 Knap.c7 Knap.c8) (hp : SliceLen.Ptrs fp ns)
    (ks : Nat) (a : Int) (S : Bytes) (n : Int) (hSn : (S.length : Int) = 8 * n) (hn : n < 1152921504606846976) (ha : LocalAddr a 8 S.length) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      pre[ks]? = some ⟨S.toArray, a, 8, .Heap, true, ()⟩ → ks ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes n) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (SliceLen.slice_len ns Knap.c6 Knap.c7 Knap.c8) 2 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1 hS hkr
  refine sliceLen_summary o prog gp fp vp ns Knap.c6 8 8 hb hp (by rfl) (by omega) (by unfold ElemAlign; omega) pre k r raddr x0 x1 acc cf callers nb ub c out
    (some (ks, a)) n.toNat n hk hslot hr h0 h1 (by omega) ?_ ?_
  · exact ⟨a, 8, .Heap, [], S, [], by simpa using hS, by omega, by simp, ha.1, ⟨by omega, ha.2.1, by simpa using ha.2.2⟩, by omega⟩
  · intro k a h; cases h; exact hkr

/-- The bytes of a `Vec<u64>` of capacity and length `N`. -/
def hdr (kb : Nat) (ab N : Int) : Array (AbstractByte BasicProvenance) := (vecHdr N (ptrBytes kb ab) N).toArray

theorem vecBuf_of {pre : List Allocation} {kb : Nat} {ab N : Int} {d : Bytes} (hd : (d.length : Int) = 8 * N) (hN : 0 < N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (h : pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩) :
    VecBuf 8 8 pre N.toNat (some (kb, ab)) d := ⟨by omega, by omega, h, hab, by omega⟩

/-- `Vec::<u64>::index`. -/
theorem kIndex (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : VecIndex.Names)
    (hb : VecIndex.Body prog ns Knap.c10 Knap.c11 Knap.c12) (hp : VecIndex.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kb : Nat) (ab N i : Int) (d : Bytes) (hd : (d.length : Int) = 8 * N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (hax : LocalAddr ax 8 24) (hi0 : 0 ≤ i) (hi1 : i < N) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨hdr kb ab N, ax, 8, .Stack, true, ()⟩ → kx ≠ r →
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndex.Vec_index ns Knap.c10 Knap.c11 Knap.c12
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hkr hB
  have := vecIndex_summary o prog gp fp vp ns Knap.c10 8 8 hb hp (by rfl) (by omega) (by omega) (by unfold ElemAlign; omega) pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    kx ax .Stack [] [] kb ab N.toNat N i d hk hslot hr h0 h1 h2
    (by rw [show ((N.toNat : Nat) : Int) = N by omega]; simpa [hdr, vecPtr] using hX) (by simp) ⟨hax.1, hax.2.1, by simpa using hax.2.2⟩ hkr
    (vecBuf_of hd (by omega) hN1 hab hB) (by omega) hi0 hi1
  simp only [List.length_nil, Int.natCast_zero, Int.add_zero, vecPtr] at this
  exact this

/-- `Vec::<u64>::index_mut`. -/
theorem kIndexMut (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : VecIndexMut.Names)
    (hb : VecIndexMut.Body prog ns Knap.c13 Knap.c14 Knap.c15) (hp : VecIndexMut.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kb : Nat) (ab N i : Int) (d : Bytes) (hd : (d.length : Int) = 8 * N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (hax : LocalAddr ax 8 24) (hi0 : 0 ≤ i) (hi1 : i < N) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨hdr kb ab N, ax, 8, .Stack, true, ()⟩ → kx ≠ r →
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndexMut.Vec_index_mut ns Knap.c13 Knap.c14 Knap.c15
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hX hkr hB
  have := vecIndexMut_summary o prog gp fp vp ns Knap.c13 8 8 hb hp (by rfl) (by omega) (by omega) (by unfold ElemAlign; omega) pre k r raddr x0 x1 x2 acc cf callers nb ub c out
    kx ax .Stack [] [] kb ab N.toNat N i d hk hslot hr h0 h1 h2
    (by rw [show ((N.toNat : Nat) : Int) = N by omega]; simpa [hdr, vecPtr] using hX) (by simp) ⟨hax.1, hax.2.1, by simpa using hax.2.2⟩ hkr
    (vecBuf_of hd (by omega) hN1 hab hB) (by omega) hi0 hi1
  simp only [List.length_nil, Int.natCast_zero, Int.add_zero, vecPtr] at this
  exact this

end AV0029
