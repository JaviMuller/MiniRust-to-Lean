import SB0023.Min

/-! # SB-0023: `get_min_rest` of one tree -/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem min_one {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Min.Names} (hb : Min.Body prog ns) (hp : Min.Ptrs fp ns)
    (hL : VecLenTo o prog gp fp vp ns.Vec_len 40 trR) (hM : VecRemove0To o prog gp fp vp ns.Vec_remove treeTy 40 trR)
    {nV : VecNew.Names} (bV : VecNew.Body prog nV 8) (pV : VecNew.Ptrs fp nV) (eV : nV.Vec_new = ns.Vec_new)
    (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) (t : Tr) : MinTakes o prog gp fp vp ns [t] := by
  intro pre c b1 hH hN hh k r raddr x0 x1 acc cf callers nb ub ch out hk hslot hr h0 h1
  subst hk
  rw [getMinRest]
  obtain ⟨⟨qL, hqL⟩, lsL, blL, stL, hfL, hL⟩ := hL
  obtain ⟨⟨qM, hqM⟩, lsM, blM, stM, hfM, hM⟩ := hM
  have fV := bV.Vec_new; have qV := pV.Vec_new; rw [eV] at fV qV
  have sV := vecNew_summary o prog gp fp vp nV 8 bV pV (by simp [ElemAlign])
  have hv0 : (vecHdr 0 (vecPtr 8 none) 0 : Bytes) = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 8 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  rw [hv0] at sV
  clear bV pV
  own_init
  have hM1 := hM t []
  clear hM
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, hrl, hR, hR'⟩ := hslot.elim64
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqL hfL hqM hfM fV qV
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has List.mem_cons_self
  have hL1 := hL _ _ _ _ hv
  clear hL hv
  name24 (o.has List.mem_cons_self) with t1
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one] at hL1
  bytes_norm at t1 o hL1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hL1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [MiniRust.fn2]
  own_argsL 3 [(forestV [t], _)] []
  minirust_call_h (hM1 _ _ _ q1 q2 q3) entering 3
  own_back_remove bs w
  name40 (o.has List.mem_cons_self) with t3
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t4
  bytes_norm at t3 t4 o ⊢
  own_to [VecNew.Vec_new]
  minirust_call' sV entering 1
  norm_goal
  bytes_norm at ⊢
  replace o := own_new o
  rw [hv0] at o
  obtain ⟨_, t5⟩ := forest_typed (o.has List.mem_cons_self)
  replace o := Own.front o (es := [_]) (fs := [_])
  replace o := own_pair o
  bytes_norm at t5 o ⊢
  obtain ⟨_, tp⟩ := pair_typed t3 t5 rfl rfl
  bytes_norm at tp ⊢
  replace o := Own.front o (es := [_]) (fs := [])
  own_drop hD 1 at 4 7
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
