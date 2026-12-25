import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Library.Vec.ToVec1
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.TypedAppend
import SB0002.Base
import SB0002.Values

/-! SB-0002: `Rope::clone`, the bytes and the return. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- **`Vec<u8>::clone`** from its library summaries. -/
theorem clonesVec {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} (ns : VecClone1.Names) (M : Int)
    (hb : VecClone1.Body prog ns (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 M) (hp : VecClone1.Ptrs fp ns) (hM : OBJECT_BYTES_SUP ≤ M) :
    ClonesVec o prog gp fp vp ns.Vec_clone (callFrame1 (VecClone1.Vec_clone ns (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 M) 8) := by
  intro v pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd b dr ids hv hk hslot hr h0 h1 hV hX hax hkr
  obtain ⟨cap, p, d, ids', hle, hB, rfl, rfl, hs⟩ := Rep.vec_iff.mp hV
  obtain ⟨rfl, hd, hu⟩ := seq_byte.mp hs
  rw [Nat.one_mul] at hd
  have hax' : BoxAddr ax (([] : Bytes).length + 24 + dr.length) := by simpa using hax
  rcases v with _ | ⟨y, v⟩
  · have := vecClone1_zero_summary o prog gp fp vp ns (.Int ⟨.Unsigned, 1⟩) 1 M hb hp (by decide) (by decide) rfl pre k r raddr x0 x1 acc cf callers nb ub c out
      kx ax kd [] dr p cap d hk hslot hr h0 h1 (by simpa using hX) (by simp) hax' hkr hB
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero] at this
    refine Reaches.mono this ?_ fun _ _ h => h
    rintro m ⟨J, acc', c', hJ, rfl⟩
    refine ⟨vecHdr 0 (vecPtr 1 none) 0, _, _, _, _, rfl, ?_, rfl⟩
    obtain ⟨p, hL, hH⟩ := LeftOwn.dead (X := pre.set r ⟨(vecHdr 0 (vecPtr 1 none) 0).toArray, raddr, 8, .Stack, true, ()⟩) hJ
    exact ⟨p, hL, holds_vecNew hH⟩
  · obtain ⟨n, hn⟩ : ∃ n, n = (y :: v).length := ⟨_, rfl⟩
    have hn0 : 0 < n := by rw [hn]; simp
    rw [← hn] at hle hX hd hv
    rcases p with _ | ⟨kb, ab⟩
    · have := hB.1; omega
    have := vecClone1_summary o prog gp fp vp ns (.Int ⟨.Unsigned, 1⟩) 1 M hb hp (by decide) (by decide) rfl (n : Int) (by omega) (by omega) (by omega)
      pre k r raddr x0 x1 acc cf callers nb ub c out kx ax kd [] dr kb ab cap d hk hslot hr h0 h1 (by simpa using hX) (by simp) hax' hkr hB (by omega)
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero, Nat.cast_one, Int.one_mul, Int.toNat_natCast] at this
    refine Reaches.mono this ?_ fun _ _ h => h
    rintro m ⟨kn, an, hkn, ⟨-, g1, g2, -⟩, J, acc', c', hJ, hpost, rfl⟩
    rw [hd] at hpost
    have hR : vecR (y :: v) (pre.set r ⟨(vecHdr n (ptrBytes kn an) n).toArray, raddr, 8, .Stack, true, ()⟩ ++ J) [kn] (vecHdr n (ptrBytes kn an) n) := by
      refine Rep.vec_iff.mpr ⟨n, some (kn, an), (y :: v).flatMap u8B, [], by omega, ⟨hn0, by omega, hpost, ⟨by omega, g1, ?_⟩, ?_⟩, by rw [hn]; rfl, rfl,
        seq_byte.mpr ⟨rfl, List.take_of_length_le ?_, hu⟩⟩
      · rw [bytes_length, ← hn]; omega
      · rw [bytes_length, ← hn]; omega
      · rw [bytes_length]; omega
    refine ⟨vecHdr n (ptrBytes kn an) n, _, _, _, _, rfl, LeftOwn.one (by simpa using hJ) (by simpa [hk] using hkn) (vecR_good _) hR fun a ha => ?_, rfl⟩
    rw [hpost] at ha; cases ha; rfl


open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy optBoxTy)
open scoped MiniRust.Simps.Known


local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))


theorem vecR_app {v : List Int} {A : List Allocation} {ids : List Nat} {b : Bytes} (h : vecR v A ids b) (L : List Allocation) : vecR v (A ++ L) ids b :=
  (vecR_good v).local_ _ _ _ _ (fun k hk => List.getElem?_append_left ((vecR_good v).bound _ _ _ h k hk)) h
theorem vecR_len {v : List Int} {A : List Allocation} {ids : List Nat} {b : Bytes} (h : vecR v A ids b) : b.length = 24 := by
  obtain ⟨cap, pv, rfl, -⟩ := vecR_hdr h
  rcases pv with _ | ⟨_, _⟩ <;> simp [vecHdr, vecPtr, ptrBytes, u64Bytes_size]
theorem cells24 {l : Bytes} (h : l.length = 24) : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
    l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

/-- **From block 11 to the return**: the `Vec` is copied, the rope is built. -/
theorem clo_end {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Clo.Names} (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    {nX} (lib : CloLib prog gp fp ns nX) {l r' : T} {v : List Int} {w : Nat} (hO : Ok (.node l r' v w))
    {nC : VecClone1.Names} {Mx : Int} (bC : VecClone1.Body prog nC (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 Mx) (pC : VecClone1.Ptrs fp nC) (eC : nC.Vec_clone = ns.Vec_clone)
    (hC : ClonesVec o prog gp fp vp nC.Vec_clone (callFrame1 (VecClone1.Vec_clone nC (.Int ⟨.Unsigned, 1⟩) 1 1 1 1 Mx) 8))
    {pre : List Allocation} {b : Bytes} {ids : List Nat} (hT : ropeR (.node l r' v w) pre ids b)
    (r : Nat) (raddr : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind)
    (hX : pre[kx]? = some ⟨b.toArray, ax, 8, kd, true, ()⟩) (hax : BoxAddr ax 48)
    (hslot : RetSlot pre r raddr 48 8) (hr : LocalAddr raddr 8 48) (hkr : kx ≠ r)
    {M : Machine BasicMemory} (hM : At11 prog gp fp vp ns l r' pre kx ax cf callers nb ub r raddr out M) :
    Reaches o (CallExitO prog gp fp vp [] pre r raddr (fun bs es => es = [(ropeR (.node l r' v w), bs)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) M := by
  have fC := bC.Vec_clone; have qC := pC.Vec_clone; rw [eC] at fC qC
  minirust_open hb hp
  obtain ⟨cap, pv, pl, pr, il, ir, iv, rfl, ⟨c0, c1, a0, a1, n0, n1⟩, tl, tr, el, er, -, -, -, hTv⟩ := rope_bytes hT
  have hw : (w : Int) < OBJECT_BYTES_SUP := by have := hO.weight; have := hO.2; omega
  have hw0 : (0 : Int) ≤ w := by omega
  have hkx := List.lt_length_of_getElem?_some hX
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpv⟩ := vecPtr_eight pv
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hpr⟩ := optPtr_eight pl
  have hX0 := hX
  simp only [nodeB, vecHdr, hpv, hpr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX
  clear hT
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, hpr'⟩ := optPtr_eight pr
  simp only [hpr', List.cons_append, List.nil_append] at hX
  have hvl : v.length < OBJECT_BYTES_SUP := by
    have := hO.2
    rw [T.str] at this; split at this <;> omega
  have hax24 : BoxAddr ax (24 + (optPtrBytes pl ++ (optPtrBytes pr ++ (u64Bytes w).toList)).length) := by
    rw [show (24 + (optPtrBytes pl ++ (optPtrBytes pr ++ (u64Bytes w).toList)).length) = 48 by simp [optPtrBytes_length, u64Bytes_size]]; exact hax
  have sC := fun (E : List Allocation) (k' r'' : Nat) (raddr' x0' x1' : Int) (acc' : List Access) (cf' : StackFrame BasicMemory) (callers' : List (StackFrame BasicMemory))
      (nb' : BbName) (ub' : Option BbName) (c' : Nat) (out' : String) (e1 : (pre ++ E).length = k') (e2 : RetSlot (pre ++ E) r'' raddr' 24 8)
      (e3 : LocalAddr raddr' 8 24) (e4 : LocalAddr x0' 8 24) (e5 : LocalAddr x1' 8 8) (e6 : kx ≠ r'') =>
    hC v (pre ++ E) k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax kd _ _ iv hvl e1 e2 e3 e4 e5 (vecR_app hTv E)
      (by rw [List.getElem?_append_left hkx]; simpa only [nodeB] using hX0) hax24 e6
  clear hTv hX0
  obtain ⟨⟨x0, x1, a5, a12, a20, a21, a22, a23, a2, a3, a4⟩, ⟨b5, b12, b20, b21, b22, b23⟩, L, R, a10, a11, I, J, acc, c, ⟨h0, h1, h5, h12, h20, h21, h22, h23, h2, h3, h4⟩,
    ⟨l5, l12, l20, l21, l22, l23⟩, h10, h11, nI, nJ, oI, rfl⟩ := hM
  dsimp only at l5 l12 l20 l21 l22 l23 h0 h1 h5 h12 h20 h21 h22 h23 h2 h3 h4
  obtain ⟨tL, tR, lL, lR⟩ : (∃ w, TypedH (cloMem pre ⟨x0, x1, a5, a12, a20, a21, a22, a23, a2, a3, a4⟩ ⟨b5, b12, b20, b21, b22, b23⟩ kx ax L
        (I ++ ⟨R.toArray, a10, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx (ax + 32)).toArray, a11, 8, .Stack, true, ()⟩ :: J)) (optBoxTy 48 8) w L) ∧
      (∃ w, TypedH (cloMem pre ⟨x0, x1, a5, a12, a20, a21, a22, a23, a2, a3, a4⟩ ⟨b5, b12, b20, b21, b22, b23⟩ kx ax L
        (I ++ ⟨R.toArray, a10, 8, .Stack, true, ()⟩ :: ⟨(ptrBytes kx (ax + 32)).toArray, a11, 8, .Stack, true, ()⟩ :: J)) (optBoxTy 48 8) w R) ∧
      L.length = 8 ∧ R.length = 8 := by
    obtain ⟨S, h⟩ := oI
    obtain ⟨i, _, -, -, g1, j, _, -, -, g2, -⟩ := h.holds
    obtain ⟨p, e1, -⟩ := optR_ptr g1
    obtain ⟨q, e2, -⟩ := optR_ptr g2
    exact ⟨optR_typed g2, optR_typed g1, by have e : L = _ := e2; rw [e]; exact optPtrBytes_length _, by have e : R = _ := e1; rw [e]; exact optPtrBytes_length _⟩
  obtain ⟨vL, tL⟩ := tL
  obtain ⟨vR, tR⟩ := tR
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := cells8 l5
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, rfl⟩ := cells8 l12
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := cells8 l20
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, rfl⟩ := cells8 l21
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, rfl⟩ := cells8 l22
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, rfl⟩ := cells8 l23
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := cells8 lL
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := cells8 lR
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, hrl, hR, hR'⟩ := slot48 hslot
  have hvT := fun {X} {ids} {b} (h : vecR v X ids b) => vecR_typed h
  clear hC lib
  generalize hWe : (w : Int) = W at hX hw hw0 sC c0
  minirust_facts
  simp only [cloMem, cloFr, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at oI tL tR ⊢
  minirust_steps_to [VecClone1.Vec_clone]
  minirust_call_h (sC _) entering 2
  check_ok
  obtain ⟨bs, _, M, acc1, c1, rfl, hL, rfl⟩ := hexit
  have o1 := Own.after (Own.step oI (Y := _) (fun i hi => ?hk1) ?hs1) ?hr1 (x := ?x1) ?hx1 ?hx2 rfl hL
  case hs1 => same_heap
  case hk1 => rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  case hr1 => omega
  case hx1 => minirust_lookup; rfl
  case hx2 => rfl
  obtain ⟨J1, rfl, nJ1, p1, -, hH⟩ := hL.fresh
  clear hL
  obtain ⟨_, _, rfl, -, r1, rfl, rfl⟩ := hH
  norm_exit at o1 r1
  norm_goal
  simp only [soloMachine]
  have hb1 := vecR_len r1
  obtain ⟨vV, tV⟩ := vecR_typed r1
  clear r1
  have o2 := o1.of_holds (fs := [(ropeR (.node l r' v w), bs ++ (_ ++ (_ ++ (u64Bytes w).toList)))]) fun S hS => by
    obtain ⟨i, _, rfl, g1, g2, j, _, rfl, g3, g4, k, _, rfl, g5, g6, rfl⟩ := hS
    exact ⟨k ++ (j ++ (i ++ [])), by
      simp only [List.append_nil]
      exact (List.perm_append_comm_assoc _ _ _).trans ((List.perm_append_comm.append_left _).trans (List.perm_append_comm_assoc _ _ _)),
      holds_rope' ⟨k, _, rfl, g5, g6, j, _, rfl, g3, g4, i, _, rfl, g1, g2, rfl⟩⟩
  clear o1
  obtain ⟨vT, tT⟩ : ∃ w', TypedH _ ropeTy w' (bs ++ (_ ++ (_ ++ (u64Bytes w).toList))) := by
    obtain ⟨S, h⟩ := o2
    obtain ⟨i, _, -, -, g1, -⟩ := h.holds
    exact ropeR_typed g1 hO
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, rfl⟩ := cells24 hb1
  simp only [u64Bytes, hWe, List.toList_toArray, List.cons_append, List.nil_append] at tT o2
  minirust_run 5
  minirust_run 60
  at_exit
  own_return o2 hR hrl

end MiniRust.VGTest.SB0002
