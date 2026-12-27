import MiniRustStd.Memory.BoxNewUninit
import MiniRustStd.Vec.FromBoxD
import SB0023.Ins

/-! # SB-0023: `ins_tree` into the empty forest -/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ins_nil {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Ins.Names} (hb : Ins.Body prog ns) (hp : Ins.Ptrs fp ns)
    (hE : VecIsEmptyTo o prog gp fp vp ns.Vec_is_empty 40 trR) {nN : BoxNewUninitT.Names} (bN : BoxNewUninitT.Body prog nN 40 8 40 8) (pN : BoxNewUninitT.Ptrs fp nN)
    (eN : nN.Box_new_uninit = ns.Box_new_uninit) {ag : Int} {kg : Nat} (g1 : List.lookup nN.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩) (g2 : 0 < ag)
    (g3 : ag < U64_MOD) {nV : BoxIntoVecD.Names} (bV : BoxIntoVecD.Body prog nV 40 1 40 treeTy 8) (pV : BoxIntoVecD.Ptrs fp nV)
    (eV : nV.boxed_box_assume_init_into_vec_unsafe = ns.boxed_box_assume_init_into_vec_unsafe) (hD : DropsV o prog gp fp vp ns.ptr_drop_in_place 24 (forestV [])) (t : Tr) :
    InsTakes o prog gp fp vp ns t [] := by
  intro pre c b1 b2 hH hN hh k r raddr x0 x1 x2 acc cf callers nb ub ch out hk hslot hr h0 h1 h2
  subst hk
  rw [insTree]
  obtain ⟨⟨qE, hqE⟩, lsE, blE, stE, hfE, hE⟩ := hE
  have fN := bN.Box_new_uninit; have qN := pN.Box_new_uninit; rw [eN] at fN qN
  have fV := bV.boxed_box_assume_init_into_vec_unsafe; have qV := pV.boxed_box_assume_init_into_vec_unsafe; rw [eV] at fV qV
  have sN := boxNewUninitT_summary o prog gp fp vp nN 40 8 bN pN ag kg g1 g2 g3 (by simp [ElemAlign]) (by decide) (by decide)
  have sV := boxIntoVecD_summary o prog gp fp vp nV 40 1 40 treeTy bV pV (by decide) (by decide) (by decide) (by decide)
  clear bN pN bV pV
  own_init
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  have hR0 := hR
  simp only [FnIn, FnAt, Map.get?] at hqE hfE fN qN fV qV
  minirust_open hb hp
  obtain ⟨_, hv⟩ := o.has (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE1 := hE _ _ _ _ hv
  clear hE hv
  have hd := tree_length (o.has List.mem_cons_self)
  obtain ⟨_, t1⟩ := tree_typed (o.has List.mem_cons_self)
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39, rfl⟩ := bytes40 hd
  name24 (o.has (List.mem_cons_of_mem _ List.mem_cons_self)) with t2
  bytes_norm at t1 t2 o hE1 ⊢
  own_to [MiniRust.refFn]
  minirust_call' hE1 entering 2
  norm_goal
  bytes_norm at ⊢
  own_to [BoxNewUninitT.Box_new_uninit]
  own_call o 1
  minirust_call_h sN entering 1
  obtain ⟨k1, a1, hkn, ⟨e1, e2, e3, -⟩, J1, acc1, c1, hcj, hpost, rfl⟩ := hexit
  replace o := Own.newCell o ?hr2 (x := ?xb1) ?hx3 ?hx4 rfl ?hkk hkn ?hkl hcj hpost
  case hkk => simp only [List.length_append, List.length_cons, List.length_nil]
  case hkl => with_reducible rfl
  case hr2 => omega
  case hx3 => minirust_lookup; rfl
  case hx4 => rfl
  split_new hcj hpost hkn
  norm_exit at o
  norm_goal
  pos_canon hkn a1
  subst hkn
  bytes_norm at o ⊢
  replace o := Own.store o [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39]
  norm_exit at o
  own_to [BoxIntoVecD.boxed_box_assume_init_into_vec_unsafe]
  own_call o 2
  have hk1 := (o.has List.mem_cons_self).choose_spec.2
  minirust_call' (sV _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1 [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36, m37, m38, m39]) entering 2
  norm_goal
  bytes_norm at ⊢
  replace o := Own.vecOne (by decide) trR_good (x := t) ⟨e1, e2, e3⟩ rfl o
  replace o := Own.front o (es := [_]) (fs := [])
  obtain ⟨_, t5⟩ := forest_typed (o.has (List.mem_cons_of_mem _ List.mem_cons_self))
  have h1 : (u64Bytes 1).toList = [.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  simp only [vecHdr, h1] at t5 o ⊢
  bytes_norm at t5 o ⊢
  own_drop hD 2 at 4 4
  own_run 60
  own_end

end MiniRust.VGTest.SB0023
