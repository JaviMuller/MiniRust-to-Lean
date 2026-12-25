import MiniRustLean.Library.Memory.BoxNew
import MiniRustLean.Proof.CallHeapSplit
import MiniRustLean.Proof.ClosureCall
import SB0002.Base
import SB0002.Len
import SB0002.Values

/-! SB-0002: `Rope::concat`, a left rope that is not empty. -/

namespace MiniRust.VGTest.SB0002
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV FV StructV FieldsV GoodV evalR boxPtrTy)
open scoped MiniRust.Simps.Known
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (refine TypedH.at (X := ?X) ?h ?_; (case h => assumption); heap_in; done))

/-- The library's functions that `concat` calls. -/
structure CatLib (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (gp : Map GlobalName (ThinPointer BasicProvenance)) (ns : Cat.Names)
    (nL : Len.Names) (nI : OptBoxIsNone.Names) (nX : BoxNew.Names) (nV : VecNew.Names) : Prop where
  bL : Len.Body prog nL
  pL : Len.Ptrs fp nL
  eL : nL.Rope_str_len = ns.Rope_str_len
  bI : OptBoxIsNone.Body prog nI 48
  pI : OptBoxIsNone.Ptrs fp nI
  eI : nI.Option_is_none = nL.Option_is_none
  bX : BoxNew.Body prog nX 48 ropeTy 48
  pX : BoxNew.Ptrs fp nX
  eX : nX.Box_new = ns.Box_new
  bV : VecNew.Body prog nV 1
  pV : VecNew.Ptrs fp nV
  eV : nV.Vec_new = ns.Vec_new
  g0 : ∃ (ag : Int) (kg : Nat), List.lookup nX.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩ ∧ 0 < ag ∧ ag < U64_MOD

/-- **`Rope::concat`** of a left rope that is not empty. -/
theorem cat_some {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Cat.Names} {nL nI nX nV} (lib : CatLib prog fp gp ns nL nI nX nV)
    (hb : Cat.Body prog ns) (hp : Cat.Ptrs fp ns)
    {a b : T} (ha : Ok a) (hbk : Ok b) (hA : a.len ≠ 0)
    {pre : List Allocation} {c : List Nat} {b1 b2 : Bytes} (hH : Holds pre [(ropeR a, b1), (ropeR b, b2)] c) (hN : c.Nodup)
    (hh : ∀ i ∈ c, ∀ a, pre[i]? = some a → a.kind = .Heap) (r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String)
    (hslot : RetSlot pre r raddr 48 8) (hr : LocalAddr raddr 8 48) (h0 : LocalAddr x0 8 48) (h1 : LocalAddr x1 8 48) (h2 : LocalAddr x2 8 48) :
    Reaches o (CallExitO prog gp fp vp c pre r raddr (fun bs es => es = [(ropeR (a.cat b), bs)]) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 48 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨b1.toArray, x1, 8, .Stack, true, ()⟩, ⟨b2.toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (Cat.Rope_concat ns) 17 pre.length x0 x1 x2 nb ub r raddr :: cf :: callers) out ch) := by
  have o0 := Own.start hN hH hh
  obtain ⟨ca, _, -, -, r1, cb, _, -, -, r2, -⟩ := hH
  have l1 := ropeR_length r1
  have l2 := ropeR_length r2
  obtain ⟨v1, t1⟩ := ropeR_typed r1 ha
  obtain ⟨v2, t2⟩ := ropeR_typed r2 hbk
  obtain ⟨bL, pL, eL, bI, pI, eI, bX, pX, eX, bV, pV, eV, ag, kg, g1, g2, g3⟩ := lib
  have fL := bL.Rope_str_len; have qL := pL.Rope_str_len; rw [eL] at fL qL
  have fX := bX.Box_new; have qX := pX.Box_new; rw [eX] at fX qX
  have fV := bV.Vec_new; have qV := pV.Vec_new; rw [eV] at fV qV
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, hrl, hR, hR'⟩ := slot48 hslot
  have sL := fun L k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    len_summary o prog gp fp vp nL nI bL pL bI pI eI a ha (pre ++ L) _ ca (ropeR_append r1 L) k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (pre.length + 1) x1 .Stack
  have sV := vecNew_summary o prog gp fp vp nV 1 bV pV (by simp [ElemAlign])
  have sX1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    boxNew_summary o prog gp fp vp nX ropeTy 48 bX pX rfl (by decide) (by decide) ag kg g1 g2 g3 v1 _ l1 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have sX2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    boxNew_summary o prog gp fp vp nX ropeTy 48 bX pX rfl (by decide) (by decide) ag kg g1 g2 g3 v2 _ l2 pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, rfl⟩ := bytes48 l1
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28, z29, z30, z31, z32, z33, z34, z35, z36, z37, z38, z39, z40, z41, z42, z43, z44, z45, z46, z47, rfl⟩ := bytes48 l2
  have ht : a.isNil = false := by cases a with | nil => exact r1.elim | node => rfl
  have ht' : b.isNil = false := by cases b with | nil => exact r2.elim | node => rfl
  clear r1 r2
  have hal : ((a.len : Nat) : Int) < OBJECT_BYTES_SUP := by have := ha.2; rw [ha.1.len]; omega
  have hal0 : (0 : Int) ≤ (a.len : Nat) := by omega
  have hal1 : ((a.len : Nat) : Int) ≠ 0 := by omega
  have oT := fun (X : List Allocation) (p1 p2 : Bytes) (h : Own c pre X [(optR b, p2), (optR a, p1)]) =>
    Own.of_holds (fs := [(ropeR (a.cat b), vecHdr 0 (vecPtr 1 none) 0 ++ (p1 ++ (p2 ++ (u64Bytes a.len).toList)))]) h fun S hS => by
      obtain ⟨i, _, rfl, g1, g2, j, _, rfl, g3, g4, rfl⟩ := hS
      refine ⟨j ++ (i ++ []), by simpa using List.perm_append_comm, ?_⟩
      rw [T.cat, if_neg hA]
      exact holds_rope' ⟨j, _, rfl, g3, g4, i, _, rfl, g1, g2, holds_vecNew (es := []) rfl⟩
  generalize ((a.len : Nat) : Int) = W at *
  simp only [u64Bytes, List.toList_toArray] at sL
  have hrc : r ∉ c := fun h => by have := hh r h _ hR; cases this
  minirust_facts
  simp only [callFrame2, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to [Len.Rope_str_len]
  minirust_call' (sL _) entering 2
  check_ok
  norm_goal
  simp only [soloMachine, ptrBytes]
  minirust_steps_to [BoxNew.Box_new]
  minirust_call_h sX1 entering 2
  check_ok
  obtain ⟨k1, a1, hkn, ⟨bh1, -⟩, J1, acc1, c1, hcj, hpost, rfl⟩ := hexit
  have o1 := Own.box' (o0.step (Y := _) (fun i hi => ?hk2) ?hs2) ?hr2 (x := ?xb1) ?hx3 ?hx4 rfl ht ?hkk hkn bh1 ?hkl hcj hpost
  case hkk => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
  case hkl => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
  case hs2 => (refine SameHeap.trans (Y := pre ++ []) (by rw [List.append_nil]; exact .refl _) ?_; same_heap)
  case hk2 => exact List.getElem?_append_left hi
  case hr2 => omega
  case hx3 => minirust_lookup; rfl
  case hx4 => rfl
  split_new hcj hpost hkn
  norm_exit at o1
  norm_goal
  pos_canon hkn a1
  subst hkn
  obtain ⟨_, _, _⟩ := id bh1
  simp only [soloMachine, ptrBytes]
  replace o1 := o1.front (es := [(optR a, _)]) (fs := [])
  minirust_steps_to [BoxNew.Box_new]
  minirust_call_h sX2 entering 2
  check_ok
  obtain ⟨k2, a2, hkn, ⟨bh2, -⟩, J2, acc2, c2, hcj, hpost, rfl⟩ := hexit
  have o2 := Own.box' (o1.step (Y := _) (fun i hi => ?hk2) ?hs2) ?hr2 (x := ?xb2) ?hx3 ?hx4 rfl ht' ?hkk hkn bh2 ?hkl hcj hpost
  case hkk => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
  case hkl => (first | with_reducible rfl | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] <;> omega))
  case hs2 => same_heap
  case hk2 => rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  case hr2 => omega
  case hx3 => minirust_lookup; rfl
  case hx4 => rfl
  split_new hcj hpost hkn
  norm_exit at o2
  norm_goal
  pos_canon hkn a2
  subst hkn
  obtain ⟨_, _, _⟩ := id bh2
  simp only [soloMachine, ptrBytes]
  hide_own o2
  minirust_steps_to [VecNew.Vec_new]
  minirust_call' sV entering 1
  check_ok
  norm_goal
  simp only [soloMachine, vecHdr, vecPtr, vecAddr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast, Nat.cast_zero, Nat.cast_one]
  minirust_run 60
  at_exit
  show_own o2
  replace o2 := oT _ _ _ o2
  simp only [vecHdr, vecPtr, vecAddr, optPtrBytes, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, Int.toNat_natCast, Nat.cast_zero, Nat.cast_one,
    Int.zero_add, Int.toNat_zero, Int.toNat_one, Int.reduceToNat, Nat.reduceMod, Nat.reduceDiv, UInt8.reduceOfNat] at o2
  own_return o2 hR hrl

end MiniRust.VGTest.SB0002
