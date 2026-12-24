import AV0002.Base

/-! AV-0002: the execution of the rounds, one theorem per path between two loop heads. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- An entry of the row while `dist[u]` is `INF`: nothing happens. -/
theorem row_inf (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i48 ∧ i48 < i54)
    (h12 : RetSlot P (k + 3) x12 0 1) (h59 : RetSlot P (k + 12) x59 8 8) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8)
    (a12 : LocalAddr x12 1 0) (a59 : LocalAddr x59 8 8) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a5 : LocalAddr x5 8 24) (a48 : LocalAddr x48 8 8) (a54 : LocalAddr x54 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h48 : P[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩)
    (h54 : P[i54]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] = 9223372036854775807) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i54]? = some ⟨(ptrBytes kr (ar + 16 * (j + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, hord48, hord54⟩ := hord
  have hlen : i54 < P.length := (List.getElem?_eq_some_iff.mp h54).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq59, hq59'⟩ := h59.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq140, hq140'⟩ := h140.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq141, hq141'⟩ := h141.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq75, hq75'⟩ := h75.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq85, hq85'⟩ := h85.elim16
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  have Lu := buf_load' (sp := sp) hu
  have Lv := buf_load' (sp := sp) hv
  have L1 := row_load1 (sp := rsp) hj
  have L2 := row_load2 (sp := rsp) hj
  rw [show 16 * (j : Int) + 8 = ar + 16 * (j : Int) + 8 - ar by omega] at L2
  obtain ⟨hiu0, hiu1⟩ := (hI _ (List.getElem_mem hu)).bounds
  obtain ⟨hiv0, hiv1⟩ := (hI _ (List.getElem_mem hv)).bounds
  obtain ⟨m, hm⟩ : ∃ m, es.length = j + (m + 1) := ⟨es.length - j - 1, by omega⟩
  have S0 := row_sliceRef hR (j := j) (m := m) (by omega)
  have e54 : ar + 16 * (j : Int) + ((16 : Nat) : Int) * ((m : Int) + 1) = ar + 16 * (es.length : Int) := by push_cast; omega
  have hN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIterNext_some o prog gp fp vp ns.SliceIterNext _ 16 8 h_SliceIterNext p_SliceIterNext rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i54 x54 .Stack [] [] kr (ar + 16 * j) m
  have hX := fun (v : Nat) (hv : v < Ds.length) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex _ 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap Ds.length v (i64Data Ds ++ sp)
  simp only [e54] at hN
  have gU : Ds[u]! = Ds[u] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have gV : Ds[es[j].1]! = Ds[es[j].1] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hv]
  generalize Ds[u] = du at *
  generalize Ds[es[j].1] = dv at *
  generalize hE1 : es[j].1 = v at *
  generalize hE2 : es[j].2 = w at *
  generalize hbD : i64Data Ds ++ sp = bD at *
  generalize hbR : rowData es ++ rsp = bR at *
  generalize hnD : Ds.length = n at *
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at Lu Lv L2
  simp only [u64Bytes] at L1
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, Nat.cast_ofNat] at hN hX h5 h48 h54 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 23 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h59, h75, h85, h140, h141, sh_of h54 rfl]
  · rw [show ar + 16 * ((j : Int) + 1) = ar + 16 * (j : Int) + 16 by omega]
    look
  · repeat (first | assumption | refine VecBuf.append ?_ _ | refine VecBuf.set_ne ?_ (by omega))

/-- An entry that does not lower the distance. -/
theorem row_keep (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i48 ∧ i48 < i54)
    (h12 : RetSlot P (k + 3) x12 0 1) (h59 : RetSlot P (k + 12) x59 8 8) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8)
    (a12 : LocalAddr x12 1 0) (a59 : LocalAddr x59 8 8) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a5 : LocalAddr x5 8 24) (a48 : LocalAddr x48 8 8) (a54 : LocalAddr x54 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h48 : P[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩)
    (h54 : P[i54]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] ≠ 9223372036854775807) (hadd : -9223372036854775808 ≤ Ds[u] + es[j].2 ∧ Ds[u] + es[j].2 < 9223372036854775808) (hge : Ds[es[j].1] ≤ Ds[u] + es[j].2) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i54]? = some ⟨(ptrBytes kr (ar + 16 * (j + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, hord48, hord54⟩ := hord
  have hlen : i54 < P.length := (List.getElem?_eq_some_iff.mp h54).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq59, hq59'⟩ := h59.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq140, hq140'⟩ := h140.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq141, hq141'⟩ := h141.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq75, hq75'⟩ := h75.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq85, hq85'⟩ := h85.elim16
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  have Lu := buf_load' (sp := sp) hu
  have Lv := buf_load' (sp := sp) hv
  have L1 := row_load1 (sp := rsp) hj
  have L2 := row_load2 (sp := rsp) hj
  rw [show 16 * (j : Int) + 8 = ar + 16 * (j : Int) + 8 - ar by omega] at L2
  obtain ⟨hiu0, hiu1⟩ := (hI _ (List.getElem_mem hu)).bounds
  obtain ⟨hiv0, hiv1⟩ := (hI _ (List.getElem_mem hv)).bounds
  obtain ⟨hadd1, hadd2⟩ := hadd
  obtain ⟨hiw0, hiw1⟩ : -9223372036854775808 ≤ es[j].2 ∧ es[j].2 < 9223372036854775808 := ⟨by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, es.length = j + (m + 1) := ⟨es.length - j - 1, by omega⟩
  have S0 := row_sliceRef hR (j := j) (m := m) (by omega)
  have e54 : ar + 16 * (j : Int) + ((16 : Nat) : Int) * ((m : Int) + 1) = ar + 16 * (es.length : Int) := by push_cast; omega
  have hN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIterNext_some o prog gp fp vp ns.SliceIterNext _ 16 8 h_SliceIterNext p_SliceIterNext rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i54 x54 .Stack [] [] kr (ar + 16 * j) m
  have hX := fun (v : Nat) (hv : v < Ds.length) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex _ 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap Ds.length v (i64Data Ds ++ sp)
  simp only [e54] at hN
  have gU : Ds[u]! = Ds[u] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have gV : Ds[es[j].1]! = Ds[es[j].1] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hv]
  generalize Ds[u] = du at *
  generalize Ds[es[j].1] = dv at *
  generalize hE1 : es[j].1 = v at *
  generalize hE2 : es[j].2 = w at *
  generalize hbD : i64Data Ds ++ sp = bD at *
  generalize hbR : rowData es ++ rsp = bR at *
  generalize hnD : Ds.length = n at *
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at Lu Lv L2
  simp only [u64Bytes] at L1
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, Nat.cast_ofNat] at hN hX h5 h48 h54 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX v hv) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 23 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h59, h75, h85, h140, h141, sh_of h54 rfl]
  · rw [show ar + 16 * ((j : Int) + 1) = ar + 16 * (j : Int) + 16 by omega]
    look
  · repeat (first | assumption | refine VecBuf.append ?_ _ | refine VecBuf.set_ne ?_ (by omega))

/-- An entry that lowers the distance. -/
theorem row_relax (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i48 ∧ i48 < i54)
    (h12 : RetSlot P (k + 3) x12 0 1) (h59 : RetSlot P (k + 12) x59 8 8) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8)
    (a12 : LocalAddr x12 1 0) (a59 : LocalAddr x59 8 8) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a5 : LocalAddr x5 8 24) (a48 : LocalAddr x48 8 8) (a54 : LocalAddr x54 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h48 : P[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩)
    (h54 : P[i54]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] ≠ 9223372036854775807) (hadd : -9223372036854775808 ≤ Ds[u] + es[j].2 ∧ Ds[u] + es[j].2 < 9223372036854775808) (hlt : Ds[u] + es[j].2 < Ds[es[j].1]) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i54]? = some ⟨(ptrBytes kr (ar + 16 * (j + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds.set es[j].1 (Ds[u] + es[j].2)) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, hord48, hord54⟩ := hord
  have hlen : i54 < P.length := (List.getElem?_eq_some_iff.mp h54).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq59, hq59'⟩ := h59.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq140, hq140'⟩ := h140.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq141, hq141'⟩ := h141.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq75, hq75'⟩ := h75.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq85, hq85'⟩ := h85.elim16
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  have Lu := buf_load' (sp := sp) hu
  have Lv := buf_load' (sp := sp) hv
  have L1 := row_load1 (sp := rsp) hj
  have L2 := row_load2 (sp := rsp) hj
  rw [show 16 * (j : Int) + 8 = ar + 16 * (j : Int) + 8 - ar by omega] at L2
  obtain ⟨hiu0, hiu1⟩ := (hI _ (List.getElem_mem hu)).bounds
  obtain ⟨hiv0, hiv1⟩ := (hI _ (List.getElem_mem hv)).bounds
  obtain ⟨hadd1, hadd2⟩ := hadd
  obtain ⟨hiw0, hiw1⟩ : -9223372036854775808 ≤ es[j].2 ∧ es[j].2 < 9223372036854775808 := ⟨by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, es.length = j + (m + 1) := ⟨es.length - j - 1, by omega⟩
  have S0 := row_sliceRef hR (j := j) (m := m) (by omega)
  have e54 : ar + 16 * (j : Int) + ((16 : Nat) : Int) * ((m : Int) + 1) = ar + 16 * (es.length : Int) := by push_cast; omega
  have hN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIterNext_some o prog gp fp vp ns.SliceIterNext _ 16 8 h_SliceIterNext p_SliceIterNext rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i54 x54 .Stack [] [] kr (ar + 16 * j) m
  have hX := fun (v : Nat) (hv : v < Ds.length) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex _ 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap Ds.length v (i64Data Ds ++ sp)
  have hXm := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndexMut_summary o prog gp fp vp ns.VecIndexMut _ 8 8 h_VecIndexMut p_VecIndexMut rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap Ds.length es[j].1 (i64Data Ds ++ sp)
  have hbs := buf_set8 (sp := sp) (ys := Ds) (k := es[j].1) hv (Ds[u] + es[j].2)
  have hbl : (i64Data (Ds.set es[j].1 (Ds[u] + es[j].2)) ++ sp).length = (i64Data Ds ++ sp).length := by simp only [List.length_append, i64Data_length, List.length_set]
  simp only [e54] at hN
  have gU : Ds[u]! = Ds[u] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  have gV : Ds[es[j].1]! = Ds[es[j].1] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hv]
  generalize Ds[u] = du at *
  generalize Ds[es[j].1] = dv at *
  generalize hE1 : es[j].1 = v at *
  generalize hE2 : es[j].2 = w at *
  generalize hbD : i64Data Ds ++ sp = bD at *
  generalize hbR : rowData es ++ rsp = bR at *
  generalize hnD : Ds.length = n at *
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at Lu Lv L2
  simp only [u64Bytes] at L1
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, Nat.cast_ofNat] at hN hX hXm h5 h48 h54 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX v hv) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 (hX u hu) entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndexMut.Vec_index_mut]
  minirust_call2 hXm entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 23 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h59, h75, h85, h140, h141, sh_of h54 rfl, sh_buf hKd (by first | exact hbl | (simp only [List.length_set]; done))]
  · rw [show ar + 16 * ((j : Int) + 1) = ar + 16 * (j : Int) + 16 by omega]
    look
  · repeat (refine VecBuf.append ?_ _)
    repeat (refine VecBuf.set_ne ?_ (by omega))
    refine VecBuf.write (d := bD) ?_ hbl ?_
    · repeat (refine VecBuf.set_ne ?_ (by omega))
      assumption
    · first
        | exact hbs _ _ _ _ _ _ _ _ rfl
        | exact rfl

/-- The end of a row: the iterator is empty; the locals of the row die. -/
theorem row_done (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 : Int) (q : Option (Nat × Int))
    (hord : k + 28 < i42 ∧ i42 < i43 ∧ i43 < i45 ∧ i45 < i48 ∧ i48 < i49 ∧ i49 < i51 ∧ i51 < i54)
    (h12 : RetSlot P (k + 3) x12 0 1) (h59 : RetSlot P (k + 12) x59 8 8) (h42 : RetSlot P i42 x42 0 1) (h43 : RetSlot P i43 x43 16 8) (h45 : RetSlot P i45 x45 8 8) (h48 : RetSlot P i48 x48 8 8) (h49 : RetSlot P i49 x49 16 8) (h51 : RetSlot P i51 x51 8 8)
    (a12 : LocalAddr x12 1 0) (a59 : LocalAddr x59 8 8) (a54 : LocalAddr x54 8 16)
    (h54 : P[i54]? = some ⟨(vecPtr 8 q ++ vecPtr 8 q).toArray, x54, 8, .Stack, true, ()⟩) (hq : 0 < vecAddr 8 q ∧ vecAddr 8 q < 18446744073709551616) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) No (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := hord
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨_, _, _, _, _, _, _, _, _, hq59, hq59'⟩ := h59.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq45, hq45'⟩ := h45.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq48, hq48'⟩ := h48.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq51, hq51'⟩ := h51.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq43, hq43'⟩ := h43.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq49, hq49'⟩ := h49.elim16
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨hq42, hq42'⟩ := h42.elim0
  have hlen : i54 < P.length := (List.getElem?_eq_some_iff.mp h54).1
  have hql : (vecPtr 8 q ++ vecPtr 8 q).length = 16 := by simp only [List.length_append, vecPtr_length]
  have hN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIterNext_none o prog gp fp vp ns.SliceIterNext _ 16 8 h_SliceIterNext p_SliceIterNext rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i54 x54 .Stack [] [] q
  generalize vecPtr 8 q ++ vecPtr 8 q = bq at *
  simp only [ptrBytes, optPtrBytes_none, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append] at hN ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 17 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_⟩)
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h12 | exact h59)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · dead_exec
  · new_ok

/-- The next row, empty and without a buffer. -/
theorem row_in_none (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 : Int) (u n : Nat)
    (ka : Nat) (aa : Int) (kk : AllocationKind) (dl dr : Bytes) (rcap len : Nat) (rd : Bytes)
    (hord : k + 28 < i41 ∧ ka < k) (hun : u < n) (hn : 24 * n ≤ 9223372036854775807)
    (h46 : RetSlot P (k + 8) x46 8 8) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h60 : RetSlot P (k + 13) x60 0 1)
    (a1 : LocalAddr x1 8 16) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a60 : LocalAddr x60 1 0) (a41 : LocalAddr x41 8 16)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩)
    (h41 : P[i41]? = some ⟨u64Bytes u ++ u64Bytes n, x41, 8, .Stack, true, ()⟩)
    (hA : P[ka]? = some ⟨(dl ++ vecHdr rcap (vecPtr 8 (none : Option (Nat × Int))) len ++ dr).toArray, aa, 8, kk, true, ()⟩) (hdl : dl.length = 24 * u) (hdr : 24 * u + 24 + dr.length = 24 * n)
    (haa : LocalAddr aa 8 (24 * n)) (hB : VecBuf 16 8 P rcap (none : Option (Nat × Int)) rd) (hlen : len ≤ rcap) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i42 i43 i45 i48 i49 i51 i54 : Nat) (x42 x43 x45 x48 x49 x51 x54 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (k + 28 < i42 ∧ i42 < i43 ∧ i43 < i45 ∧ i45 < i48 ∧ i48 < i49 ∧ i49 < i51 ∧ i51 < i54 ∧ P.length ≤ i42) ∧ (LocalAddr x42 1 0 ∧ LocalAddr x43 8 16 ∧ LocalAddr x45 8 8 ∧ LocalAddr x48 8 8 ∧ LocalAddr x49 8 16 ∧ LocalAddr x51 8 8 ∧ LocalAddr x54 8 16) ∧ (RetSlot P' i42 x42 0 1 ∧ RetSlot P' i43 x43 16 8 ∧ RetSlot P' i45 x45 8 8 ∧ RetSlot P' i49 x49 16 8 ∧ RetSlot P' i51 x51 8 8) ∧
      P'[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩ ∧ P'[i54]? = some ⟨(vecPtr 8 (none : Option (Nat × Int)) ++ vecPtr 8 (none : Option (Nat × Int))).toArray, x54, 8, .Stack, true, ()⟩ ∧
      P'[i41]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = i41 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, hq46, hq46'⟩ := h46.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq52, hq52'⟩ := h52.elim8
  obtain ⟨_, _, hq53, hq53'⟩ := h53.elim1
  obtain rfl : len = 0 := by have := hB.1; omega
  obtain ⟨hq60, hq60'⟩ := h60.elim0
  have hP : i41 < P.length := (List.getElem?_eq_some_iff.mp h41).1
  have hN := rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext u n (by omega) (by omega) (by omega)
  have hV := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecIntoIter_summary o prog gp fp vp ns.VecIntoIter _ 16 8 h_VecIntoIter p_VecIntoIter rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' ka aa kk dl dr (none : Option (Nat × Int)) rcap 0 rd
  have hAl : (dl ++ vecHdr rcap (vecPtr 8 (none : Option (Nat × Int))) 0 ++ dr).length = 24 * n := by
    simp only [List.length_append, vecHdr_length, vecPtr_length]; omega
  have hkA : ka < P.length := (List.getElem?_eq_some_iff.mp hA).1
  generalize hbA : dl ++ vecHdr rcap (vecPtr 8 (none : Option (Nat × Int))) 0 ++ dr = bA at *
  have e24 : ((24 * u : Nat) : Int) = (u : Int) * 24 := by push_cast; omega
  simp only [hdl, e24] at hV
  simp only [vecPtr, vecPtrAt, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Nat.cast_mul, Int.mul_zero] at hN hV h1 h41 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIntoIter.Vec_into_iter]
  minirust_call2 hV entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 23 0
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · look
  · ext_exec [h46, h52, h53, h60, sh_of h41 rfl]

/-- The next row, with a buffer. -/
theorem row_in_some (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 : Int) (u n : Nat)
    (ka : Nat) (aa : Int) (kk : AllocationKind) (dl dr : Bytes) (rcap len : Nat) (rd : Bytes) (kr : Nat) (ar : Int) (hkr : kr < k)
    (hord : k + 28 < i41 ∧ ka < k) (hun : u < n) (hn : 24 * n ≤ 9223372036854775807)
    (h46 : RetSlot P (k + 8) x46 8 8) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h60 : RetSlot P (k + 13) x60 0 1)
    (a1 : LocalAddr x1 8 16) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a60 : LocalAddr x60 1 0) (a41 : LocalAddr x41 8 16)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩)
    (h41 : P[i41]? = some ⟨u64Bytes u ++ u64Bytes n, x41, 8, .Stack, true, ()⟩)
    (hA : P[ka]? = some ⟨(dl ++ vecHdr rcap (vecPtr 8 (some (kr, ar))) len ++ dr).toArray, aa, 8, kk, true, ()⟩) (hdl : dl.length = 24 * u) (hdr : 24 * u + 24 + dr.length = 24 * n)
    (haa : LocalAddr aa 8 (24 * n)) (hB : VecBuf 16 8 P rcap (some (kr, ar)) rd) (hlen : len ≤ rcap) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i42 i43 i45 i48 i49 i51 i54 : Nat) (x42 x43 x45 x48 x49 x51 x54 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (k + 28 < i42 ∧ i42 < i43 ∧ i43 < i45 ∧ i45 < i48 ∧ i48 < i49 ∧ i49 < i51 ∧ i51 < i54 ∧ P.length ≤ i42) ∧ (LocalAddr x42 1 0 ∧ LocalAddr x43 8 16 ∧ LocalAddr x45 8 8 ∧ LocalAddr x48 8 8 ∧ LocalAddr x49 8 16 ∧ LocalAddr x51 8 8 ∧ LocalAddr x54 8 16) ∧ (RetSlot P' i42 x42 0 1 ∧ RetSlot P' i43 x43 16 8 ∧ RetSlot P' i45 x45 8 8 ∧ RetSlot P' i49 x49 16 8 ∧ RetSlot P' i51 x51 8 8) ∧
      P'[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩ ∧ P'[i54]? = some ⟨(vecPtr 8 (some (kr, ar)) ++ vecPtr 8 (some (kr, ar + 16 * len))).toArray, x54, 8, .Stack, true, ()⟩ ∧
      P'[i41]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = i41 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, hq46, hq46'⟩ := h46.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq52, hq52'⟩ := h52.elim8
  obtain ⟨_, _, hq53, hq53'⟩ := h53.elim1
  have hBl := hB.le
  have hBn := hB.length
  obtain ⟨-, -, -, ⟨r1, r2, r3⟩, -⟩ := id hB
  obtain ⟨hq60, hq60'⟩ := h60.elim0
  have hP : i41 < P.length := (List.getElem?_eq_some_iff.mp h41).1
  have hN := rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext u n (by omega) (by omega) (by omega)
  have hV := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecIntoIter_summary o prog gp fp vp ns.VecIntoIter _ 16 8 h_VecIntoIter p_VecIntoIter rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' ka aa kk dl dr (some (kr, ar)) rcap len rd
  have hAl : (dl ++ vecHdr rcap (vecPtr 8 (some (kr, ar))) len ++ dr).length = 24 * n := by
    simp only [List.length_append, vecHdr_length, vecPtr_length]; omega
  have hkA : ka < P.length := (List.getElem?_eq_some_iff.mp hA).1
  generalize hbA : dl ++ vecHdr rcap (vecPtr 8 (some (kr, ar))) len ++ dr = bA at *
  have e24 : ((24 * u : Nat) : Int) = (u : Int) * 24 := by push_cast; omega
  simp only [hdl, e24] at hV
  simp only [vecPtr, vecPtrAt, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Nat.cast_mul, Int.mul_zero] at hN hV h1 h41 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIntoIter.Vec_into_iter]
  minirust_call2 hV entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 23 0
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · look
  · ext_exec [h46, h52, h53, h60, sh_of h41 rfl]

/-- The end of a round: the locals of the row range die. -/
theorem rows_done (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 : Int) (s e : Nat)
    (hord : k + 28 < i31 ∧ i31 < i32 ∧ i32 < i34 ∧ i34 < i37 ∧ i37 < i38 ∧ i38 < i41) (hse : e ≤ s) (hs : s < 18446744073709551616)
    (h12 : RetSlot P (k + 3) x12 0 1) (h46 : RetSlot P (k + 8) x46 8 8) (h31 : RetSlot P i31 x31 0 1) (h32 : RetSlot P i32 x32 16 8) (h34 : RetSlot P i34 x34 8 8) (h37 : RetSlot P i37 x37 8 8) (h38 : RetSlot P i38 x38 16 8)
    (a12 : LocalAddr x12 1 0) (a46 : LocalAddr x46 8 8) (a41 : LocalAddr x41 8 16)
    (h41 : P[i41]? = some ⟨u64Bytes s ++ u64Bytes e, x41, 8, .Stack, true, ()⟩) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) No (fun i => i = i31 ∨ i = i32 ∨ i = i34 ∨ i = i37 ∨ i = i38 ∨ i = i41) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := hord
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, hq46, hq46'⟩ := h46.elim8
  obtain ⟨hq31, hq31'⟩ := h31.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq32, hq32'⟩ := h32.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, hq34, hq34'⟩ := h34.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq37, hq37'⟩ := h37.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq38, hq38'⟩ := h38.elim16
  have hlen : i41 < P.length := (List.getElem?_eq_some_iff.mp h41).1
  have hN := rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext s e (by omega) (by omega) (by omega)
  simp only [ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero] at hN h41 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 12 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_⟩)
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h12 | exact h46)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- The next round. -/
theorem round_in (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 : Int) (t n : Nat)
    (hord : k + 28 < i30) (htn : t < n) (hn : 24 * n ≤ 9223372036854775807)
    (h35 : RetSlot P (k + 6) x35 8 8) (h36 : RetSlot P (k + 7) x36 0 1)
    (a35 : LocalAddr x35 8 8) (a36 : LocalAddr x36 1 0) (a3 : LocalAddr x3 8 8) (a30 : LocalAddr x30 8 16)
    (h3 : P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩)
    (h30 : P[i30]? = some ⟨u64Bytes t ++ u64Bytes n, x30, 8, .Stack, true, ()⟩) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i31 i32 i34 i37 i38 i41 : Nat) (x31 x32 x34 x37 x38 x41 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (P.length ≤ i31 ∧ i31 < i32 ∧ i32 < i34 ∧ i34 < i37 ∧ i37 < i38 ∧ i38 < i41) ∧ LocalAddr x41 8 16 ∧ (RetSlot P' i31 x31 0 1 ∧ RetSlot P' i32 x32 16 8 ∧ RetSlot P' i34 x34 8 8 ∧ RetSlot P' i37 x37 8 8 ∧ RetSlot P' i38 x38 16 8) ∧
      P'[i41]? = some ⟨u64Bytes 0 ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ ∧ P'[i30]? = some ⟨u64Bytes (t + 1) ++ u64Bytes n, x30, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = i30 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i31 ∨ i = i32 ∨ i = i34 ∨ i = i37 ∨ i = i38 ∨ i = i41) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨_, _, _, _, _, _, _, _, _, hq35, hq35'⟩ := h35.elim8
  obtain ⟨hq36, hq36'⟩ := h36.elim0
  have hP : i30 < P.length := (List.getElem?_eq_some_iff.mp h30).1
  have hN := rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext t n (by omega) (by omega) (by omega)
  have hI := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    fun h1' h2' h3' h4' h5' => rangeIntoIter_summary o prog gp fp vp ns.IterIntoIter h_IterIntoIter p_IterIntoIter pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      0 n h1' h2' h3' h4' h5' (by omega) (by omega) (by omega) (by omega)
  have hc3 : BF.c9 = [(0, Ty.Int ⟨.Unsigned, 8⟩), (8, Ty.Int ⟨.Unsigned, 8⟩)] := rfl
  have hc4 : BF.c10 = 16 := rfl
  have hc5 : BF.c11 = 8 := rfl
  simp only [hc3, hc4, hc5] at *
  try clear hc3 hc4 hc5
  have uz : u64Bytes 0 = #[.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  simp only [uz] at hI
  simp only [u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hI
  simp only [ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray] at hN h3 h30 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [IterIntoIter.Range_into_iter]
  minirust_split_allocs 2
  apply Reaches.call
  case hd => minirust_depth_le
  case summary => apply hI <;> minirust_call_side
  intro _ hexit
  unfold CallExit at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  have hnoheap := CallExit.junk_noHeap hjunk
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 17 0
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · look
  · ext_exec [h35, h36, sh_of h30 rfl]

/-- The start: the locals of the whole function, and `n`. -/
theorem start (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k : Nat) (x0 x1 x2 : Int) (n ka : Nat) (aa : Int)
    (hk : P.length = k + 3) (hka : ka < k) (hn : 24 * n ≤ 9223372036854775807) (a1 : LocalAddr x1 8 16)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩) (hA : SliceRef 24 8 P n (some (ka, aa))) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i4 : Nat) (x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x4 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨i4⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨1⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ i4 = k + 29 ∧ (LocalAddr x12 1 0 ∧ LocalAddr x17 8 8 ∧ LocalAddr x18 1 0 ∧ LocalAddr x35 8 8 ∧ LocalAddr x36 1 0 ∧ LocalAddr x46 8 8 ∧ LocalAddr x47 1 0 ∧ LocalAddr x52 8 8 ∧ LocalAddr x53 1 1 ∧ LocalAddr x59 8 8 ∧ LocalAddr x60 1 0 ∧ LocalAddr x75 8 16 ∧ LocalAddr x85 8 16 ∧ LocalAddr x98 8 8 ∧ LocalAddr x99 1 0 ∧ LocalAddr x104 8 8 ∧ LocalAddr x105 1 1 ∧ LocalAddr x111 8 8 ∧ LocalAddr x112 1 0 ∧ LocalAddr x127 8 16 ∧ LocalAddr x132 1 0 ∧ LocalAddr x140 8 8 ∧ LocalAddr x141 8 8 ∧ LocalAddr x142 8 8 ∧ LocalAddr x143 8 8 ∧ LocalAddr x3 8 8) ∧ (RetSlot P' (k + 3) x12 0 1 ∧ RetSlot P' (k + 4) x17 8 8 ∧ RetSlot P' (k + 5) x18 0 1 ∧ RetSlot P' (k + 6) x35 8 8 ∧ RetSlot P' (k + 7) x36 0 1 ∧ RetSlot P' (k + 8) x46 8 8 ∧ RetSlot P' (k + 9) x47 0 1 ∧ RetSlot P' (k + 10) x52 8 8 ∧ RetSlot P' (k + 11) x53 1 1 ∧ RetSlot P' (k + 12) x59 8 8 ∧ RetSlot P' (k + 13) x60 0 1 ∧ RetSlot P' (k + 14) x75 16 8 ∧ RetSlot P' (k + 15) x85 16 8 ∧ RetSlot P' (k + 16) x98 8 8 ∧ RetSlot P' (k + 17) x99 0 1 ∧ RetSlot P' (k + 18) x104 8 8 ∧ RetSlot P' (k + 19) x105 1 1 ∧ RetSlot P' (k + 20) x111 8 8 ∧ RetSlot P' (k + 21) x112 0 1 ∧ RetSlot P' (k + 22) x127 16 8 ∧ RetSlot P' (k + 23) x132 0 1 ∧ RetSlot P' (k + 24) x140 8 8 ∧ RetSlot P' (k + 25) x141 8 8 ∧ RetSlot P' (k + 26) x142 8 8 ∧ RetSlot P' (k + 27) x143 8 8 ∧ RetSlot P' i4 x4 16 8) ∧
      P'[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩ ∧ Ext No (fun i => k + 3 ≤ i ∧ i < k + 30) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨69⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  have hA' := hA
  obtain ⟨sa, als, kds, sl, S, sr, hG, hSl, haa, haa8, ⟨hs1, hs2, hs3⟩, -⟩ := hA'
  subst haa
  have hkA : ka < P.length := (List.getElem?_eq_some_iff.mp hG).1
  have hGl : (sl ++ S ++ sr).length = sl.length + S.length + sr.length := by simp only [List.length_append]
  generalize hbA : sl ++ S ++ sr = bA at *
  have hL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceLen_summary o prog gp fp vp ns.SliceLen _ 24 8 h_SliceLen p_SliceLen rfl (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (ka, sa + sl.length)) n n
  simp only [vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hL h1 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceLen.slice_len]
  minirust_call2 hL entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  simp only [hk, Nat.add_assoc, Nat.reduceAdd] at ⊢
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
  · first | omega | (simp only [List.length_cons, List.length_append, List.length_nil]; done) | (simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · rw [List.set_append_right _ _ (by omega), show k + 28 - P.length = 25 by omega]
    simp only [List.set_cons_succ, List.set_cons_zero]
    try rw [List.append_assoc]
    refine Ext.of_exec (ShEq.refl _ _) (fun _ _ _ _ => rfl) (fun _ _ h => False.elim h) ?_
    new_ok

/-- `vec![0; n]`, and the range of the first loop. -/
theorem zeros (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hz : RefCallTo o prog gp fp vp ns.FromElem.usize_is_zero 8 8 .Bool 1 1 (i64Bytes 0) [.Init 1 none])
    (P : List Allocation) (acc : List Access) (c k i4 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x4 : Int) (n : Nat)
    (hord : k + 28 < i4) (hn0 : 0 < n) (hn : 24 * n ≤ 9223372036854775807) (a3 : LocalAddr x3 8 8) (h4 : RetSlot P i4 x4 16 8)
    (h3 : P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i5 kd i7 i8 i11 : Nat) (x5 ad x7 x8 x11 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ (P.length ≤ i5 ∧ i5 < kd ∧ kd < i7 ∧ i7 < i8 ∧ i8 < i11) ∧ (LocalAddr x5 8 24 ∧ LocalAddr x11 8 16) ∧ (RetSlot P' i7 x7 0 1 ∧ RetSlot P' i8 x8 16 8) ∧
      P'[i5]? = some ⟨(vecHdr n (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' n (some (kd, ad)) (List.replicate (8 * n) (.Init 0 none)) ∧
      P'[i11]? = some ⟨u64Bytes 0 ++ u64Bytes n, x11, 8, .Stack, true, ()⟩ ∧
      Ext No (fun i => i = i5 ∨ i = kd ∨ i = i7 ∨ i = i8 ∨ i = i11) (fun i => i = i4) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨i4⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨1⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford, BF.vec_from_elem]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq4, hq4'⟩ := h4.elim16
  have hP : i4 < P.length := (List.getElem?_eq_some_iff.mp hq4).1
  have hT : TypedBytes (.Int ⟨.Signed, 8⟩) (.Int 0) (i64Bytes 0) := by
    minirust_typed_bytes []
  have hF := fromElem_zeroed_summary o prog gp fp vp ns.FromElem _ 8 8 _ h_FromElem p_FromElem (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (by decide)
    (.Int 0) (i64Bytes 0) rfl hT hz n (by omega) (by omega)
  have hI := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    fun h1' h2' h3' h4' h5' => rangeIntoIter_summary o prog gp fp vp ns.IterIntoIter h_IterIntoIter p_IterIntoIter pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      0 n h1' h2' h3' h4' h5' (by omega) (by omega) (by omega) (by omega)
  have hc3 : BF.c9 = [(0, Ty.Int ⟨.Unsigned, 8⟩), (8, Ty.Int ⟨.Unsigned, 8⟩)] := rfl
  have hc4 : BF.c10 = 16 := rfl
  have hc5 : BF.c11 = 8 := rfl
  simp only [hc3, hc4, hc5] at *
  try clear hc3 hc4 hc5
  have hd0 : BF.c0 = 8 := rfl
  have hd1 : BF.c1 = 8 := rfl
  have hd2 : BF.c2 = .Int ⟨.Signed, 8⟩ := rfl
  have hd3 : BF.c3 = 8 := rfl
  have hd4 : BF.c4 = 8 := rfl
  have hd5 : BF.c5 = 1152921504606846975 := rfl
  simp only [hd0, hd1, hd2, hd3, hd4, hd5] at *
  try clear hd0 hd1 hd2 hd3 hd4 hd5
  have uz : u64Bytes 0 = #[.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  simp only [uz] at hI
  simp only [u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hI
  have iz : i64Bytes 0 = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  simp only [iz, u64Bytes, Int.toNat_natCast] at hF
  simp only [ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.toList_toArray, List.cons_append, List.append_toArray] at h3 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [FromElem.usize_from_elem]
  minirust_call_h hF entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  (try minirust_store)
  minirust_steps_to [IterIntoIter.Range_into_iter]
  minirust_call2 hI entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 4 0
  refine Reaches.here (hJ _ ⟨_, _, _, _, kn, _, _, _, _, an, _, _, _, rfl, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
  · first | omega | (simp only [List.length_cons, List.length_append, List.length_nil, List.length_set] at hkn ⊢; omega) | (simp only [List.length_cons, List.length_append, List.length_nil, List.length_set] at ⊢; omega)
  · fresh_addr
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · minirust_lookup
    simp [vecHdr, vecPtr, ptrBytes, u64Bytes, hkn]
    try omega
  · refine ⟨by omega, by omega, ?_, ⟨by omega, by omega, by simp; omega⟩, by simp⟩
    (minirust_lookup; first | done | rfl | simp)
  · minirust_lookup
    simp [uz, u64Bytes]
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h3)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- `dist[t] = INF`. -/
theorem fill_step (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i7 i8 i11 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 : Int) (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (n t : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i11) (ht : t < n) (hn : 24 * n ≤ 9223372036854775807)
    (h12 : RetSlot P (k + 3) x12 0 1) (h17 : RetSlot P (k + 4) x17 8 8) (h18 : RetSlot P (k + 5) x18 0 1) (a12 : LocalAddr x12 1 0) (a17 : LocalAddr x17 8 8) (a18 : LocalAddr x18 1 0) (a5 : LocalAddr x5 8 24) (a11 : LocalAddr x11 8 16) (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩)
    (h11 : P[i11]? = some ⟨u64Bytes t ++ u64Bytes n, x11, 8, .Stack, true, ()⟩) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hl : Ds.length = n) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i11 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i11]? = some ⟨u64Bytes (t + 1) ++ u64Bytes n, x11, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds.set t 9223372036854775807) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2⟩ := hord
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, hq17, hq17'⟩ := h17.elim8
  obtain ⟨hq18, hq18'⟩ := h18.elim0
  have hP : i11 < P.length := (List.getElem?_eq_some_iff.mp h11).1
  have hDl := hD.length
  have hDle := hD.le
  have hnc : n ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  have hN := rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext t n (by omega) (by omega) (by omega)
  have hXm := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndexMut_summary o prog gp fp vp ns.VecIndexMut _ 8 8 h_VecIndexMut p_VecIndexMut rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap n t (i64Data Ds ++ sp)
  have hbs := buf_set8 (sp := sp) (ys := Ds) (k := t) (by omega) 9223372036854775807
  have hbl : (i64Data (Ds.set t 9223372036854775807) ++ sp).length = (i64Data Ds ++ sp).length := by simp only [List.length_append, i64Data_length, List.length_set]
  generalize hbD : i64Data Ds ++ sp = bD at *
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat] at hN hXm h5 h11 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndexMut.Vec_index_mut]
  minirust_call2 hXm entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 4 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h17, h18, sh_of h11 rfl, sh_buf hKd (by first | exact hbl | (simp only [List.length_set]; done))]
  · look
  · repeat (refine VecBuf.append ?_ _)
    repeat (refine VecBuf.set_ne ?_ (by omega))
    refine VecBuf.write (d := bD) ?_ hbl ?_
    · repeat (refine VecBuf.set_ne ?_ (by omega))
      assumption
    · first
        | exact hbs _ _ _ _ _ _ _ _ rfl
        | exact rfl

/-- The end of the first loop, `dist[start] = 0`, the range of the rounds. -/
theorem fill_done (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i7 i8 i11 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 : Int) (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (n s : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i7 ∧ i7 < i8 ∧ i8 < i11) (hs : s < n) (hn : 24 * n ≤ 9223372036854775807)
    (h12 : RetSlot P (k + 3) x12 0 1) (h17 : RetSlot P (k + 4) x17 8 8) (h18 : RetSlot P (k + 5) x18 0 1) (h7 : RetSlot P i7 x7 0 1) (h8 : RetSlot P i8 x8 16 8) (a2 : LocalAddr x2 8 8) (a3 : LocalAddr x3 8 8) (a12 : LocalAddr x12 1 0) (a17 : LocalAddr x17 8 8) (a18 : LocalAddr x18 1 0) (a5 : LocalAddr x5 8 24) (a11 : LocalAddr x11 8 16) (h2 : P[k + 2]? = some ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩)
    (h3 : P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩) (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩) (h11 : P[i11]? = some ⟨u64Bytes n ++ u64Bytes n, x11, 8, .Stack, true, ()⟩) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hl : Ds.length = n) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i26 i27 i30 : Nat) (x26 x27 x30 : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (P.length ≤ i26 ∧ i26 < i27 ∧ i27 < i30) ∧ LocalAddr x30 8 16 ∧ (RetSlot P' i26 x26 0 1 ∧ RetSlot P' i27 x27 16 8) ∧ P'[i30]? = some ⟨u64Bytes 1 ++ u64Bytes n, x30, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds.set s 0) ++ sp) ∧
      Ext (fun i => i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i26 ∨ i = i27 ∨ i = i30) (fun i => i = i7 ∨ i = i8 ∨ i = i11) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4⟩ := hord
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, hq17, hq17'⟩ := h17.elim8
  obtain ⟨hq18, hq18'⟩ := h18.elim0
  obtain ⟨hq7, hq7'⟩ := h7.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq8, hq8'⟩ := h8.elim16
  have hP : i11 < P.length := (List.getElem?_eq_some_iff.mp h11).1
  have hDl := hD.length
  have hDle := hD.le
  have hnc : n ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  have hN := rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext n n (by omega) (by omega) (by omega)
  have hXm := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndexMut_summary o prog gp fp vp ns.VecIndexMut _ 8 8 h_VecIndexMut p_VecIndexMut rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap n s (i64Data Ds ++ sp)
  have hbs := buf_set8 (sp := sp) (ys := Ds) (k := s) (by omega) 0
  have hbl : (i64Data (Ds.set s 0) ++ sp).length = (i64Data Ds ++ sp).length := by simp only [List.length_append, i64Data_length, List.length_set]
  generalize hbD : i64Data Ds ++ sp = bD at *
  have hI := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    fun h1' h2' h3' h4' h5' => rangeIntoIter_summary o prog gp fp vp ns.IterIntoIter h_IterIntoIter p_IterIntoIter pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      1 n h1' h2' h3' h4' h5' (by omega) (by omega) (by omega) (by omega)
  have hc3 : BF.c9 = [(0, Ty.Int ⟨.Unsigned, 8⟩), (8, Ty.Int ⟨.Unsigned, 8⟩)] := rfl
  have hc4 : BF.c10 = 16 := rfl
  have hc5 : BF.c11 = 8 := rfl
  simp only [hc3, hc4, hc5] at *
  try clear hc3 hc4 hc5
  have uz1 : u64Bytes 1 = #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  simp only [uz1] at hI
  simp only [u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hI
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Array.replicate, List.replicate_succ, List.replicate_zero] at hN hXm h2 h3 h5 h11 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecIndexMut.Vec_index_mut]
  minirust_call2 hXm entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [IterIntoIter.Range_into_iter]
  minirust_call2 hI entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 12 0
  trace_state
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  · repeat (refine VecBuf.append ?_ _)
    repeat (refine VecBuf.set_ne ?_ (by omega))
    refine VecBuf.write (d := bD) ?_ hbl ?_
    · repeat (refine VecBuf.set_ne ?_ (by omega))
      assumption
    · first
        | exact hbs _ _ _ _ _ _ _ _ rfl
        | exact rfl
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h12 | exact h17 | exact h18 | exact sh_buf hKd (by first | exact hbl | (simp only [List.length_set]; done)))
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- The end of the rounds, the range of the final pass. -/
theorem rounds_done (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i26 i27 i30 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 : Int) (n : Nat)
    (hord : k + 28 < i26 ∧ i26 < i27 ∧ i27 < i30) (hn : 24 * n ≤ 9223372036854775807)
    (h12 : RetSlot P (k + 3) x12 0 1) (h35 : RetSlot P (k + 6) x35 8 8) (h36 : RetSlot P (k + 7) x36 0 1) (h26 : RetSlot P i26 x26 0 1) (h27 : RetSlot P i27 x27 16 8) (a3 : LocalAddr x3 8 8) (a12 : LocalAddr x12 1 0) (a35 : LocalAddr x35 8 8) (a36 : LocalAddr x36 1 0) (a30 : LocalAddr x30 8 16)
    (h3 : P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩) (h30 : P[i30]? = some ⟨u64Bytes n ++ u64Bytes n, x30, 8, .Stack, true, ()⟩) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i89 i90 i93 : Nat) (x89 x90 x93 : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (P.length ≤ i89 ∧ i89 < i90 ∧ i90 < i93) ∧ LocalAddr x93 8 16 ∧ (RetSlot P' i89 x89 0 1 ∧ RetSlot P' i90 x90 16 8) ∧ P'[i93]? = some ⟨u64Bytes 0 ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) (fun i => i = i89 ∨ i = i90 ∨ i = i93) (fun i => i = i26 ∨ i = i27 ∨ i = i30) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2⟩ := hord
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, hq35, hq35'⟩ := h35.elim8
  obtain ⟨hq36, hq36'⟩ := h36.elim0
  obtain ⟨hq26, hq26'⟩ := h26.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq27, hq27'⟩ := h27.elim16
  have hP : i30 < P.length := (List.getElem?_eq_some_iff.mp h30).1
  have hN := rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext n n (by omega) (by omega) (by omega)
  have hI := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    fun h1' h2' h3' h4' h5' => rangeIntoIter_summary o prog gp fp vp ns.IterIntoIter h_IterIntoIter p_IterIntoIter pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
      0 n h1' h2' h3' h4' h5' (by omega) (by omega) (by omega) (by omega)
  have hc3 : BF.c9 = [(0, Ty.Int ⟨.Unsigned, 8⟩), (8, Ty.Int ⟨.Unsigned, 8⟩)] := rfl
  have hc4 : BF.c10 = 16 := rfl
  have hc5 : BF.c11 = 8 := rfl
  simp only [hc3, hc4, hc5] at *
  try clear hc3 hc4 hc5
  have uz0 : u64Bytes 0 = #[.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  simp only [uz0] at hI
  simp only [u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hI
  simp only [ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero] at hN h3 h30 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [IterIntoIter.Range_into_iter]
  minirust_call2 hI entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 41 0
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
  · fresh_addr
  · fresh_slot
  · fresh_slot
  · fresh_slot
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h12 | exact h35 | exact h36)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

end MiniRust.VGTest.AV0002
