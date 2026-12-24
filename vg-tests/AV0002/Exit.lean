import AV0002.Base

/-! AV-0002: the execution of the final pass and of both exits, and the closure of `map`. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The closure of `map` -/

/-- `&i64`. -/
abbrev refI64 : Ty := .Ptr (.Ref .Immutable ⟨.Sized 8 8, true, .Sized [], true, true⟩)

/-- **The closure**: `None` for `i64::MAX`, else `Some` of the number. -/
theorem clos (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : CL.Names) (hb : CL.Body prog ns) (hp : CL.Ptrs fp ns)
    (pre : List Allocation) (kd : Nat) (ad : Int) (dl dr : Bytes) (x : Int) (hx : I64 x)
    (hK : pre[kd]? = some ⟨(dl ++ i64Bytes x ++ dr).toArray, ad, 8, .Heap, true, ()⟩) (hdl : dl.length % 8 = 0)
    (had : LocalAddr ad 8 (dl.length + 8 + dr.length)) :
    ClosureTo o prog gp fp vp ns.bellman_ford__closure_0_ 0 1 ⟨refI64, 8, 8⟩ ⟨optIntTy .Signed, 16, 8⟩ [] (ptrBytes kd (ad + dl.length)) pre (optB (obs x)) [] pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, CL.bellman_ford__closure_0_ ns, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kde el er hke hE L2 k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl0 hslot hr h0 h1 h2
  obtain ⟨hE, hea, heb⟩ := hE
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE).1
  have hkdl : kd < pre.length := (List.getElem?_eq_some_iff.mp hK).1
  have hself : (pre ++ L).set ke ⟨(el ++ ([] ++ er)).toArray, ae, ab, kde, true, ()⟩ = pre ++ L := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hE
    rw [← e, List.set_getElem_self]
  rw [hself]
  replace hK := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hK)
  replace hE := getElem?_append_of_some (l₂ := L2) hE
  have hker : ke ≠ r := hrl0.2
  replace hrl0 := hrl0.1
  have hkdr : kd ≠ r := by omega
  have hkde : kd ≠ ke := by omega
  clear hself hrl0 hke
  generalize pre ++ L ++ L2 = pre' at *
  subst hk
  have hkel : ke < pre'.length := (List.getElem?_eq_some_iff.mp hE).1
  have hkdl : kd < pre'.length := (List.getElem?_eq_some_iff.mp hK).1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  obtain ⟨hx0, hx1⟩ := hx.bounds
  dsimp only at hslot hr h0 h1 h2 hea heb hR hR'
  have hbl : (dl ++ i64Bytes x ++ dr).length = dl.length + 8 + dr.length := by simp only [List.length_append, i64Bytes_length]
  have L1 : List.take 8 (List.drop dl.length (dl ++ i64Bytes x ++ dr)) = i64Bytes x := by
    rw [List.append_assoc, List.drop_left' rfl, List.take_left' (i64Bytes_length _)]
  have L2 : List.take 8 (List.drop (ad + dl.length - ad).toNat (dl ++ i64Bytes x ++ dr)) = i64Bytes x := by
    rw [show (ad + dl.length - ad).toNat = dl.length by omega]; exact L1
  generalize hbK : dl ++ i64Bytes x ++ dr = bK at *
  simp only [i64Bytes, i64LE, List.map_cons, List.map_nil] at L1 L2
  simp only [callFrame2, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray,
    List.cons_append, List.nil_append] at ⊢
  have uz0 : u64Bytes 0 = #[.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  have uz1 : u64Bytes 1 = #[.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by decide
  minirust_facts
  by_cases hi : x = 9223372036854775807
  · rw [show optB (obs x) = [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit] by
      simp [obs, hi, optB, uz0, List.replicate_succ]]
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)
  · rw [show optB (obs x) = [.Init 1 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] ++ i64Bytes x by
      simp [obs, hi, optB, uz1]]
    simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    minirust_run 40 then (first | minirust_return | minirust_return_junk | minirust_exit)

/-- An entry of the row while `dist[u]` is `INF`: nothing happens. -/
theorem row_inf_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i100 ∧ i100 < i106)
    (h12 : RetSlot P (k + 3) x12 0 1) (h111 : RetSlot P (k + 20) x111 8 8) (h127 : RetSlot P (k + 22) x127 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8)
    (a12 : LocalAddr x12 1 0) (a111 : LocalAddr x111 8 8) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a5 : LocalAddr x5 8 24) (a100 : LocalAddr x100 8 8) (a106 : LocalAddr x106 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h100 : P[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩)
    (h106 : P[i106]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] = 9223372036854775807) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i106 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i106]? = some ⟨(ptrBytes kr (ar + 16 * (j + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, hord48, hord54⟩ := hord
  have hlen : i106 < P.length := (List.getElem?_eq_some_iff.mp h106).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq111, hq111'⟩ := h111.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq142, hq142'⟩ := h142.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq143, hq143'⟩ := h143.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq127, hq127'⟩ := h127.elim16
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
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i106 x106 .Stack [] [] kr (ar + 16 * j) m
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
    List.cons_append, Nat.cast_ofNat] at hN hX h5 h100 h106 ⊢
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
  minirust_steps_to_block 47 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h111, h127, h85, h142, h143, sh_of h106 rfl]
  · rw [show ar + 16 * ((j : Int) + 1) = ar + 16 * (j : Int) + 16 by omega]
    look
  · repeat (first | assumption | refine VecBuf.append ?_ _ | refine VecBuf.set_ne ?_ (by omega))

/-- An entry that does not lower the distance. -/
theorem row_keep_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i100 ∧ i100 < i106)
    (h12 : RetSlot P (k + 3) x12 0 1) (h111 : RetSlot P (k + 20) x111 8 8) (h127 : RetSlot P (k + 22) x127 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8)
    (a12 : LocalAddr x12 1 0) (a111 : LocalAddr x111 8 8) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a5 : LocalAddr x5 8 24) (a100 : LocalAddr x100 8 8) (a106 : LocalAddr x106 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h100 : P[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩)
    (h106 : P[i106]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] ≠ 9223372036854775807) (hadd : -9223372036854775808 ≤ Ds[u] + es[j].2 ∧ Ds[u] + es[j].2 < 9223372036854775808) (hge : Ds[es[j].1] ≤ Ds[u] + es[j].2) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i106 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i106]? = some ⟨(ptrBytes kr (ar + 16 * (j + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (Ds) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, hord48, hord54⟩ := hord
  have hlen : i106 < P.length := (List.getElem?_eq_some_iff.mp h106).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq111, hq111'⟩ := h111.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq142, hq142'⟩ := h142.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq143, hq143'⟩ := h143.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq127, hq127'⟩ := h127.elim16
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
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i106 x106 .Stack [] [] kr (ar + 16 * j) m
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
    List.cons_append, Nat.cast_ofNat] at hN hX h5 h100 h106 ⊢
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
  minirust_steps_to_block 47 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_, ?_⟩)
  · ext_exec [h12, h111, h127, h85, h142, h143, sh_of h106 rfl]
  · rw [show ar + 16 * ((j : Int) + 1) = ar + 16 * (j : Int) + 16 by omega]
    look
  · repeat (first | assumption | refine VecBuf.append ?_ _ | refine VecBuf.set_ne ?_ (by omega))

/-- An edge of the final pass still relaxes: `None`, the distances are freed. -/
theorem row_bad (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes) (j : Nat)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93 ∧ i93 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106)
    (h0 : RetSlot P k x0 24 8) (h12 : RetSlot P (k + 3) x12 0 1) (h111 : RetSlot P (k + 20) x111 8 8) (h127 : RetSlot P (k + 22) x127 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8) (h89 : RetSlot P i89 x89 0 1) (h90 : RetSlot P i90 x90 16 8) (h93 : RetSlot P i93 x93 16 8) (h94 : RetSlot P i94 x94 0 1) (h95 : RetSlot P i95 x95 16 8) (h97 : RetSlot P i97 x97 8 8) (h101 : RetSlot P i101 x101 16 8) (h103 : RetSlot P i103 x103 8 8)
    (a0 : LocalAddr x0 8 24) (a12 : LocalAddr x12 1 0) (a111 : LocalAddr x111 8 8) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a5 : LocalAddr x5 8 24) (a100 : LocalAddr x100 8 8) (a106 : LocalAddr x106 8 16)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩)
    (h100 : P[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩)
    (h106 : P[i106]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hR : VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp))
    (hj : j < es.length) (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : es[j].1 < Ds.length) (hw : -100000 ≤ es[j].2 ∧ es[j].2 ≤ 100000)
    (hinf : Ds[u] ≠ 9223372036854775807) (hadd : -9223372036854775808 ≤ Ds[u] + es[j].2 ∧ Ds[u] + es[j].2 < 9223372036854775808) (hlt : Ds[u] + es[j].2 < Ds[es[j].1]) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      P'[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = k ∨ (k + 3 ≤ i ∧ i < k + 28)) No (fun i => i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93 ∨ i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨hordr, hord5, hordd, o89, o90, o93, o94, o95, o97, o100, o101, o103, o106⟩ := hord
  have hlen : i106 < P.length := (List.getElem?_eq_some_iff.mp h106).1
  have hDl := hD.length
  have hRl := hR.length
  have hDle := hD.le
  have hRle := hR.le
  have hnc : Ds.length ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  have hrc : es.length ≤ rcap := by have := rowData_length es; simp only [List.length_append] at hRl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  obtain ⟨-, -, hKr, ⟨hr1, hr2, hr3⟩, -⟩ := id hR
  obtain ⟨_, _, _, _, _, _, _, _, _, hq111, hq111'⟩ := h111.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq142, hq142'⟩ := h142.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq143, hq143'⟩ := h143.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq127, hq127'⟩ := h127.elim16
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
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i106 x106 .Stack [] [] kr (ar + 16 * j) m
  have hX := fun (v : Nat) (hv : v < Ds.length) pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex _ 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] kd ad cap Ds.length v (i64Data Ds ++ sp)
  have hDr := fun pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    dropVec_call o prog gp fp vp ns.DropVec 8 8 h_DropVec p_DropVec (by decide) (by decide) (.inr (.inr (.inr rfl))) hd
      pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] (some (kd, ad)) cap Ds.length (i64Data Ds ++ sp)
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
    List.cons_append, Nat.cast_ofNat] at hN hX hDr h5 h100 h106 ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq0, hq0'⟩ := h0.elim24
  obtain ⟨hq89, hq89'⟩ := h89.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq90, hq90'⟩ := h90.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq93, hq93'⟩ := h93.elim16
  obtain ⟨hq94, hq94'⟩ := h94.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq95, hq95'⟩ := h95.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, hq97, hq97'⟩ := h97.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq101, hq101'⟩ := h101.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, hq103, hq103'⟩ := h103.elim8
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
  minirust_steps_to_top [DropVec.ptr_drop_in_place]
  minirust_split_allocs 2
  apply Reaches.call
  case hd => minirust_depth_le
  case summary => apply hDr <;> minirust_call_side
  intro _ hexit
  unfold CallExitZ at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  have hnoheap := CallExit.junk_noHeap hjunk
  simp only [soloMachine, vecFree] at ⊢
  rw [List.set_append_left _ _ (by (try simp only [List.length_set]); omega)]
  refine Reaches.here (M := BasicMemory) (hJ _ ⟨_, _, _, rfl, ?_, ?_⟩)
  · keep_only [hlen, hordr, hord5, hordd, o89, o90, o93, o94, o95, o97, o100, o101, o103, o106]
    look
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · keep_only [hlen, hordr, hord5, hordd, o89, o90, o93, o94, o95, o97, o100, o101, o103, o106, h0, h12, h111, h127, h85, h142, h143]
    repeat first
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h0 | exact h12 | exact h111 | exact h127 | exact h85 | exact h142 | exact h143)
    exact ShEq.refl _ _
  · keep_only [hlen, hordr, hord5, hordd, o89, o90, o93, o94, o95, o97, o100, o101, o103, o106]
    intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · keep_only [hlen, hordr, hord5, hordd, o89, o90, o93, o94, o95, o97, o100, o101, o103, o106]
    intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- The next row, empty and without a buffer. -/
theorem row_in_none_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 : Int) (u n : Nat)
    (ka : Nat) (aa : Int) (kk : AllocationKind) (dl dr : Bytes) (rcap len : Nat) (rd : Bytes)
    (hord : k + 28 < i93 ∧ ka < k) (hun : u < n) (hn : 24 * n ≤ 9223372036854775807)
    (h98 : RetSlot P (k + 16) x98 8 8) (h104 : RetSlot P (k + 18) x104 8 8) (h105 : RetSlot P (k + 19) x105 1 1) (h112 : RetSlot P (k + 21) x112 0 1)
    (a1 : LocalAddr x1 8 16) (a98 : LocalAddr x98 8 8) (a104 : LocalAddr x104 8 8) (a105 : LocalAddr x105 1 1) (a112 : LocalAddr x112 1 0) (a93 : LocalAddr x93 8 16)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩)
    (h93 : P[i93]? = some ⟨u64Bytes u ++ u64Bytes n, x93, 8, .Stack, true, ()⟩)
    (hA : P[ka]? = some ⟨(dl ++ vecHdr rcap (vecPtr 8 (none : Option (Nat × Int))) len ++ dr).toArray, aa, 8, kk, true, ()⟩) (hdl : dl.length = 24 * u) (hdr : 24 * u + 24 + dr.length = 24 * n)
    (haa : LocalAddr aa 8 (24 * n)) (hB : VecBuf 16 8 P rcap (none : Option (Nat × Int)) rd) (hlen : len ≤ rcap) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i94 i95 i97 i100 i101 i103 i106 : Nat) (x94 x95 x97 x100 x101 x103 x106 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (k + 28 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106 ∧ P.length ≤ i94) ∧ (LocalAddr x94 1 0 ∧ LocalAddr x95 8 16 ∧ LocalAddr x97 8 8 ∧ LocalAddr x100 8 8 ∧ LocalAddr x101 8 16 ∧ LocalAddr x103 8 8 ∧ LocalAddr x106 8 16) ∧ (RetSlot P' i94 x94 0 1 ∧ RetSlot P' i95 x95 16 8 ∧ RetSlot P' i97 x97 8 8 ∧ RetSlot P' i101 x101 16 8 ∧ RetSlot P' i103 x103 8 8) ∧
      P'[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩ ∧ P'[i106]? = some ⟨(vecPtr 8 (none : Option (Nat × Int)) ++ vecPtr 8 (none : Option (Nat × Int))).toArray, x106, 8, .Stack, true, ()⟩ ∧
      P'[i93]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = i93 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, hq98, hq98'⟩ := h98.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq104, hq104'⟩ := h104.elim8
  obtain ⟨_, _, hq105, hq105'⟩ := h105.elim1
  obtain rfl : len = 0 := by have := hB.1; omega
  obtain ⟨hq112, hq112'⟩ := h112.elim0
  have hP : i93 < P.length := (List.getElem?_eq_some_iff.mp h93).1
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
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Nat.cast_mul, Int.mul_zero] at hN hV h1 h93 ⊢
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
  minirust_steps_to_block 47 0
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
  · ext_exec [h98, h104, h105, h112, sh_of h93 rfl]

/-- The next row, with a buffer. -/
theorem row_in_some_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 : Int) (u n : Nat)
    (ka : Nat) (aa : Int) (kk : AllocationKind) (dl dr : Bytes) (rcap len : Nat) (rd : Bytes) (kr : Nat) (ar : Int) (hkr : kr < k)
    (hord : k + 28 < i93 ∧ ka < k) (hun : u < n) (hn : 24 * n ≤ 9223372036854775807)
    (h98 : RetSlot P (k + 16) x98 8 8) (h104 : RetSlot P (k + 18) x104 8 8) (h105 : RetSlot P (k + 19) x105 1 1) (h112 : RetSlot P (k + 21) x112 0 1)
    (a1 : LocalAddr x1 8 16) (a98 : LocalAddr x98 8 8) (a104 : LocalAddr x104 8 8) (a105 : LocalAddr x105 1 1) (a112 : LocalAddr x112 1 0) (a93 : LocalAddr x93 8 16)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩)
    (h93 : P[i93]? = some ⟨u64Bytes u ++ u64Bytes n, x93, 8, .Stack, true, ()⟩)
    (hA : P[ka]? = some ⟨(dl ++ vecHdr rcap (vecPtr 8 (some (kr, ar))) len ++ dr).toArray, aa, 8, kk, true, ()⟩) (hdl : dl.length = 24 * u) (hdr : 24 * u + 24 + dr.length = 24 * n)
    (haa : LocalAddr aa 8 (24 * n)) (hB : VecBuf 16 8 P rcap (some (kr, ar)) rd) (hlen : len ≤ rcap) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i94 i95 i97 i100 i101 i103 i106 : Nat) (x94 x95 x97 x100 x101 x103 x106 : Int),
      m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      (k + 28 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106 ∧ P.length ≤ i94) ∧ (LocalAddr x94 1 0 ∧ LocalAddr x95 8 16 ∧ LocalAddr x97 8 8 ∧ LocalAddr x100 8 8 ∧ LocalAddr x101 8 16 ∧ LocalAddr x103 8 8 ∧ LocalAddr x106 8 16) ∧ (RetSlot P' i94 x94 0 1 ∧ RetSlot P' i95 x95 16 8 ∧ RetSlot P' i97 x97 8 8 ∧ RetSlot P' i101 x101 16 8 ∧ RetSlot P' i103 x103 8 8) ∧
      P'[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩ ∧ P'[i106]? = some ⟨(vecPtr 8 (some (kr, ar)) ++ vecPtr 8 (some (kr, ar + 16 * len))).toArray, x106, 8, .Stack, true, ()⟩ ∧
      P'[i93]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = i93 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) No P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, hq98, hq98'⟩ := h98.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq104, hq104'⟩ := h104.elim8
  obtain ⟨_, _, hq105, hq105'⟩ := h105.elim1
  have hBl := hB.le
  have hBn := hB.length
  obtain ⟨-, -, -, ⟨r1, r2, r3⟩, -⟩ := id hB
  obtain ⟨hq112, hq112'⟩ := h112.elim0
  have hP : i93 < P.length := (List.getElem?_eq_some_iff.mp h93).1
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
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Nat.cast_mul, Int.mul_zero] at hN hV h1 h93 ⊢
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
  minirust_steps_to_block 47 0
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
  · ext_exec [h98, h104, h105, h112, sh_of h93 rfl]

/-- The end of a row: the iterator is empty; the locals of the row die. -/
theorem row_done_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 : Int) (q : Option (Nat × Int))
    (hord : k + 28 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106)
    (h12 : RetSlot P (k + 3) x12 0 1) (h111 : RetSlot P (k + 20) x111 8 8) (h94 : RetSlot P i94 x94 0 1) (h95 : RetSlot P i95 x95 16 8) (h97 : RetSlot P i97 x97 8 8) (h100 : RetSlot P i100 x100 8 8) (h101 : RetSlot P i101 x101 16 8) (h103 : RetSlot P i103 x103 8 8)
    (a12 : LocalAddr x12 1 0) (a111 : LocalAddr x111 8 8) (a106 : LocalAddr x106 8 16)
    (h106 : P[i106]? = some ⟨(vecPtr 8 q ++ vecPtr 8 q).toArray, x106, 8, .Stack, true, ()⟩) (hq : 0 < vecAddr 8 q ∧ vecAddr 8 q < 18446744073709551616) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) No (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := hord
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨_, _, _, _, _, _, _, _, _, hq111, hq111'⟩ := h111.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq97, hq97'⟩ := h97.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq100, hq100'⟩ := h100.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, hq103, hq103'⟩ := h103.elim8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq95, hq95'⟩ := h95.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq101, hq101'⟩ := h101.elim16
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨hq94, hq94'⟩ := h94.elim0
  have hlen : i106 < P.length := (List.getElem?_eq_some_iff.mp h106).1
  have hql : (vecPtr 8 q ++ vecPtr 8 q).length = 16 := by simp only [List.length_append, vecPtr_length]
  have hN := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIterNext_none o prog gp fp vp ns.SliceIterNext _ 16 8 h_SliceIterNext p_SliceIterNext rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i106 x106 .Stack [] [] q
  generalize vecPtr 8 q ++ vecPtr 8 q = bq at *
  simp only [ptrBytes, optPtrBytes_none, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append] at hN ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [SliceIterNext.Iter_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 41 0
  refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_⟩)
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h12 | exact h111)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · dead_exec
  · new_ok

/-- The end of the final pass: the distances' slice iterator, ready for `map` and `collect`. -/
theorem final_end (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 i89 i90 i93 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 : Int) (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (n : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93) (hn : 24 * n ≤ 9223372036854775807)
    (h98 : RetSlot P (k + 16) x98 8 8) (h99 : RetSlot P (k + 17) x99 0 1) (h89 : RetSlot P i89 x89 0 1) (h90 : RetSlot P i90 x90 16 8) (a98 : LocalAddr x98 8 8) (a99 : LocalAddr x99 1 0) (a5 : LocalAddr x5 8 24) (a93 : LocalAddr x93 8 16) (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩) (h93 : P[i93]? = some ⟨u64Bytes n ++ u64Bytes n, x93, 8, .Stack, true, ()⟩) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hl : Ds.length = n) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' i133 i134 i135 i137 i139 : Nat) (x133 x134 x135 x137 x139 : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨133⟩, ⟨x133, some (⟨i133⟩, ())⟩), (⟨134⟩, ⟨x134, some (⟨i134⟩, ())⟩), (⟨135⟩, ⟨x135, some (⟨i135⟩, ())⟩), (⟨137⟩, ⟨x137, some (⟨i137⟩, ())⟩), (⟨139⟩, ⟨x139, some (⟨i139⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨61⟩, next_stmt := 4, extra := () } :: cf :: callers) out c') ∧
      (P.length ≤ i133 ∧ i133 < i134 ∧ i134 < i135 ∧ i135 < i137 ∧ i137 < i139) ∧ (LocalAddr x133 8 24 ∧ LocalAddr x134 8 16 ∧ LocalAddr x135 8 16 ∧ LocalAddr x137 8 16 ∧ LocalAddr x139 1 0) ∧ (RetSlot P' i133 x133 24 8 ∧ RetSlot P' i134 x134 16 8 ∧ RetSlot P' i137 x137 16 8 ∧ RetSlot P' i139 x139 0 1) ∧
      P'[i135]? = some ⟨(ptrBytes kd ad ++ ptrBytes kd (ad + 8 * n)).toArray, x135, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) (fun i => i = i133 ∨ i = i134 ∨ i = i135 ∨ i = i137 ∨ i = i139) (fun i => i = i89 ∨ i = i90 ∨ i = i93) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, hq98, hq98'⟩ := h98.elim8
  obtain ⟨hq99, hq99'⟩ := h99.elim0
  obtain ⟨hq89, hq89'⟩ := h89.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq90, hq90'⟩ := h90.elim16
  have hP : i93 < P.length := (List.getElem?_eq_some_iff.mp h93).1
  have hDl := hD.length
  have hDle := hD.le
  have hnc : n ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  have hS := hD.sliceRef hnc
  have hN := rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext n n (by omega) (by omega) (by omega)
  have hV := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    vecDeref_summary o prog gp fp vp ns.VecDeref _ 8 8 h_VecDeref p_VecDeref rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] (some (kd, ad)) cap n (i64Data Ds ++ sp)
  have hT := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    sliceIter_summary o prog gp fp vp ns.SliceIter _ 8 8 h_SliceIter p_SliceIter rfl (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (some (kd, ad)) n n
  generalize hbD : i64Data Ds ++ sp = bD at *
  simp only [vecHdr, vecPtr, vecPtrAt, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat, Array.replicate, List.replicate_succ, List.replicate_zero] at hN hV hT h5 h93 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call2 hN entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [VecDeref.Vec_deref]
  minirust_call2 hV entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [SliceIter.slice_iter]
  minirust_call2 hT entering 2
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_block 61 4
  refine Reaches.here (hJ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
  · (try simp only [List.length_cons, List.length_append, List.length_nil]); omega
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
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h98 | exact h99)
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

/-- `dist.iter().map(..).collect()`. -/
theorem map_collect (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hmap : MapTo o prog gp fp vp ns.Iter_map) (hcol : CollectTo o prog gp fp vp ns.Map_collect)
    (P : List Allocation) (acc : List Access) (c k i5 i133 i134 i135 i137 i139 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x133 x134 x135 x137 x139 : Int) (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (n : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i133 ∧ i133 < i134 ∧ i134 < i135 ∧ i135 < i137 ∧ i137 < i139) (hn0 : 0 < n) (hn : 16 * n < 4611686018427387904) (hI : ∀ x ∈ Ds, I64 x)
    (h133 : RetSlot P i133 x133 24 8) (h134 : RetSlot P i134 x134 16 8) (h139 : RetSlot P i139 x139 0 1) (a133 : LocalAddr x133 8 24) (a134 : LocalAddr x134 8 16) (a135 : LocalAddr x135 8 16) (a139 : LocalAddr x139 1 0)
    (h135 : P[i135]? = some ⟨(ptrBytes kd ad ++ ptrBytes kd (ad + 8 * n)).toArray, x135, 8, .Stack, true, ()⟩) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hl : Ds.length = n) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' kv : Nat) (av : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨133⟩, ⟨x133, some (⟨i133⟩, ())⟩), (⟨134⟩, ⟨x134, some (⟨i134⟩, ())⟩), (⟨137⟩, ⟨x137, some (⟨i137⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨63⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      P.length ≤ kv ∧ (av % 8 = 0 ∧ 0 < av ∧ av + 16 * n < 18446744073709551616) ∧
      P'[i133]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, x133, 8, .Stack, true, ()⟩ ∧
      P'[kv]? = some ⟨(outB Ds).toArray, av, 8, .Heap, true, ()⟩ ∧
      Ext (fun i => i = i133 ∨ i = i134) (fun i => i = kv) (fun i => i = i135 ∨ i = i139) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨133⟩, ⟨x133, some (⟨i133⟩, ())⟩), (⟨134⟩, ⟨x134, some (⟨i134⟩, ())⟩), (⟨135⟩, ⟨x135, some (⟨i135⟩, ())⟩), (⟨137⟩, ⟨x137, some (⟨i137⟩, ())⟩), (⟨139⟩, ⟨x139, some (⟨i139⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨61⟩, next_stmt := 4, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq133, hq133'⟩ := h133.elim24
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq134, hq134'⟩ := h134.elim16
  obtain ⟨hq139, hq139'⟩ := h139.elim0
  have hP : i139 < P.length := hq139
  have hDl := hD.length
  have hDle := hD.le
  have hnc : n ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  have h8n := i64Data_length Ds
  obtain ⟨-, ⟨pm, hpm⟩, _, lsm, blm, stm, rfl, hfm, hM⟩ := hmap kd ad (ad + 8 * n) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hfc, hC⟩ := hcol
  replace hC := hC Ds sp kd ad
  rw [hl] at hC
  simp only [Run2, Behind, List.length_nil, Nat.zero_le, true_implies, List.nil_append] at hM
  simp only [FnIn, FnAt, Map.get?] at hpm hfm hpc hfc
  generalize hbD : i64Data Ds ++ sp = bD at *
  generalize hbO : outB Ds = bO at *
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append, Int.toNat_natCast] at hM hC h135 ⊢
  have hlad : LocalAddr ad 8 bD.length := ⟨by omega, by omega, by omega⟩
  replace hC := fun pre k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' h => hC pre k' r' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' h hlad hI hn0 (by omega)
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to_top [MiniRust.fn2]
  minirust_call2 hM entering 3
  simp only [callFrame2, soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call_h hC entering 2
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkn
  (try subst junk)
  simp only [soloMachine, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  (try minirust_store)
  refine Reaches.here (hJ _ ⟨_, _, _, kn, an, rfl, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩)
  · first | omega | (simp only [List.length_cons, List.length_append, List.length_nil, List.length_set] at hkn ⊢; omega) | (simp only [List.length_cons, List.length_append, List.length_nil, List.length_set] at ⊢; omega)
  · omega
  · omega
  · omega
  · minirust_lookup
    simp [vecHdr, vecPtr, ptrBytes, u64Bytes, hkn]
    try omega
  · minirust_lookup
    first | done | rfl | (simp; done) | trace_state
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact hq133 | exact hq134 | exact hq133' | exact hq134' | exact h133 | exact h134)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- `Some(v)`, and the distances are freed. -/
theorem some_vec (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (P : List Allocation) (acc : List Access) (c k i5 i133 i134 i137 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x133 x134 x137 : Int) (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (n kv : Nat) (av : Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i133 ∧ i133 < i134 ∧ i134 < i137) (hn : 24 * n ≤ 9223372036854775807)
    (h0 : RetSlot P k x0 24 8) (h12 : RetSlot P (k + 3) x12 0 1) (h134 : RetSlot P i134 x134 16 8) (h137 : RetSlot P i137 x137 16 8) (a0 : LocalAddr x0 8 24) (a5 : LocalAddr x5 8 24) (a12 : LocalAddr x12 1 0) (a133 : LocalAddr x133 8 24) (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩)
    (h133 : P[i133]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, x133, 8, .Stack, true, ()⟩) (hv : 0 < av ∧ av < 18446744073709551616) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hl : Ds.length = n) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨64⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      P'[k]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, x0, 8, .Stack, true, ()⟩ ∧
      Ext (fun i => i = k ∨ (k + 3 ≤ i ∧ i < k + 28)) No (fun i => i = kd ∨ i = i133 ∨ i = i134 ∨ i = i137) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨133⟩, ⟨x133, some (⟨i133⟩, ())⟩), (⟨134⟩, ⟨x134, some (⟨i134⟩, ())⟩), (⟨137⟩, ⟨x137, some (⟨i137⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨63⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1, o2, o3, o4⟩ := hord
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq0, hq0'⟩ := h0.elim24
  obtain ⟨hq12, hq12'⟩ := h12.elim0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq134, hq134'⟩ := h134.elim16
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq137, hq137'⟩ := h137.elim16
  have hP : i133 < P.length := (List.getElem?_eq_some_iff.mp h133).1
  have hDl := hD.length
  have hDle := hD.le
  have hnc : n ≤ cap := by have := i64Data_length Ds; simp only [List.length_append] at hDl; omega
  obtain ⟨-, -, hKd, ⟨hd1, hd2, hd3⟩, -⟩ := id hD
  have hDr := fun pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    dropVec_call o prog gp fp vp ns.DropVec 8 8 h_DropVec p_DropVec (by decide) (by decide) (.inr (.inr (.inr rfl))) hd
      pre' k' x0' x1' acc' cf' callers' nb' ub' c' out' i5 x5 .Stack [] [] (some (kd, ad)) cap n (i64Data Ds ++ sp)
  generalize hbD : i64Data Ds ++ sp = bD at *
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_toArray, Nat.cast_ofNat] at hDr h5 h133 ⊢
  obtain ⟨hv0, hv1⟩ := hv
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_steps_to_top [DropVec.ptr_drop_in_place]
  minirust_split_allocs 2
  apply Reaches.call
  case hd => minirust_depth_le
  case summary => apply hDr <;> minirust_call_side
  intro _ hexit
  unfold CallExitZ at hexit
  obtain ⟨junk, _, _, hjunk, hm⟩ := hexit
  subst hm
  have hnoheap := CallExit.junk_noHeap hjunk
  simp only [soloMachine, vecFree] at ⊢
  refine Reaches.here (M := BasicMemory) (hJ _ ⟨_, _, _, rfl, ?_, ?_⟩)
  · look
  try rw [List.append_assoc]
  refine Ext.of_exec ?_ ?_ ?_ ?_
  · repeat first
      | exact ShEq.refl _ _
      | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
      | (refine ShEq.set ?_ (.inr ?_); rotate_left; · first | exact h0 | exact h12)
  · intro i hi hs hk
    (try dsimp only at hs hk)
    repeat rw [List.getElem?_set_ne (by omega)]
  · intro i hi hk a ha
    (try dsimp only at hk)
    rcases hk with rfl | rfl | rfl | rfl
    all_goals
      repeat rw [List.getElem?_set_ne (by omega)] at ha
      rw [List.getElem?_set_self (by (try simp only [List.length_set]); omega)] at ha
      cases ha
      exact rfl
  · new_ok

/-- The return of `None`. -/
theorem leave_none (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 : Int)
    (hord : r < k ∧ k + 28 < i5) (h0 : P[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩) (a0 : LocalAddr x0 8 24) (hr : RetSlot P r raddr 24 8) (ar : LocalAddr raddr 8 24)
    (h1 : RetSlot P (k + 1) x1 16 8) (h2 : RetSlot P (k + 2) x2 8 8) (h12 : RetSlot P (k + 3) x12 0 1) (h17 : RetSlot P (k + 4) x17 8 8) (h18 : RetSlot P (k + 5) x18 0 1) (h35 : RetSlot P (k + 6) x35 8 8) (h36 : RetSlot P (k + 7) x36 0 1) (h46 : RetSlot P (k + 8) x46 8 8) (h47 : RetSlot P (k + 9) x47 0 1) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h59 : RetSlot P (k + 12) x59 8 8) (h60 : RetSlot P (k + 13) x60 0 1) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h98 : RetSlot P (k + 16) x98 8 8) (h99 : RetSlot P (k + 17) x99 0 1) (h104 : RetSlot P (k + 18) x104 8 8) (h105 : RetSlot P (k + 19) x105 1 1) (h111 : RetSlot P (k + 20) x111 8 8) (h112 : RetSlot P (k + 21) x112 0 1) (h127 : RetSlot P (k + 22) x127 16 8) (h132 : RetSlot P (k + 23) x132 0 1) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8) (h3 : RetSlot P (k + 28) x3 8 8) (h5 : RetSlot P i5 x5 24 8) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c') ∧
      P'[r]? = some ⟨noneBytes.toArray, raddr, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = r) No (fun i => (k ≤ i ∧ i < k + 29) ∨ i = i5) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨b1, l1, u1, hq1, hq1'⟩ := h1.elim_bytes
  obtain ⟨b2, l2, u2, hq2, hq2'⟩ := h2.elim_bytes
  obtain ⟨b12, l12, u12, hq12, hq12'⟩ := h12.elim_bytes
  obtain ⟨b17, l17, u17, hq17, hq17'⟩ := h17.elim_bytes
  obtain ⟨b18, l18, u18, hq18, hq18'⟩ := h18.elim_bytes
  obtain ⟨b35, l35, u35, hq35, hq35'⟩ := h35.elim_bytes
  obtain ⟨b36, l36, u36, hq36, hq36'⟩ := h36.elim_bytes
  obtain ⟨b46, l46, u46, hq46, hq46'⟩ := h46.elim_bytes
  obtain ⟨b47, l47, u47, hq47, hq47'⟩ := h47.elim_bytes
  obtain ⟨b52, l52, u52, hq52, hq52'⟩ := h52.elim_bytes
  obtain ⟨b53, l53, u53, hq53, hq53'⟩ := h53.elim_bytes
  obtain ⟨b59, l59, u59, hq59, hq59'⟩ := h59.elim_bytes
  obtain ⟨b60, l60, u60, hq60, hq60'⟩ := h60.elim_bytes
  obtain ⟨b75, l75, u75, hq75, hq75'⟩ := h75.elim_bytes
  obtain ⟨b85, l85, u85, hq85, hq85'⟩ := h85.elim_bytes
  obtain ⟨b98, l98, u98, hq98, hq98'⟩ := h98.elim_bytes
  obtain ⟨b99, l99, u99, hq99, hq99'⟩ := h99.elim_bytes
  obtain ⟨b104, l104, u104, hq104, hq104'⟩ := h104.elim_bytes
  obtain ⟨b105, l105, u105, hq105, hq105'⟩ := h105.elim_bytes
  obtain ⟨b111, l111, u111, hq111, hq111'⟩ := h111.elim_bytes
  obtain ⟨b112, l112, u112, hq112, hq112'⟩ := h112.elim_bytes
  obtain ⟨b127, l127, u127, hq127, hq127'⟩ := h127.elim_bytes
  obtain ⟨b132, l132, u132, hq132, hq132'⟩ := h132.elim_bytes
  obtain ⟨b140, l140, u140, hq140, hq140'⟩ := h140.elim_bytes
  obtain ⟨b141, l141, u141, hq141, hq141'⟩ := h141.elim_bytes
  obtain ⟨b142, l142, u142, hq142, hq142'⟩ := h142.elim_bytes
  obtain ⟨b143, l143, u143, hq143, hq143'⟩ := h143.elim_bytes
  obtain ⟨b3, l3, u3, hq3, hq3'⟩ := h3.elim_bytes
  obtain ⟨b5, l5, u5, hq5, hq5'⟩ := h5.elim_bytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqr, hqr'⟩ := hr.elim24
  simp only [noneBytes, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at h0 ⊢
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_run 80 then (
    refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_⟩)
    · repeat rw [List.getElem?_set_ne (by omega)]
      exact List.getElem?_set_self (by (try simp only [List.length_set]); omega)
    · keep_only [o0, o1, hr]
      refine Ext.of_exec0 ?_ ?_ ?_
      · repeat first
          | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
          | (refine ShEq.set ?_ (.inr ?_); rotate_left; · exact hr)
        exact ShEq.refl _ _
      · intro i hi hs hk
        (try dsimp only at hs hk)
        repeat rw [List.getElem?_set_ne (by omega)]
      · refine dead_start ?_
        refine dead_keep (by (try beta_reduce); omega) ?_
        refine dead_of_list (l := [k + 27, k + 26, k + 25, k + 24, k + 23, k + 22, k + 21, k + 20, k + 19, k + 18, k + 17, k + 16, k + 15, k + 14, k + 13, k + 12, k + 11, k + 10, k + 9, k + 8, k + 7, k + 6, k + 5, k + 4, k + 3, k + 2, k + 1, k, k + 28, i5]) ?_ ?_
        · rintro i (⟨h1, h2⟩ | h)
          · exact List.mem_append_left [i5] (mem_off (l := [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 28]) (by decide) h1 h2)
          · subst h; simp
        · repeat refine dead_cons rfl ?_
          exact fun i h => absurd h (List.not_mem_nil))

/-- The return of `Some`. -/
theorem leave_some (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (P : List Allocation) (acc : List Access) (c k i5 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 : Int) (n kv : Nat) (av : Int) (hn : 24 * n ≤ 9223372036854775807) (hv : 0 < av ∧ av < 18446744073709551616)
    (hord : r < k ∧ k + 28 < i5) (h0 : P[k]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, x0, 8, .Stack, true, ()⟩) (a0 : LocalAddr x0 8 24) (hr : RetSlot P r raddr 24 8) (ar : LocalAddr raddr 8 24)
    (h1 : RetSlot P (k + 1) x1 16 8) (h2 : RetSlot P (k + 2) x2 8 8) (h12 : RetSlot P (k + 3) x12 0 1) (h17 : RetSlot P (k + 4) x17 8 8) (h18 : RetSlot P (k + 5) x18 0 1) (h35 : RetSlot P (k + 6) x35 8 8) (h36 : RetSlot P (k + 7) x36 0 1) (h46 : RetSlot P (k + 8) x46 8 8) (h47 : RetSlot P (k + 9) x47 0 1) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h59 : RetSlot P (k + 12) x59 8 8) (h60 : RetSlot P (k + 13) x60 0 1) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h98 : RetSlot P (k + 16) x98 8 8) (h99 : RetSlot P (k + 17) x99 0 1) (h104 : RetSlot P (k + 18) x104 8 8) (h105 : RetSlot P (k + 19) x105 1 1) (h111 : RetSlot P (k + 20) x111 8 8) (h112 : RetSlot P (k + 21) x112 0 1) (h127 : RetSlot P (k + 22) x127 16 8) (h132 : RetSlot P (k + 23) x132 0 1) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8) (h3 : RetSlot P (k + 28) x3 8 8) (h5 : RetSlot P i5 x5 24 8) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c') ∧
      P'[r]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, raddr, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = r) No (fun i => (k ≤ i ∧ i < k + 29) ∨ i = i5) P P')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨64⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  minirust_open hb hp
  minirust_only [BF.translation_bellman_ford]
  obtain ⟨o0, o1⟩ := hord
  obtain ⟨b1, l1, u1, hq1, hq1'⟩ := h1.elim_bytes
  obtain ⟨b2, l2, u2, hq2, hq2'⟩ := h2.elim_bytes
  obtain ⟨b12, l12, u12, hq12, hq12'⟩ := h12.elim_bytes
  obtain ⟨b17, l17, u17, hq17, hq17'⟩ := h17.elim_bytes
  obtain ⟨b18, l18, u18, hq18, hq18'⟩ := h18.elim_bytes
  obtain ⟨b35, l35, u35, hq35, hq35'⟩ := h35.elim_bytes
  obtain ⟨b36, l36, u36, hq36, hq36'⟩ := h36.elim_bytes
  obtain ⟨b46, l46, u46, hq46, hq46'⟩ := h46.elim_bytes
  obtain ⟨b47, l47, u47, hq47, hq47'⟩ := h47.elim_bytes
  obtain ⟨b52, l52, u52, hq52, hq52'⟩ := h52.elim_bytes
  obtain ⟨b53, l53, u53, hq53, hq53'⟩ := h53.elim_bytes
  obtain ⟨b59, l59, u59, hq59, hq59'⟩ := h59.elim_bytes
  obtain ⟨b60, l60, u60, hq60, hq60'⟩ := h60.elim_bytes
  obtain ⟨b75, l75, u75, hq75, hq75'⟩ := h75.elim_bytes
  obtain ⟨b85, l85, u85, hq85, hq85'⟩ := h85.elim_bytes
  obtain ⟨b98, l98, u98, hq98, hq98'⟩ := h98.elim_bytes
  obtain ⟨b99, l99, u99, hq99, hq99'⟩ := h99.elim_bytes
  obtain ⟨b104, l104, u104, hq104, hq104'⟩ := h104.elim_bytes
  obtain ⟨b105, l105, u105, hq105, hq105'⟩ := h105.elim_bytes
  obtain ⟨b111, l111, u111, hq111, hq111'⟩ := h111.elim_bytes
  obtain ⟨b112, l112, u112, hq112, hq112'⟩ := h112.elim_bytes
  obtain ⟨b127, l127, u127, hq127, hq127'⟩ := h127.elim_bytes
  obtain ⟨b132, l132, u132, hq132, hq132'⟩ := h132.elim_bytes
  obtain ⟨b140, l140, u140, hq140, hq140'⟩ := h140.elim_bytes
  obtain ⟨b141, l141, u141, hq141, hq141'⟩ := h141.elim_bytes
  obtain ⟨b142, l142, u142, hq142, hq142'⟩ := h142.elim_bytes
  obtain ⟨b143, l143, u143, hq143, hq143'⟩ := h143.elim_bytes
  obtain ⟨b3, l3, u3, hq3, hq3'⟩ := h3.elim_bytes
  obtain ⟨b5, l5, u5, hq5, hq5'⟩ := h5.elim_bytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqr, hqr'⟩ := hr.elim24
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at h0 ⊢
  obtain ⟨hv0, hv1⟩ := hv
  minirust_facts
  simp only [soloMachine] at ⊢
  minirust_run 80 then (
    refine Reaches.here (hJ _ ⟨_, _, _, rfl, ?_, ?_⟩)
    · repeat rw [List.getElem?_set_ne (by omega)]
      exact List.getElem?_set_self (by (try simp only [List.length_set]); omega)
    · keep_only [o0, o1, hr]
      refine Ext.of_exec0 ?_ ?_ ?_
      · repeat first
          | (refine ShEq.set ?_ (.inl ?_); rotate_left; · (try beta_reduce); omega)
          | (refine ShEq.set ?_ (.inr ?_); rotate_left; · exact hr)
        exact ShEq.refl _ _
      · intro i hi hs hk
        (try dsimp only at hs hk)
        repeat rw [List.getElem?_set_ne (by omega)]
      · refine dead_start ?_
        refine dead_keep (by (try beta_reduce); omega) ?_
        refine dead_of_list (l := [k + 27, k + 26, k + 25, k + 24, k + 23, k + 22, k + 21, k + 20, k + 19, k + 18, k + 17, k + 16, k + 15, k + 14, k + 13, k + 12, k + 11, k + 10, k + 9, k + 8, k + 7, k + 6, k + 5, k + 4, k + 3, k + 2, k + 1, k, k + 28, i5]) ?_ ?_
        · rintro i (⟨h1, h2⟩ | h)
          · exact List.mem_append_left [i5] (mem_off (l := [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 28]) (by decide) h1 h2)
          · subst h; simp
        · repeat refine dead_cons rfl ?_
          exact fun i h => absurd h (List.not_mem_nil))

end MiniRust.VGTest.AV0002
