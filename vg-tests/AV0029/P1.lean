import AV0029.Tac2
/-! From the entry to the head of the outer loop: the table is allocated. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix

theorem start_ok (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns) (I : Machine BasicMemory → Prop)
    (A : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (hk : A.length = k) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 16) (h3 : LocalAddr x3 8 8)
    (kw kv : Nat) (aw av : Int) (dW dV : Bytes) (n cap : Int) (hn0 : 0 ≤ n) (hn1 : n < 576460752303423488)
    (hw : A[kw]? = some ⟨dW.toArray, aw, 8, .Heap, true, ()⟩) (haw : LocalAddr aw 8 dW.length)
    (hv : A[kv]? = some ⟨dV.toArray, av, 8, .Heap, true, ()⟩) (hav : LocalAddr av 8 dV.length)
    (hdW : (dW.length : Int) = 8 * n) (hdV : (dV.length : Int) = 8 * n)
    (hT : TypedBytes (.Int ⟨.Unsigned, 8⟩) (.Int 0) (u64Bytes 0).toList)
    (hz : RefCallTo o prog gp fp vp ns.FromElem.usize_is_zero 8 8 .Bool 1 1 (u64Bytes 0).toList [.Init 1 none])
    (hc0 : 0 ≤ cap) (hc1 : cap + 1 < 288230376151711744)
    (hI : ∀ (C : Ctx) (m : Machine BasicMemory), C.Ok → C.k = k → C.r = r → C.raddr = raddr → C.n = n → C.cap = cap → C.dW = dW → C.dV = dV →
      C.nb = nb → C.ub = ub → C.cf = cf → C.callers = callers → C.out = out →
      OInv prog gp fp vp ns C A 1 false (List.replicate (8 * (cap + 1)).toNat (.Init 0 none)) m → I m) :
    Reaches o I (fun _ _ => False)
      (soloMachine prog gp fp vp
        (A ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
               ⟨(ptrBytes kw aw ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
               ⟨(ptrBytes kv av ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩,
               ⟨u64Bytes cap, x3, 8, .Stack, true, ()⟩])
        acc ({ func := Knap.translation_solve_knapsack_unbounded ns
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
                 (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨32⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  subst hk
  minirust_open hb hp
  simp only [Knap.c0, Knap.c1, Knap.c2, Knap.c3, Knap.c4, Knap.c5] at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [SliceLen.slice_len]
  minirust_call2 (kLen o prog gp fp vp ns.SliceLen h_SliceLen p_SliceLen kw aw dW n hdW (by show n < 1152921504606846976; omega) haw) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [FromElem.usize_from_elem]
  minirust_call_h (fromElem_zeroed_summary o prog gp fp vp ns.FromElem (.Int ⟨.Unsigned, 8⟩) 8 8 _ h_FromElem p_FromElem (by omega) (by omega) (by unfold ElemAlign; omega) (by rfl) (by omega) (.Int 0) (u64Bytes 0).toList (by rfl) hT hz (cap + 1) (by omega) (by omega)) entering 4
  obtain ⟨kb, ab, hkb, ⟨hb0, hb1, hb2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  minirust_split_new hcj hpost hkb
  simp only [vecHdr, vecPtr] at ⊢
  simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [RangeInclusiveNew.RangeInclusive_new]
  minirust_call2 (fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => rangeInclusiveNew_summary o prog gp fp vp ns.RangeInclusiveNew h_RangeInclusiveNew p_RangeInclusiveNew pre k r raddr x0 x1 x2 acc cf callers nb ub c out 1 cap) entering 3
  simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to_block 6 0
  refine Reaches.here ?_
  have hkw : kw < A.length := (List.getElem?_eq_some_iff.1 hw).1
  have hkv : kv < A.length := (List.getElem?_eq_some_iff.1 hv).1
  refine hI ⟨kw, kv, A.length, r, _, kb, _, _, _, aw, av, x0, x1, x2, x3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ab, _, _, _, raddr, n, cap, dW, dV, nb, ub, cf, callers, out⟩ _
    ?ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨_, _, _, ?base, ?rr, ?dead, rfl⟩
  case ok =>
    constructor
    all_goals simp only
    all_goals first | (clear * - hn0 hn1 hc0 hc1 hdW hdV hkw hkv hkb hb0 hb1 hb2; omega) | assumption | minirust_call_side | fail
  case dead =>
    refine Dead.iff.2 ?_
    refine LiveIn.append (LiveIn.lt (by intro j hj; simp only; omega)) ?_
    subst hkb
    repeat' first
      | with_reducible exact LiveIn.nil
      | (with_reducible refine LiveIn.cons (.inl ?_) ?_; rfl)
      | (with_reducible refine LiveIn.cons (.inr ?_) ?_)
      | with_reducible exact LiveIn.junk (by assumption)
      | with_reducible refine LiveIn.append ?_ ?_
      | (simp [oDead]; done)
      | (simp only [oDead, List.mem_cons, List.not_mem_nil, or_false]; omega)
      | fail
  case rr =>
    subst hkb
    mfind
  case base =>
    subst hkb
    constructor
    all_goals simp only
    all_goals first
      | (intro j hj; rw [List.getElem?_append_left hj]; done)
      | (rw [List.getElem?_append_left hkw]; exact hw)
      | (rw [List.getElem?_append_left hkv]; exact hv)
      | (simp only [List.length_replicate]; omega)
      | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      | mfind
      | mfindAny
      | fail
end AV0029
