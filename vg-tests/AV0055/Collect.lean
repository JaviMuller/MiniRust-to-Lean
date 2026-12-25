import AV0055.Defs

/-! AV-0055: `from_ring`'s closure, and `(0..n).map(closure).collect()`. -/

namespace MiniRust.VGTest.AV0055
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option autoImplicit false
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout

minirust_generic_library Clo from "program.json" fn 316 uses VecIndex, I64Clone

/-- **The closure `|k| r.buf[(r.head + k) % capacity].clone()`** of `from_ring`, on the index `i`. -/
theorem closure_to (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Clo.Names) (hb : Clo.Body prog ns) (hp : Clo.Ptrs fp ns)
    (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hn : 0 < ys.length) (pre : List Allocation) (kr kc kb : Nat) (ar ac ab : Int) (cap : Nat) (sp : Bytes)
    (hd sz i : Nat)
    (hR : pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd sz).toArray, ar, 8, .Stack, true, ()⟩) (har : LocalAddr ar 8 40)
    (hC : pre[kc]? = some ⟨u64Bytes ys.length, ac, 8, .Stack, true, ()⟩) (hac : LocalAddr ac 8 8)
    (hB : VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp)) (hhi : hd + i < U64_MOD) :
    ClosureTo o prog gp fp vp ns.from_ring__closure_0_ 24 8 usizeV ⟨i64T, 8, 8⟩ (cloEnv kr kc ar ac) (u64Bytes i).toList pre
      (i64Bytes (ys[(hd + i) % ys.length]'(Nat.mod_lt _ hn))) (cloEnv kr kc ar ac) pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, Clo.from_ring__closure_0_ ns, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab' kd dl dr hke hE L2 k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl0 hslot hr h0 h1 h2
  dsimp only [usizeV] at hslot hr h0 h1 h2 ⊢
  obtain ⟨hE, hea, heb⟩ := hE
  have hsame : (pre ++ L).set ke ⟨(dl ++ (cloEnv kr kc ar ac ++ dr)).toArray, ae, ab', kd, true, ()⟩ = pre ++ L := by
    obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.mp hE
    rw [← g2]; exact List.set_getElem_self g1
  rw [hsame]
  clear hsame
  have hkr : kr < pre.length := (List.getElem?_eq_some_iff.mp hR).1
  have hkc : kc < pre.length := (List.getElem?_eq_some_iff.mp hC).1
  have hkb : kb < pre.length := (List.getElem?_eq_some_iff.mp hB.2.2.1).1
  obtain ⟨hrl0, hker⟩ := hrl0
  have q1 : kr ≠ r := by omega
  have q2 : kc ≠ r := by omega
  have q3 : kb ≠ r := by omega
  clear hke hrl0 hkr hkc hkb
  replace hR := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hR)
  replace hC := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hC)
  replace hE := getElem?_append_of_some (l₂ := L2) hE
  replace hB := (hB.append L).append L2
  generalize pre ++ L ++ L2 = pre at *
  subst hk
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hRs, hR'⟩ := hslot.elim8
  have hB0 := hB
  obtain ⟨hc0, hc1, hK, hab, hdl⟩ := hB
  have hdl' := hdl
  simp only [List.length_append, i64Data_length] at hdl'
  have hm := Nat.mod_lt (hd + i) hn
  obtain ⟨v0, v1⟩ := (hys _ (List.getElem_mem hm)).bounds
  have Lm := buf_load (sp := sp) hm
  obtain ⟨t1, t2, t3, t4, t5⟩ := rem_facts ((hd : Int) + i) ys.length (by omega) (by omega) (by omega)
  have hmi : (((hd + i) % ys.length : Nat) : Int) = ((hd : Int) + i) % ys.length := by push_cast; rfl
  generalize ys[(hd + i) % ys.length] = v at *
  rw [show 8 * ((hd + i) % ys.length) = (8 * (((hd : Int) + i) % ys.length)).toNat by omega] at Lm
  have hea' : (ae + (dl.length : Int)) % 8 = 0 := by exact_mod_cast hea
  have he1 : ae + (dl.length : Int) + 24 < U64_MOD := by
    have h1 := heb.2.2
    have h2 : (cloEnv kr kc ar ac).length = 24 := by simp [ptrBytes]
    rw [h2] at h1; push_cast at h1; omega
  have he0 : 0 < ae + (dl.length : Int) := by have := heb.2.1; omega
  clear heb
  have g0 : (0 : Int) ≤ hd := by omega
  have g1 : (0 : Int) ≤ i := by omega
  have g2 : (hd : Int) + i < U64_MOD := by omega
  have g7 : (hd : Int) < U64_MOD := by omega
  have g8 : (i : Int) < U64_MOD := by omega
  have g3 : (0 : Int) < ys.length := by omega
  have g4 : (ys.length : Int) ≤ cap := by omega
  have g5 : (ys.length : Int) < U64_MOD := by omega
  have g6 : 8 * (((hd : Int) + i) % ys.length) + 8 ≤ (i64Data ys ++ sp).length := by rw [hdl]; omega
  clear hys hmi hdl' hm hhi hn hea
  generalize i64Data ys ++ sp = d at *
  generalize (ys.length : Int) = n at *
  generalize (hd : Int) = h at *
  generalize (i : Int) = j at *
  generalize (sz : Int) = s at *
  generalize hme : (h + j) % n = m at *
  have hI := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    vecIndex_summary o prog gp fp vp ns.VecIndex i64T 8 8 h_VecIndex p_VecIndex rfl (by decide) (by decide) (.inr (.inr (.inr rfl)))
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kr ar .Stack [] ((u64Bytes h).toList ++ (u64Bytes s).toList) kb ab cap n m d
  have hCl := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    clone_elem o prog gp fp vp ns.I64Clone h_I64Clone p_I64Clone pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kb ab d m v
  simp only [cloEnv, ringBytes, vecHdr, vecPtr, ptrBytes, u64Bytes, List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero, List.toList_toArray,
    List.cons_append, List.append_assoc, Nat.cast_ofNat] at hI hCl hR hC hE ⊢
  obtain ⟨r1, r2, r3⟩ := har
  minirust_facts
  simp only [callFrame2, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to [VecIndex.Vec_index]
  minirust_call2 hI entering 3
  simp only [soloMachine] at ⊢
  minirust_tidy
  minirust_steps_to [I64Clone.impls_clone]
  minirust_call2 hCl entering 2
  simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil] at ⊢
  minirust_tidy
  repeat (first | minirust_step | omega)
  minirust_return_any

/-- The fields of the closure's environment. -/
abbrev envF : List (Nat × Ty) := [(0, sharedRefTy 24 8), (8, sharedRefTy 8 8), (16, sharedRefTy 8 8)]
/-- The fields of `Map<Range<usize>, closure>`. -/
abbrev mapF : List (Nat × Ty) := [(24, (iterV rangeF).ty), (0, .Tuple envF ⟨24, 8, none⟩ none)]

theorem env_typed {pre : List Allocation} {kr kc : Nat} {ar ac cap n hd sz c : Int} {pb : Bytes} (hpb : pb.length = 8)
    (hR : pre[kr]? = some ⟨(ringBytes cap pb n hd sz).toArray, ar, 8, .Stack, true, ()⟩) (har : LocalAddr ar 8 40)
    (hC : pre[kc]? = some ⟨u64Bytes c, ac, 8, .Stack, true, ()⟩) (hac : LocalAddr ac 8 8) :
    ∃ v, TypedAt pre (.Tuple envF ⟨24, 8, none⟩ none) v (cloEnv kr kc ar ac) := by
  obtain ⟨r1, r2, r3⟩ := har
  obtain ⟨c1, c2, c3⟩ := hac
  have hv : (vecHdr cap pb n).length = 24 := by simp [vecHdr, u64Bytes, hpb]
  have hu : ∀ x, (u64Bytes x).toList.length = 8 := fun x => by simp [u64Bytes]
  have t1 := TypedAt.ref (pre := pre) (k := kr) (ax := ar) (ab := 8) (kd := .Stack) (dl := []) (m := vecHdr cap pb n)
    (dr := (u64Bytes hd).toList ++ (u64Bytes sz).toList) (sz := 24) (al := 8) (by simpa using hR) hv (by decide) (by decide)
    (by simpa using r1) ⟨by simp, r2, by simp [hv, hu]; omega⟩ .Immutable
  have t2 := TypedAt.ref (pre := pre) (k := kr) (ax := ar) (ab := 8) (kd := .Stack) (dl := vecHdr cap pb n) (m := (u64Bytes hd).toList)
    (dr := (u64Bytes sz).toList) (sz := 8) (al := 8) (by simpa using hR) (hu _) (by decide) (by decide)
    (by rw [hv]; omega) ⟨by simp, r2, by simp [hv, hu]; omega⟩ .Immutable
  have t3 := TypedAt.ref (pre := pre) (k := kc) (ax := ac) (ab := 8) (kd := .Stack) (dl := []) (m := (u64Bytes c).toList)
    (dr := []) (sz := 8) (al := 8) (by simpa using hC) (hu _) (by decide) (by decide)
    (by simpa using c1) ⟨by simp, c2, by simp [hu]; omega⟩ .Immutable
  rw [hv] at t2
  simp only [List.length_nil, Nat.cast_zero, Int.add_zero, Nat.cast_ofNat] at t1 t2 t3
  refine ⟨_, TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons t1 (n := 8) rfl (by simp [ptrBytes]) rfl
    (FieldsAt.cons t2 (n := 8) rfl (by simp [ptrBytes]) rfl
      (FieldsAt.cons t3 (n := 8) rfl (by simp [ptrBytes]) rfl (show FieldsAt pre _ [] [] from trivial)))) (hpad := ?_)⟩
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have e2 : (sharedRefTy 24 8).sizeN = 8 := rfl
  have e3 : (sharedRefTy 8 8).sizeN = 8 := rfl
  rw [e2, e3] at hf
  simp [ptrBytes] at hi; omega

theorem map_layout (kr kc : Nat) (ar ac : Int) (s e : Int) :
    MapLayout rangeF envF 24 8 mapF 40 ((u64Bytes s).toList ++ (u64Bytes e).toList) (cloEnv kr kc ar ac)
      (cloEnv kr kc ar ac ++ ((u64Bytes s).toList ++ (u64Bytes e).toList)) :=
  ⟨rfl, by decide, .inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `(0..sz).map(closure)`: the pair, in any memory that holds the ring and the capacity below the return place. -/
theorem map_ring (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IterMap.Names) (hb : IterMap.Body prog ns mapF 40 rangeF envF 24 8) (hp : IterMap.Ptrs fp ns) (sz : Nat) (hsz : sz < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kr kc : Nat) (ar ac cap n hd s2 cc : Int) (kb : Nat) (ab : Int),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 → LocalAddr x0 8 40 → LocalAddr x1 8 16 → LocalAddr x2 8 24 →
      pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) n hd s2).toArray, ar, 8, .Stack, true, ()⟩ → LocalAddr ar 8 40 →
      pre[kc]? = some ⟨u64Bytes cc, ac, 8, .Stack, true, ()⟩ → LocalAddr ac 8 8 → kr < r → kc < r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (cloEnv kr kc ar ac ++ ((u64Bytes 0).toList ++ (u64Bytes sz).toList)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨((u64Bytes 0).toList ++ (u64Bytes sz).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(cloEnv kr kc ar ac).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (IterMap.Range_map ns mapF 40 rangeF envF 24 8) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kr kc ar ac cap n hd s2 cc kb ab hk hslot hr h0 h1 h2 hR har hC hac hkr hkc
  have hrl : r < pre.length := (List.getElem?_eq_some_iff.mp hslot.elim.choose_spec.2.2).1
  have e : pre = pre.take r ++ pre.drop r := (List.take_append_drop r pre).symm
  have hR' : (pre.take r)[kr]? = _ := (List.getElem?_take_of_lt hkr).trans hR
  have hC' : (pre.take r)[kc]? = _ := (List.getElem?_take_of_lt hkc).trans hC
  obtain ⟨vf, hF⟩ := env_typed (by simp [ptrBytes]) hR' har hC' hac
  obtain ⟨-, -, f, ls, bl, st, hf, hn, H⟩ := iterMap o prog gp fp vp ns mapF 40 rangeF envF 24 8 hb hp (.inr (.inr (.inr rfl))) rfl _ _ _
    (map_layout kr kc ar ac 0 sz) (by simp [u64Bytes]) (by simp [ptrBytes]) (pre.take r) _ vf
    (by exact_mod_cast TypedAt.range (s := 0) (e := sz) (by decide) hsz) hF
  obtain rfl := FnIn.inj hn hb.Range_map
  have hst : (3 : Nat) = st := by have := congrArg (fun g => g.start.id) hf; exact this
  subst hst
  have := H (pre.drop r) k r raddr x0 x1 x2 acc cf callers nb ub c out (by rw [← e]; exact hk) (by simp only [Behind, List.length_take]; omega) (by rw [← e]; exact hslot) hr h0 h1 h2
  rw [← e] at this
  exact this

/-- What `from_ring` collects: `m` elements of the ring from `hd` on. -/
abbrev ringList (ys : List Int) (hd m : Nat) : List Int := (List.range m).map fun i => ys.getD ((hd + i) % ys.length) 0

theorem i64Data_map {f : Nat → Int} : ∀ l : List Nat, i64Data (l.map f) = l.flatMap fun i => i64Bytes (f i)
  | [] => rfl
  | a :: l => by rw [List.map_cons, i64Data_cons, i64Data_map l, List.flatMap_cons]

/-- The functions that `collect` runs for `(0..sz).map(closure)`, with the equations between their names. -/
structure CollectFns (prog : Program) (fp : Map FnName (ThinPointer BasicProvenance)) (nsC : Collect.Names) (nsK : Clo.Names) : Prop where
  bC : Collect.Body prog nsC 40 mapF 8 8
  pC : Collect.Ptrs fp nsC
  bK : Clo.Body prog nsK
  pK : Clo.Ptrs fp nsK
  rest : ∃ (nsF : ForEach.Names) (nsR : RangeFoldUnit.Names) (nsH : MapSizeHint.Names) (nsS : RangeSizeHint.Names),
    ForEach.Body prog nsF mapF 40 rangeF envF 24 8 48 ∧ ForEach.Ptrs fp nsF ∧
    RangeFoldUnit.Body prog nsR 48 envF 24 8 usizeV.ty i64T 8 8 8 ∧ RangeFoldUnit.Ptrs fp nsR ∧
    MapSizeHint.Body prog nsH mapF 40 ∧ MapSizeHint.Ptrs fp nsH ∧ RangeSizeHint.Body prog nsS ∧ RangeSizeHint.Ptrs fp nsS ∧
    nsC.FromIterNested.Map_size_hint = nsH.Map_size_hint ∧ nsC.FromIterNested.ExtendTrusted.Map_size_hint = nsH.Map_size_hint ∧
    nsH.range_size_hint = nsS.range_size_hint ∧ nsF.MapFoldUnit.Range_fold = nsR.Range_fold ∧
    nsC.FromIterNested.ExtendTrusted.Map_for_each = nsF.Map_for_each ∧
    nsR.MapFoldCallUnit.range_three__closure_0_ = nsK.from_ring__closure_0_

/-- `.collect::<Vec<i64>>()` of `(0..m).map(closure)`, `0 < m`, in any memory that holds the ring, the capacity and the buffer. -/
theorem collect_ring (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsK : Clo.Names) (H : CollectFns prog fp nsC nsK)
    (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hd m : Nat) (hh : hd < ys.length) (h0m : 0 < m) (hm : m ≤ ys.length)
    (hmb : 8 * m < OBJECT_BYTES_SUP) (hyb : ys.length ≤ VEC_WORDS_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kr kc kb : Nat) (ar ac ab : Int) (cap : Nat) (sp : Bytes),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 40 →
      pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd m).toArray, ar, 8, .Stack, true, ()⟩ → LocalAddr ar 8 40 →
      pre[kc]? = some ⟨u64Bytes ys.length, ac, 8, .Stack, true, ()⟩ → LocalAddr ac 8 8 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp) →
      Reaches o (fun m' => ∃ (kn : Nat) (an : Int), k ≤ kn ∧ (LocalAddr an 8 (8 * m) ∧ Fresh pre an (8 * m)) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr m (ptrBytes kn an) m).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(i64Data (ringList ys hd m)).toArray, an, 8, .Heap, true, ()⟩) cf callers nb out m')
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(cloEnv kr kc ar ac ++ ((u64Bytes 0).toList ++ (u64Bytes m).toList)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC 40 mapF 8 8) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kr kc kb ar ac ab cap sp hk hslot hr h0 h1 hR har hC hac hB
  obtain ⟨bC, pC, bK, pK, nsF, nsR, nsH, nsS, b1, p1, b2, p2, b3, p3, b4, p4, e1, e2, e3, e4, e5, e6⟩ := H
  obtain ⟨vf, hF⟩ := env_typed (by simp [ptrBytes]) hR har hC hac
  have hn : 0 < ys.length := by omega
  have hget : ∀ i, ys.getD ((hd + i) % ys.length) 0 = ys[(hd + i) % ys.length]'(Nat.mod_lt _ hn) := fun i =>
    (List.getElem_eq_getD (h := Nat.mod_lt _ hn) 0).symm
  have := collectRange_summary o prog gp fp vp nsC nsF nsR nsH nsS mapF envF 40 24 8 48 i64T 8 8 bC pC b1 p1 b2 p2 b3 p3 b4 p4 e1 e2 e3 e4 e5
    rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (.inr (.inr (.inr rfl))) rfl (by decide) 0 rfl rfl (by decide) pre 0 m (by decide) (by omega)
    (fun i => i64Bytes (ys.getD ((hd + i) % ys.length) 0)) (fun _ => cloEnv kr kc ar ac) (fun _ _ => by simp [ptrBytes]) (fun _ _ => rfl)
    (fun i _ => ⟨_, by
      have hI := hys _ (List.getElem_mem (Nat.mod_lt (hd + i) hn))
      rw [← hget] at hI
      exact TypedAt.int (it := ⟨.Signed, 8⟩) pre (encodeInt_i64 hI) (by decide)⟩)
    (fun i hi => by
      have := closure_to o prog gp fp vp nsK bK pK ys hys hn pre kr kc kb ar ac ab cap sp hd m i hR har hC hac hB (by omega)
      rw [e6]
      simp only [hget, Nat.zero_add]
      exact this)
    _ (map_layout kr kc ar ac _ _) vf hF h0m (by rw [Nat.sub_zero, Nat.cast_ofNat]; omega) k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  simp only [Nat.sub_zero, ← i64Data_map] at this
  refine this.mono ?_ (fun _ _ h => h)
  rintro m' ⟨kn, an, q1, ⟨q2, q3, q4, q5⟩, q6⟩
  exact ⟨kn, an, q1, ⟨⟨by exact_mod_cast q2, q3, by push_cast; exact_mod_cast q4⟩, by exact_mod_cast q5⟩, q6⟩

/-- `collect` of the empty range, in any memory that holds the ring, the capacity and the buffer. -/
theorem collect_ring0 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsK : Clo.Names) (H : CollectFns prog fp nsC nsK)
    (ys : List Int) (hys : ∀ y ∈ ys, I64 y) (hd : Nat) (hh : hd < ys.length) (hyb : ys.length ≤ VEC_WORDS_MAX) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kr kc kb : Nat) (ar ac ab : Int) (cap : Nat) (sp : Bytes),
      pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 40 →
      pre[kr]? = some ⟨(ringBytes cap (ptrBytes kb ab) ys.length hd 0).toArray, ar, 8, .Stack, true, ()⟩ → LocalAddr ar 8 40 →
      pre[kc]? = some ⟨u64Bytes ys.length, ac, 8, .Stack, true, ()⟩ → LocalAddr ac 8 8 →
      VecBuf 8 8 pre cap (some (kb, ab)) (i64Data ys ++ sp) →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(cloEnv kr kc ar ac ++ ((u64Bytes 0).toList ++ (u64Bytes 0).toList)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC 40 mapF 8 8) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kr kc kb ar ac ab cap sp hk hslot hr h0 h1 hR har hC hac hB
  obtain ⟨bC, pC, bK, pK, nsF, nsR, nsH, nsS, b1, p1, b2, p2, b3, p3, b4, p4, e1, e2, e3, e4, e5, e6⟩ := H
  obtain ⟨vf, hF⟩ := env_typed (by simp [ptrBytes]) hR har hC hac
  have hn : 0 < ys.length := by omega
  exact collectRange_zero_summary o prog gp fp vp nsC nsF nsR nsH nsS mapF envF 40 24 8 48 i64T 8 8 bC pC b1 p1 b2 p2 b3 p3 b4 p4 e1 e2 e3 e4 e5
    rfl (by decide) (by decide) (.inr (.inr (.inr rfl))) rfl (.inr (.inr (.inr rfl))) rfl (by decide) 0 rfl rfl (by decide) pre 0 0 (by decide) (by decide)
    (fun _ => i64Bytes 0) (fun _ => cloEnv kr kc ar ac) (fun _ _ => by simp [ptrBytes]) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    _ (map_layout kr kc ar ac _ _) vf hF (Nat.le_refl 0) k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1

end MiniRust.VGTest.AV0055
