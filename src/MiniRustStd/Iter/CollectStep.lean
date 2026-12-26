import MiniRustStd.Iter.StepBySizeHint
import MiniRustStd.Iter.MapCollect
/-!
# `(a..e).step_by(k).collect::<Vec<i64>>()`

From `size_hint` and `for_each` (`collect_summary`).
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

theorem TypedAt.i64 {pre : List Allocation} {v : Int} (hv : I64 v) : TypedAt pre (.Int ⟨.Signed, 8⟩) (.Int v) (i64Bytes v) := by
  have h := I64.bounds hv
  exact TypedAt.int pre (encodeInt_i64 hv) (by decide)

/-- A new `StepBy<Range<i64>>` is a valid value. -/
theorem stepTyped {pre : List Allocation} {s e : Int} (hs : I64 s) (he : I64 e) {d : Nat} (hd : d < U64_MOD) (b : Bool) :
    ∃ v, TypedAt pre (mapV stepF 32).ty v (stepBytes s e d b) := by
  have h2 : TypedAt pre (.Int ⟨.Unsigned, 8⟩) (.Int d) (u64Bytes d).toList :=
    TypedAt.int pre (Entry.encodeInt_u64 (by omega) (by exact_mod_cast hd)) (by decide)
  have h1 : TypedAt pre (.Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩)] ⟨16, 8, none⟩ none) (.Tuple [.Int s, .Int e]) (i64Bytes s ++ i64Bytes e) := by
    refine TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons (TypedAt.i64 hs) (n := 8) rfl (by simp [i64Bytes, i64LE]) rfl
      (FieldsAt.cons (TypedAt.i64 he) (n := 8) rfl (by simp [i64Bytes, i64LE]) rfl (show FieldsAt pre _ [] [] from trivial))) (hpad := ?_)
    intro i hi hf
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
    have e2 : (Ty.Int ⟨.Signed, 8⟩).sizeN = 8 := rfl
    rw [e2] at hf
    simp [i64Bytes, i64LE] at hi; omega
  have h3 : TypedAt pre .Bool (.Bool b) [.Init (if b then 1 else 0) none] := TypedAt.bool pre b
  refine ⟨.Tuple [.Tuple [.Int s, .Int e], .Int d, .Bool b], ?_⟩
  refine TypedAt.tuple (hl := rfl) (hf := FieldsAt.cons h1 (n := 16) rfl (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) rfl
    (FieldsAt.cons h2 (n := 8) rfl (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) rfl
      (FieldsAt.cons h3 (n := 1) rfl (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) rfl (show FieldsAt pre _ [] [] from trivial)))) (hpad := ?_)
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false] at hf
  have e1 : (Ty.Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩)] ⟨16, 8, none⟩ none).sizeN = 16 := rfl
  have e2 : (Ty.Int ⟨.Unsigned, 8⟩).sizeN = 8 := rfl
  have e3 : Ty.Bool.sizeN = 1 := rfl
  rw [e1, e2, e3] at hf
  simp only [stepBytes, i64Bytes, i64LE, u64Bytes, List.map_cons, List.map_nil, List.toList_toArray, List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hi
  have h5 : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`StepBy<Range<i64>>::for_each`** fills a new `Vec` with `y 0 = a`, `y 1`, …, `y (cnt - 1)`, `d + 1` apart and below `e`. -/
theorem stepFills (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepForEach.Names) (hb : StepForEach.Body prog ns) (hp : StepForEach.Ptrs fp ns)
    (d : Nat) (hd : d < U64_MOD) (y : Nat → Int) (cnt : Nat) (hy : ∀ i, y (i + 1) = y i + d + 1) (a e : Int) (ha : I64 a) (he : I64 e) (hya : y 0 = a)
    (hin : ∀ i, i < cnt → I64 (y i) ∧ y i < e) (hout : e ≤ y cnt) (hsz : 8 * cnt ≤ I64_MAX) (pre : List Allocation) :
    ForEachFills o prog gp fp vp ns.StepBy_for_each (mapV stepF 32) (stepBytes a e d true) 8 8 cnt ((List.range cnt).flatMap fun i => i64Bytes (y i)) pre := by
  intro A kx ax p hA hkx hX hax hB
  obtain ⟨hax1, hax2, hax3⟩ := id hax
  have hal : ElemAlign 8 := by simp [ElemAlign]
  have hpl := vecPtr_length 8 p
  have hhl : ((u64Bytes cnt).toList ++ vecPtr 8 p).length = 16 := by simp [u64Bytes, hpl]
  have hp0 : 0 < vecAddr 8 p ∧ vecAddr 8 p < U64_MOD := by
    rcases p with _ | ⟨kb, ab⟩
    · simp only [vecAddr]; omega
    · obtain ⟨-, -, -, h1, h2, h3⟩ := hB; simp only [vecAddr]; constructor <;> omega
  have hhdr : ∀ (B : List Allocation), B[kx]? = A[kx]? →
      B[kx]? = some ⟨(((u64Bytes cnt).toList ++ vecPtr 8 p) ++ ((u64Bytes (0 : Nat)).toList ++ [])).toArray, ax, 8, .Stack, true, ()⟩ := fun B h => by
    rw [h, hX]; simp [vecHdr]
  have hcast : ax + (((u64Bytes cnt).toList ++ vecPtr 8 p).length : Nat) = ax + 16 := by rw [hhl]; rfl
  have hel : ∀ n, (extendEnv kx (ax + 16) n (vecPtr 8 p)).length = 24 := fun n => by simp [extendEnv, ptrBytes, u64Bytes, hpl]
  -- the writer's environment is a valid value in every memory that has the header
  have hW : ∀ (B : List Allocation), B[kx]? = A[kx]? → ∀ n : Nat, n < U64_MOD →
      ∃ v, TypedAt B writerV.ty v (extendEnv kx (ax + 16) n (vecPtr 8 p)) := fun B h n hn => by
    have := extendEnv_typed (al := 8) (n := n) (hhdr B h) (by rw [hhl]; push_cast; omega) ⟨by simp, hax2, by rw [hhl]; simpa using hax3⟩ hn hp0.1 hp0.2
    rwa [hcast] at this
  let g : Nat → Bytes := fun i => i64Bytes (y i)
  have hg : ∀ i, i < cnt → (g i).length = 8 := fun i _ => by simp [g, i64Bytes, i64LE]
  have hP : (setBuf A 8 (fillBuf 8 cnt g cnt) p)[kx]? = A[kx]? := by
    rcases p with _ | ⟨kb, ab⟩
    · rfl
    · exact List.getElem?_set_ne hB.2.1
  have hbs := hb.StepSpecFold
  have hps := hp.StepSpecFold
  have hrow : FirstRow o prog gp fp vp ns.StepSpecFold.ExtendCall.call__closure_0_ g (extendEnv kx (ax + 16) cnt (vecPtr 8 p))
      (setBuf A 8 (fillBuf 8 cnt g cnt) p) cnt (extendEnv kx (ax + 16) 0 (vecPtr 8 p)) A := by
    rcases p with _ | ⟨kb, ab⟩
    · obtain rfl : cnt = 0 := hB
      exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hB
      have hkbl := (List.getElem?_eq_some_iff.mp h3).1
      have hcall : ∀ m, m < cnt → FoldClosureTo o prog gp fp vp ns.StepSpecFold.ExtendCall.call__closure_0_ 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩
          (extendEnv kx (ax + 16) m (ptrBytes kb ab)) [] (g m) (A.set kb ⟨(fillBuf 8 cnt g m).toArray, ab, 8, .Heap, true, ()⟩) []
          (extendEnv kx (ax + 16) (m + 1) (ptrBytes kb ab)) (A.set kb ⟨(fillBuf 8 cnt g (m + 1)).toArray, ab, 8, .Heap, true, ()⟩) := fun m hm => by
        have hlen := fillBuf_length (m := m) hg (by omega)
        have := extendCall o prog gp fp vp ns.StepSpecFold.ExtendCall (.Int ⟨.Signed, 8⟩) 8 8 hbs.ExtendCall hps.ExtendCall rfl (by omega) (by omega) hal (by omega)
          (A.set kb ⟨(fillBuf 8 cnt g m).toArray, ab, 8, .Heap, true, ()⟩) _ (g m) (hg m hm) (TypedAt.i64 (hin m hm).1) kx (ax + 16) ⟨by omega, by omega, by omega⟩
          m kb ab .Heap (fillBuf 8 cnt g m) (List.getElem?_set_self hkbl) (by rw [hlen]; exact h4) (by omega) (by omega)
        rwa [List.set_set, fillBuf_succ hg hm] at this
      have hrows : ∀ j m, m + j = cnt → FoldRow o prog gp fp vp (fun _ => True) ns.StepSpecFold.ExtendCall.call__closure_0_ 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ g []
          (extendEnv kx (ax + 16) cnt (ptrBytes kb ab)) (A.set kb ⟨(fillBuf 8 cnt g cnt).toArray, ab, 8, .Heap, true, ()⟩)
          j m [] (extendEnv kx (ax + 16) m (ptrBytes kb ab)) (A.set kb ⟨(fillBuf 8 cnt g m).toArray, ab, 8, .Heap, true, ()⟩) := by
        intro j
        induction j with
        | zero => intro m hm; obtain rfl : m = cnt := by omega
                  exact ⟨rfl, rfl, rfl⟩
        | succ j ih =>
          intro m hm
          exact ⟨trivial, ⟨_, TypedAt.i64 (hin m (by omega)).1⟩, [], _, _, hcall m (by omega), ⟨_, TypedAt.unit _⟩, rfl, ih (m + 1) (by omega)⟩
      have h0 : A.set kb ⟨(fillBuf 8 cnt g 0).toArray, ab, 8, .Heap, true, ()⟩ = A := by
        rw [fillBuf_zero]; exact List.set_of_getElem?_eq h3
      show FirstRow o prog gp fp vp _ g (extendEnv kx (ax + 16) cnt (ptrBytes kb ab)) (A.set kb ⟨(fillBuf 8 cnt g cnt).toArray, ab, 8, .Heap, true, ()⟩) cnt
        (extendEnv kx (ax + 16) 0 (ptrBytes kb ab)) A
      match cnt, hcall, hrows, h0, hW with
      | 0, _, _, h0, _ => exact ⟨rfl, h0.symm⟩
      | c + 1, hcall, hrows, h0, hW =>
        have h5 := hcall 0 (by omega)
        rw [h0] at h5
        obtain ⟨v, hv⟩ := hW (A.set kb ⟨(fillBuf 8 (c + 1) g 1).toArray, ab, 8, .Heap, true, ()⟩) (List.getElem?_set_ne h2) 1 (by omega)
        exact ⟨_, _, h5, ⟨_, hv.tuple1 rfl (by omega) (by omega) (hel 1)⟩, hrows c 1 (by omega)⟩
  have hdrop := forEachDrop o prog gp fp vp ns.StepSpecFold.ForEachDrop hbs.ForEachDrop hps.ForEachDrop (setBuf A 8 (fillBuf 8 cnt g cnt) p) kx ax .Stack
    ((u64Bytes cnt).toList ++ vecPtr 8 p) [] 0 cnt (by omega) (vecPtr 8 p) (hhdr _ hP) ⟨hax1, hax2, by rw [hhl]; simpa using hax3⟩ (by rw [hhl]) hpl
  have hh2 : List.toArray (((u64Bytes cnt).toList ++ vecPtr 8 p) ++ ((u64Bytes cnt).toList ++ [])) = List.toArray (vecHdr cnt (vecPtr 8 p) cnt) := by
    simp [vecHdr]
  rw [hcast, hh2] at hdrop
  obtain ⟨vw, hW0⟩ := hW A rfl 0 (by omega)
  have h1 := stepSpecFold o prog gp fp vp ns.StepSpecFold hbs hps d hd y cnt hy e he hin hout _ (hel cnt) _ _ hdrop _ a ha hya _ A
    (hW0.tuple1 rfl (by omega) (by omega) (hel 0)) (hel 0) hrow
  obtain ⟨vM, hM⟩ := stepTyped (pre := A) ha he hd true
  have := stepForEach o prog gp fp vp ns hb hp (stepBytes a e d true) _ (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) (hel 0) A _ _ vw hM hW0 h1
  rw [fillBuf_all] at this
  exact this

/-- The elements of `(a..e).step_by(d + 1)`. -/
def stepElem (a : Int) (d : Nat) (i : Nat) : Int := a + i * (d + 1)

theorem stepElem_succ (a : Int) (d i : Nat) : stepElem a d (i + 1) = stepElem a d i + d + 1 := by
  simp only [stepElem]; push_cast; rw [Int.add_mul, Int.one_mul]; omega

theorem stepElem_lt {a e : Int} {d i : Nat} (h : i < stepCount a e d) : a ≤ stepElem a d i ∧ stepElem a d i < e := by
  unfold stepCount at h
  split at h
  · have h1 : i * (d + 1) ≤ ((e - a).toNat - 1) / (d + 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.div_mul_le_self ((e - a).toNat - 1) (d + 1)
    have h3 : ((i * (d + 1) : Nat) : Int) = i * (d + 1) := by push_cast; rfl
    simp only [stepElem]; omega
  · omega

theorem stepElem_end (a e : Int) (d : Nat) : e ≤ stepElem a d (stepCount a e d) := by
  unfold stepCount
  split
  · have h1 := Nat.lt_mul_div_succ ((e - a).toNat - 1) (show 0 < d + 1 by omega)
    generalize ((e - a).toNat - 1) / (d + 1) = q at *
    have h3 : (((d + 1) * (q + 1) : Nat) : Int) = ((1 + q : Nat) : Int) * (d + 1) := by rw [Nat.add_comm q 1]; push_cast; exact Int.mul_comm _ _
    simp only [stepElem]; omega
  · simp only [stepElem, Int.natCast_zero, Int.zero_mul]; omega

/-- **`(a..e).step_by(d + 1).collect::<Vec<i64>>()`**, `a < e`: a `Vec` with the elements `a`, `a + (d + 1)`, … below `e`, of that capacity. -/
theorem collectStep_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : StepForEach.Names) (nsH : StepSizeHint.Names)
    (hbC : Collect.Body prog nsC 32 stepF 8 8) (hpC : Collect.Ptrs fp nsC)
    (hbF : StepForEach.Body prog nsF) (hpF : StepForEach.Ptrs fp nsF) (hbH : StepSizeHint.Body prog nsH) (hpH : StepSizeHint.Ptrs fp nsH)
    (hn1 : nsH.StepBy_size_hint = nsC.FromIterNested.Map_size_hint) (hn2 : nsH.StepBy_size_hint = nsC.FromIterNested.ExtendTrusted.Map_size_hint)
    (hn3 : nsF.StepBy_for_each = nsC.FromIterNested.ExtendTrusted.Map_for_each)
    (a e : Int) (ha : I64 a) (he : I64 e) (d : Nat) (hd : d + 1 < U64_MOD) (pre : List Allocation)
    (hae : a < e) (hcs : 8 * stepCount a e d ≤ VEC_BYTES_MAX) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 32 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % 8 = 0 ∧ 0 < an ∧ an + (8 : Nat) * (stepCount a e d : Nat) < U64_MOD ∧ Fresh pre an ((8 : Nat) * (stepCount a e d : Nat))) ∧
          CallExitH prog gp fp vp pre r raddr 8 (vecHdr (stepCount a e d : Nat) (vecPtr 8 (some (kn, an))) (stepCount a e d : Nat)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨((List.range (stepCount a e d)).flatMap fun i => i64Bytes (stepElem a d i)).toArray, an, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(stepBytes a e d true).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC 32 stepF 8 8) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hc0 : 0 < stepCount a e d := by unfold stepCount; rw [ite_eq_left hae]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
  obtain ⟨v, hv⟩ := stepTyped (pre := pre) ha he (show d < U64_MOD by omega) true
  have hh := stepSizeHint o prog gp fp vp nsH hbH hpH a e ha he d hd pre
  have hb1 := I64.bounds ha
  have hb2 := I64.bounds he
  exact collect_summary o prog gp fp vp nsC 32 stepF 8 8 hbC hpC (by omega) (by omega) (by simp [ElemAlign]) (by omega) (by omega) (by omega) _
    (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) v pre hv (stepCount a e d) _ hc0 (by exact_mod_cast hcs) (hn1 ▸ hh) (hn2 ▸ hh)
    (hn3 ▸ stepFills o prog gp fp vp nsF hbF hpF d (by omega) (stepElem a d) _ (stepElem_succ a d) a e ha he (by simp [stepElem])
      (fun i hi => ⟨by have := stepElem_lt hi; simp only [I64_iff]; omega, (stepElem_lt hi).2⟩) (stepElem_end a e d) (by omega) pre)

/-- `collectStep_summary` of an empty range: the empty `Vec`, without a buffer. -/
theorem collectStep_zero_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (nsC : Collect.Names) (nsF : StepForEach.Names) (nsH : StepSizeHint.Names)
    (hbC : Collect.Body prog nsC 32 stepF 8 8) (hpC : Collect.Ptrs fp nsC)
    (hbF : StepForEach.Body prog nsF) (hpF : StepForEach.Ptrs fp nsF) (hbH : StepSizeHint.Body prog nsH) (hpH : StepSizeHint.Ptrs fp nsH)
    (hn1 : nsH.StepBy_size_hint = nsC.FromIterNested.Map_size_hint) (hn2 : nsH.StepBy_size_hint = nsC.FromIterNested.ExtendTrusted.Map_size_hint)
    (hn3 : nsF.StepBy_for_each = nsC.FromIterNested.ExtendTrusted.Map_for_each)
    (a e : Int) (ha : I64 a) (he : I64 e) (d : Nat) (hd : d + 1 < U64_MOD) (pre : List Allocation)
    (hae : e ≤ a) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 32 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (vecHdr 0 (vecPtr 8 none) 0).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(stepBytes a e d true).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Collect.Map_collect nsC 32 stepF 8 8) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hc0 : stepCount a e d = 0 := by unfold stepCount; rw [ite_eq_right (by omega)]
  obtain ⟨v, hv⟩ := stepTyped (pre := pre) ha he (show d < U64_MOD by omega) true
  have hh := stepSizeHint o prog gp fp vp nsH hbH hpH a e ha he d hd pre
  have hf := stepFills o prog gp fp vp nsF hbF hpF d (by omega) (stepElem a d) _ (stepElem_succ a d) a e ha he (by simp [stepElem])
      (fun i hi => ⟨by have := I64.bounds ha; have := I64.bounds he; have := stepElem_lt hi; simp only [I64_iff]; omega, (stepElem_lt hi).2⟩) (stepElem_end a e d) (by omega) pre
  rw [hc0] at hh hf
  exact collect_zero_summary o prog gp fp vp nsC 32 stepF 8 8 hbC hpC (by omega) (by omega) (by simp [ElemAlign]) (by omega) (by omega) (by omega) _
    (by simp [stepBytes, i64Bytes, i64LE, u64Bytes]) v pre hv _ (hn1 ▸ hh) (hn2 ▸ hh) (hn3 ▸ hf)

end MiniRust.Library
