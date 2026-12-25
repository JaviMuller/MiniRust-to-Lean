import MiniRustLean.Proof.Tidy
import MiniRustLean.Library.Bundles.Fold
import MiniRustLean.Library.Iter.MapAdaptor
import MiniRustLean.Library.Iter.MapSum
import MiniRustLean.Library.Slice.SizeHint
import MiniRustLean.Library.Iter.CollectSlice
import MiniRustLean.Proof.RefCallIn
/-!
# `s.iter().filter(p).count()`

`count` sums the predicate's results over `Map` (`sliceMapSum`); the predicate is given by `RefPredTo`.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure `n` with the environment `eb`, called on a reference to the bytes `x`** (an item of an iterator, as `filter` calls its predicate), **returns
`b` and changes nothing.** The environment and the item are anywhere behind `pre`. -/
def RefPredTo (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (n : FnName) (es ea : Nat) (X : VTy) (eb x : Bytes) (pre : List Allocation) (b : Bool) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = fn2 .Bool (mutRefTy es ea) (sharedRefTy X.sz X.al) ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (ke : Nat) (ae : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes) (kx : Nat) (ax : Int) (ab' : Nat) (kd' : AllocationKind) (dl' dr' : Bytes),
    pre.length ≤ ke → pre.length ≤ kx → ke ≠ kx → EnvIn (pre ++ L) ke ae ab kd dl eb dr ea → EnvIn (pre ++ L) kx ax ab' kd' dl' x dr' X.al →
    Run2 o prog gp fp vp (fun r => pre.length ≤ r ∧ ke ≠ r ∧ kx ≠ r) f st ⟨mutRefTy es ea, 8, 8⟩ ⟨sharedRefTy X.sz X.al, 8, 8⟩ ⟨.Bool, 1, 1⟩
      (ptrBytes ke (ae + dl.length)) (ptrBytes kx (ax + dl'.length)) (pre ++ L) [.Init (if b then 1 else 0) none] (pre ++ L)

/-- **The closure of `Filter::count`**, `|x| predicate(&x) as usize`. -/
theorem toUsizeCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ToUsizeCall.Names) (fl : List (Nat × Ty)) (es ea sz : Nat) (hb : ToUsizeCall.Body prog ns fl es ea sz) (hp : ToUsizeCall.Ptrs fp ns)
    (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX) (eb x : Bytes) (heb : eb.length = es) (hxl : x.length = 8) (b : Bool)
    (pre : List Allocation) (vx : Val BasicMemory) (hx : TypedAt pre (sharedRefTy sz sz) vx x)
    (h : RefPredTo o prog gp fp vp ns.count_none__closure_0_ es ea ⟨sharedRefTy sz sz, 8, 8⟩ eb x pre b) :
    ClosureTo o prog gp fp vp ns.to_usize__closure_0_ es ea ⟨sharedRefTy sz sz, 8, 8⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ eb x pre (u64Bytes (if b then 1 else 0)).toList eb pre := by
  minirust_open hb hp
  refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, ToUsizeCall.to_usize__closure_0_ ns fl es ea sz, _, _, _, rfl, by assumption, ?_⟩
  intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2
  have hrke : ke ≠ r := hrl0.2
  have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE.1).1
  have hset : (pre ++ L).set ke ⟨(dl ++ (eb ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_eq_self_of_getElem? hE.1
  rw [hset]
  have hE1 := getElem?_append_of_some (l₂ := L2) hE.1
  obtain ⟨⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HF⟩ := h
  -- the predicate on the closure's parameter `x`
  have hF : ∀ (L' : List Allocation), L'[2]? = some ⟨x.toArray, x2, 8, .Stack, true, ()⟩ →
      Run2 o prog gp fp vp (fun r => pre.length ≤ r ∧ ke ≠ r ∧ (pre ++ L ++ L2).length + 2 ≠ r) (fn2 .Bool (mutRefTy es ea) (sharedRefTy 8 8) lsf blf stf) stf ⟨mutRefTy es ea, 8, 8⟩ ⟨sharedRefTy 8 8, 8, 8⟩ ⟨.Bool, 1, 1⟩
        (ptrBytes ke (ae + dl.length)) (ptrBytes ((pre ++ L ++ L2).length + 2) x2) (pre ++ L ++ L2 ++ L') [.Init (if b then 1 else 0) none] (pre ++ L ++ L2 ++ L') := by
    intro L' hL'
    have e : pre ++ L ++ L2 ++ L' = pre ++ (L ++ L2 ++ L') := by simp only [List.append_assoc]
    rw [e]
    have := HF (L ++ L2 ++ L') ke ae ab kd dl dr ((pre ++ L ++ L2).length + 2) x2 8 .Stack [] [] hke (by simp; omega) (by simp at hkel ⊢; omega)
      (by rw [← e]; exact ⟨getElem?_append_of_some hE1, hE.2.1, hE.2.2⟩)
      (by
        rw [← e]
        obtain ⟨q1, q2, q3⟩ := h2
        refine ⟨?_, by simpa using q1, ⟨by omega, by simpa using q2, by simp only [List.length_nil, hxl]; simpa using q3⟩⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hL']
        simp)
    simpa only [List.length_nil, Int.natCast_zero, Int.add_zero, Int.ofNat_eq_natCast, Nat.cast_zero] using this
  clear HF hset
  replace hx := (hx.append L).append L2
  have hkA : ke < (pre ++ L ++ L2).length := by rw [List.length_append]; omega
  obtain ⟨hE0, hE2, hE3⟩ := hE
  have hpl : pre.length ≤ (pre ++ L ++ L2).length := by rw [List.length_append, List.length_append]; omega
  clear hE0 hkel
  replace hrl0 : pre.length ≤ r := hrl0.1
  generalize pre ++ L ++ L2 = A0 at *
  generalize pre.length = n0 at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl', hRR, hRR'⟩ := hslot.elim8
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hxl
  subst heb
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hx
  have ep := hea.pow2
  have e0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have e1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  dsimp only [Run2] at hF
  replace hF := fun L' hL' => hF L' hL' []
  simp only [List.append_nil, ptrBytes] at hF
  simp only [FnIn, FnAt, Map.get?] at *
  cases b
  all_goals
    simp only [if_true, if_false, Bool.false_eq_true] at hF ⊢
    minirust_facts
    simp only [callFrame2, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray] at ⊢
    minirust_walk_to [MiniRust.fn2]
    minirust_call2 hF entering 3
    simp only [callFrame2, soloMachine, ptrBytes, List.toList_toArray] at ⊢
    minirust_walk_to []
    all_goals
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
      on_goal 2 =>
        (try simp only [soloMachine] at ⊢)
        first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
      on_goal 1 => minirust_junk_parts

/-- **`<Filter<slice::Iter<T>, P> as Iterator>::count`**, `P` without an environment: what `Map::sum` returns, the closure over the predicate being given to `map`.
It is at most the `n` elements that `size_hint` gives. -/
theorem filterCount_run (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FilterCount.Names) (hb : FilterCount.Body prog ns [] 0 1 16) (hp : FilterCount.Ptrs fp ns) (ib : Bytes) (hi : ib.length = 16) (n cnt : Nat) (hcn : cnt ≤ n) (hn : n < TWO_POW_63)
    (pre : List Allocation) (vi : Val BasicMemory) (hI : TypedAt pre (iterV sliceIterF).ty vi ib)
    (hh : RefCallIn o prog gp fp vp ns.Iter_size_hint 16 8 hintV ib pre (hintBytes n))
    (hs : Fn1To o prog gp fp vp ns.Map_sum (mapV [(0, (iterV sliceIterF).ty), (16, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 16) ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ib pre (intBytes .Unsigned cnt) pre) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes cnt) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨ib.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FilterCount.Filter_count ns [] 0 1 16) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh.call
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, HS⟩ := hs
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, rfl⟩ := Bytes.sixteen hi
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI
  obtain ⟨nI, hnI⟩ : ∃ nI : Int, nI = (n : Int) := ⟨_, rfl⟩
  obtain ⟨cI, hcI⟩ : ∃ cI : Int, cI = (cnt : Int) := ⟨_, rfl⟩
  have hq : 0 ≤ cI ∧ cI ≤ nI ∧ nI < TWO_POW_63 := by omega
  obtain ⟨hq0, hq1, hq2⟩ := hq
  dsimp only [Run1, iterV, mapV, hintV, hintBytes, intBytes] at *
  simp only [← hnI, ← hcI] at HH HS ⊢
  clear hh hnI hcI hcn hn hi
  simp only [FnIn, FnAt, Map.get?] at *
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [MiniRust.refFn]
  minirust_call2 HH entering 2
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to [MiniRust.refFn]
  minirust_call2 HS entering 2
  simp only [callFrame1, soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_walk_to []
  all_goals
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExit
    apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
    on_goal 2 =>
      (try simp only [soloMachine] at ⊢)
      first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
    on_goal 1 => minirust_junk_parts

/-- How many of `p 0`, …, `p (n - 1)` hold. -/
def countIf (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countIf p n + if p n then 1 else 0

theorem countIf_le (p : Nat → Bool) : ∀ n, countIf p n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by have := countIf_le p n; simp only [countIf]; split <;> omega

theorem countIf_eq (p : Nat → Bool) : ∀ n, sumFrom (fun i => if p i then 1 else 0) 0 n = (countIf p n : Nat)
  | 0 => rfl
  | n + 1 => by rw [sumFrom_succ, countIf_eq p n, countIf, Nat.zero_add]; split <;> simp

/-- **`s.iter().filter(p).count()`** for a slice of `n` elements and a predicate without an environment that gives `p i` on the element `i`. -/
theorem sliceFilterCount (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FilterCount.Names) (nsH : SliceSizeHint.Names) (nsS : MapSum.Names) (nsM : MapFold.Names) (nsF : SliceFold.Names) (nsC : MapFoldCall.Names) (nsA : SumCall.Names) (nsT : ToUsizeCall.Names)
    (pt : Ty) (es : Nat)
    (hb : FilterCount.Body prog ns [] 0 1 16) (hp : FilterCount.Ptrs fp ns) (hbH : SliceSizeHint.Body prog nsH es) (hpH : SliceSizeHint.Ptrs fp nsH)
    (hbS : MapSum.Body prog nsS .Unsigned [(0, (iterV sliceIterF).ty), (16, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 16) (hpS : MapSum.Ptrs fp nsS)
    (hbM : MapFold.Body prog nsM .Unsigned [(0, (iterV sliceIterF).ty), (16, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 16 [] sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 0 1 [(0, .Tuple [] ⟨0, 1, none⟩ none)]) (hpM : MapFold.Ptrs fp nsM)
    (hbF : SliceFold.Body prog nsF 0 1 pt es es (.Int ⟨.Unsigned, 8⟩) [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] es) (hpF : SliceFold.Ptrs fp nsF)
    (hbC : MapFoldCall.Body prog nsC [(0, .Tuple [] ⟨0, 1, none⟩ none), (0, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 0 1 (sharedRefTy es es) .Unsigned) (hpC : MapFoldCall.Ptrs fp nsC)
    (hbA : SumCall.Body prog nsA .Unsigned) (hpA : SumCall.Ptrs fp nsA) (hbT : ToUsizeCall.Body prog nsT [] 0 1 es) (hpT : ToUsizeCall.Ptrs fp nsT)
    (hn0 : ns.Iter_size_hint = nsH.Iter_size_hint) (hnS : ns.Map_sum = nsS.Map_sum) (hn1 : nsS.Map_fold = nsM.Map_fold) (hn2 : nsM.Iter_fold = nsF.Iter_fold)
    (hn3 : nsF.fold_none__closure_0_ = nsC._closure_0____closure_0_) (hn4 : nsC.cmp___closure_0_ = nsA.sum__closure_0_) (hn5 : nsC.map_max__closure_0_ = nsT.to_usize__closure_0_)
    (hpt : pt.layout T = .Sized es es) (hes : 0 < es) (hes2 : es ≤ I64_MAX) (hea : ElemAlign es)
    (pre : List Allocation) (n : Nat) (q : Option (Nat × Int)) (hq : SliceRef es es pre n q) (p : Nat → Bool)
    (hf : ∀ i, i < n → RefPredTo o prog gp fp vp nsT.count_none__closure_0_ 0 1 ⟨sharedRefTy es es, 8, 8⟩ [] (vecPtrAt es q (es * (i : Nat))) pre (p i)) :
    ∀ (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 16 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (countIf p n)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(vecPtr es q ++ vecPtrAt es q (es * (n : Nat))).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (FilterCount.Filter_count ns [] 0 1 16) 14 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  have hnn : n < TWO_POW_63 := by
    have h1 : es * n ≤ I64_MAX := by
      cases q with
      | none => rw [show n = 0 from hq]; omega
      | some q => obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, e5, e6⟩ := hq; exact e6
    have := Nat.le_mul_of_pos_left n hes
    omega
  have hz1 : TypedAt pre (.Tuple [] ⟨0, 1, none⟩ none) (.Tuple []) [] :=
    TypedAt.tuple (hl := rfl) (hf := trivial) (hpad := fun i hi => absurd hi (Nat.not_lt_zero i))
  have hz : TypedAt pre (.Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none) (.Tuple [.Tuple []]) [] := TypedAt.tuple1 (sz := 0) (al := 1) hz1 rfl (by omega) rfl rfl
  have hle := fun j => countIf_le p j
  have hsum : ∀ j, j ≤ n → IntIn .Unsigned (sumFrom (fun i => if p i then 1 else 0) 0 j) := fun j hj => by
    rw [countIf_eq]; have := hle j; exact ⟨by omega, by omega⟩
  have hm : MapLayout sliceIterF [(0, .Tuple [] ⟨0, 1, none⟩ none)] 0 1 [(0, (iterV sliceIterF).ty), (16, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] 16 (vecPtr es q ++ vecPtrAt es q (es * (n : Nat))) [] (vecPtr es q ++ vecPtrAt es q (es * (n : Nat))) :=
    ⟨rfl, by omega, .inr ⟨0, rfl, rfl, by simp⟩⟩
  have hS := (sliceMapSum o prog gp fp vp nsS nsM nsF nsC nsA .Unsigned [(0, (iterV sliceIterF).ty), (16, .Tuple [(0, .Tuple [] ⟨0, 1, none⟩ none)] ⟨0, 1, none⟩ none)] [(0, .Tuple [] ⟨0, 1, none⟩ none)] 16 0 0 1 pt es es hbS hpS hbM hpM hbF hpF hbC hpC hbA hpA
    hn1 hn2 hn3 hn4 hpt hes hes2 (Nat.mod_self es) hea (by simp [ElemAlign]) rfl (by omega) (Nat.le_refl 0) pre n q hq (fun _ => []) (fun i => if p i then 1 else 0) (fun _ _ => rfl)
    (fun i hi => by
      obtain ⟨v, hv⟩ := hq.item hes (Nat.mod_self es) hi
      have := toUsizeCall o prog gp fp vp nsT [] 0 1 es hbT hpT (by simp [ElemAlign]) rfl (by omega) [] (vecPtrAt es q (es * (i : Nat))) rfl (vecPtrAt_length _ _ _) (p i) pre v hv (hf i hi)
      rw [hn5]
      simp only [intBytes]
      exact this)
    (fun i _ => by split <;> exact ⟨by omega, by omega⟩) hsum _ hm _ hz).2
  rw [countIf_eq] at hS
  obtain ⟨vi, hI⟩ := hq.iter hea
  exact filterCount_run o prog gp fp vp ns hb hp _ (hm.length (by cases q <;> rfl) rfl) n (countIf p n) (hle n) hnn pre vi hI (hn0 ▸ sliceSizeHint o prog gp fp vp nsH es es hbH hpH hes hes2 hea n q pre hq) (hnS ▸ hS)

end MiniRust.Library
