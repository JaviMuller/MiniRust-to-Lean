import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Slice.ContainsAny
import MiniRustStd.Slice.ContainsChunks
import MiniRustStd.Iter.SliceFoldBool
import MiniRustStd.Iter.CollectSlice
import MiniRustTools.Types.Literals
/-!
# `<[i64]>::contains`

Chunks of 8 elements by `fold`, the others by `any`.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The closure `|acc, y| acc | (*y == *x)` of `<i64 as SliceContains>::slice_contains`**, its environment the pointer to `x`. -/
theorem containsEqI64 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ContainsEq.Names) (hb : ContainsEq.Body prog ns) (hp : ContainsEq.Ptrs fp ns)
    (pre : List Allocation) (x y : Int) (hx : I64 x) (hy : I64 y) (k1 k2 : Nat) (a1 a2 : Int) (b1 b2 : Nat) (kd1 kd2 : AllocationKind) (dl1 dr1 dl2 dr2 : Bytes)
    (h1 : EnvIn pre k1 a1 b1 kd1 dl1 (i64Bytes x) dr1 8) (h2 : EnvIn pre k2 a2 b2 kd2 dl2 (i64Bytes y) dr2 8) (b : Bool) :
    FoldClosureTo o prog gp fp vp ns.slice_contains__closure_0_ 8 8 ⟨.Bool, 1, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩ (ptrBytes k1 (a1 + dl1.length)) (boolBytes b) (ptrBytes k2 (a2 + dl2.length)) pre
      (boolBytes (b || decide (y = x))) (ptrBytes k1 (a1 + dl1.length)) pre := by
  minirust_sealed
    minirust_open hb hp
    obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := h1
    obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩ := h2
    have hP0 := hP1
    have hQ0 := hQ1
    refine ⟨rfl, rfl, ⟨_, by constructor <;> assumption⟩, ContainsEq.slice_contains__closure_0_ ns, _, _, _, rfl, by assumption, ?_⟩
    intro L ke ae ab kd dl dr hke hE L2 k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl0 hslot hr0 h0 h1 h2 h3
    obtain ⟨hE1, hE2, hE3⟩ := hE
    have hkel : ke < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hE1).1
    have hset : (pre ++ L).set ke ⟨(dl ++ (ptrBytes k1 (a1 + dl1.length) ++ dr)).toArray, ae, ab, kd, true, ()⟩ = pre ++ L := List.set_of_getElem?_eq hE1
    rw [hset]
    replace hE1 := getElem?_append_of_some (l₂ := L2) hE1
    have hrke : ke ≠ r := hrl0.2
    have hkA : ke < (pre ++ L ++ L2).length := by simp at hkel ⊢; omega
    replace hP1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hP1)
    replace hQ1 := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hQ1)
    have hP6 : k1 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hP0)).1; have := hrl0.1; simp at *; omega
    have hQ6 : k2 ≠ r := fun h => by have := (List.getElem?_eq_some_iff.mp (hQ0)).1; have := hrl0.1; simp at *; omega
    clear hset hkel hke hP0 hQ0
    generalize pre ++ L ++ L2 = A0 at *
    subst hk
    obtain ⟨r0, hrl', hRR, hRR'⟩ := hslot.elim1
    obtain ⟨hx1, hx2⟩ := I64.bounds hx
    obtain ⟨hy1, hy2⟩ := I64.bounds hy
    have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
    have hlp : (ptrBytes k1 (a1 + dl1.length)).length = 8 := rfl
    simp only [hln, hlp] at *
    clear hln hlp
    by_cases hxy : y = x
    all_goals
      first
      | rw [decide_eq_true hxy]
      | rw [decide_eq_false hxy]
      (try subst hxy)
      cases b
      all_goals
        simp only [Bool.or_true, Bool.or_false, boolBytes, if_true, if_false, Bool.false_eq_true] at *
        minirust_facts
        simp only [callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts

/-- The row of calls of `slice_contains`’s closure on `j` elements of a slice. -/
theorem containsRow (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ContainsEq.Names) (hb : ContainsEq.Body prog ns) (hp : ContainsEq.Ptrs fp ns) (pre : List Allocation) (ks kx : Nat) (a ax x : Int) (n : Nat) (g : Nat → Int)
    (hx : I64 x) (hX : I64At pre kx ax x) (hg : ∀ i, i < n → I64 (g i)) (hs : SliceRef 8 8 pre n (some (ks, a))) (hE : ∀ i, i < n → I64At pre ks (a + (8 : Nat) * (i : Nat)) (g i)) (b : Bool) :
    ∀ (j i : Nat), i + j = n →
      FoldRow o prog gp fp vp (fun A => SliceRef 8 8 A n (some (ks, a))) ns.slice_contains__closure_0_ 8 8 ⟨.Bool, 1, 1⟩ ⟨sharedRefTy 8 8, 8, 8⟩
        (fun i => ptrBytes ks (a + (8 : Nat) * (i : Nat))) (boolBytes (b || anyEq g x n)) (ptrBytes kx ax) pre j i (boolBytes (b || anyEq g x i)) (ptrBytes kx ax) pre
  | 0, i, h => by obtain rfl : i = n := by omega
                  exact ⟨rfl, rfl, rfl⟩
  | j + 1, i, h => by
    have h2 := hE i (by omega)
    refine ⟨hs, h2.typed, boolBytes (b || anyEq g x (i + 1)), ptrBytes kx ax, pre, ?_, ⟨_, TypedAt.bool pre _⟩, rfl, containsRow o prog gp fp vp ns hb hp pre ks kx a ax x n g hx hX hg hs hE b j (i + 1) (by omega)⟩
    obtain ⟨a1, b1, kd1, dl1, dr1, he1, rfl⟩ := hX
    obtain ⟨a2, b2, kd2, dl2, dr2, he2, hq2⟩ := h2
    beta_reduce
    rw [hq2, anyEq, ← Bool.or_assoc]
    exact containsEqI64 o prog gp fp vp ns hb hp pre _ _ hx (hg _ (by omega)) kx ks a1 a2 b1 b2 kd1 kd2 dl1 dr1 dl2 dr2 he1 he2 _

/-- **The fold of `slice_contains` over a chunk**: is one of the 8 elements from the `i`-th on `x`? -/
theorem containsChunk (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (hb : SliceFold.Body prog ns 8 8 (.Int ⟨.Signed, 8⟩) 8 8 .Bool [(0, sharedRefTy 8 8)] 8) (hp : SliceFold.Ptrs fp ns)
    (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE) (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.fold_none__closure_0_ = nsE.slice_contains__closure_0_)
    (pre : List Allocation) (n ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : I64 x) (hg : ∀ i, i < n → I64 (g i))
    (hs : SliceRef 8 8 pre n (some (ks, a))) (hX : I64At pre kX aX x) (hE : ∀ i, i < n → I64At pre ks (a + 8 * (i : Nat)) (g i)) (i : Nat) (hi : i + 8 ≤ n) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) ⟨.Bool, 1, 1⟩ ⟨.Tuple [(0, sharedRefTy 8 8)] ⟨8, 8, none⟩ none, 8, 8⟩ ⟨.Bool, 1, 1⟩
      (ptrBytes ks (a + 8 * (i : Nat)) ++ ptrBytes ks (a + 8 * (i : Nat) + 64)) (boolBytes false) (ptrBytes kX aX) pre (boolBytes (anyEq (fun j => g (i + j)) x 8)) pre := by
  obtain ⟨v, hv⟩ := hX.typed
  have hs1 : SliceRef 8 8 pre 8 (some (ks, a + 8 * (i : Nat))) := by
    have h := (hs.drop (by omega) (j := i) (by omega)).take (m := 8) (by omega)
    rwa [show ((8 * i : Nat) : Int) = 8 * (i : Int) by omega] at h
  have hrow := containsRow o prog gp fp vp nsE hbE hpE pre ks kX (a + 8 * (i : Nat)) aX x 8 (fun j => g (i + j)) hx hX (fun j h => hg (i + j) (by omega)) hs1
    (fun j h => by
      have := hE (i + j) (by omega)
      rwa [show a + 8 * ((i + j : Nat) : Int) = a + 8 * (i : Nat) + (8 : Nat) * (j : Nat) by omega] at this) false 8 0 rfl
  rw [← hcl] at hrow
  simp only [Bool.false_or, anyEq] at hrow
  have := sliceFoldBool_cons_env o prog gp fp vp ns 8 8 (.Int ⟨.Signed, 8⟩) 8 8 .Bool [(0, sharedRefTy 8 8)] hb hp rfl (by omega) (by omega) (by simp [ElemAlign]) rfl
    (by simp [ElemAlign]) (by omega) (by omega) 8 (by omega) ks (a + 8 * (i : Nat)) (boolBytes false) (ptrBytes kX aX) _ _ pre pre rfl rfl _ _ (TypedAt.bool pre false)
    (TypedAt.tuple1 hv rfl (by omega) (by omega) rfl) (by simp [ptrBytes]) hrow
  exact this

/-- `slice_contains`'s frame at the head of its loop over the chunks; `J`: how many dead allocations lie behind `into_iter`'s. -/
def containsFrame (ns : SliceContains.Names) (k J : Nat) (x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := SliceContains.i64_slice_contains ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨k + 4⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨k + 5⟩, ())⟩),
      (⟨16⟩, ⟨a16, some (⟨k + 6⟩, ())⟩), (⟨23⟩, ⟨a23, some (⟨k + 7⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 8⟩, ())⟩),
      (⟨6⟩, ⟨a6, some (⟨k + (J + 10)⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨k + (J + 11)⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + (J + 15)⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨3⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: `it` the iterator over the chunks, `d2` the slice, `d15` the last discriminant, the others dead. -/
def containsLocals (k kX : Nat) (aX : Int) (d2 it : Bytes) (d15 : Array (AbstractByte BasicProvenance)) (D0 D1 D2 D3 : Allocation) (J junk : List Allocation)
    (x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 : Int) : List Allocation :=
  ⟨#[.Uninit], x0, 1, .Stack, true, ()⟩ :: ⟨(ptrBytes kX aX).toArray, x1, 8, .Stack, true, ()⟩ :: ⟨d2.toArray, x2, 8, .Stack, true, ()⟩ ::
   ⟨#[], a3, 1, .Stack, true, ()⟩ :: ⟨#[], a10, 1, .Stack, true, ()⟩ :: ⟨d15, a15, 8, .Stack, true, ()⟩ :: ⟨#[], a16, 1, .Stack, true, ()⟩ ::
   ⟨#[], a23, 1, .Stack, true, ()⟩ :: ⟨it.toArray, a4, 8, .Stack, true, ()⟩ :: D0 :: (J ++ (⟨#[], a6, 1, .Stack, true, ()⟩ ::
   ⟨(ptrBytes (k + 8) a4).toArray, a7, 8, .Stack, true, ()⟩ :: D1 :: D2 :: D3 :: ⟨(ptrBytes (k + 8) a4).toArray, a9, 8, .Stack, true, ()⟩ :: junk))

/-- A dead allocation of a local. -/
abbrev DeadLocal (a : Allocation) : Prop := a.live = false ∧ a.kind = .Stack

theorem anyEq_add (g : Nat → Int) (x : Int) (i : Nat) : ∀ m, anyEq g x (i + m) = (anyEq g x i || anyEq (fun j => g (i + j)) x m)
  | 0 => by simp [anyEq]
  | m + 1 => by rw [← Nat.add_assoc, anyEq, anyEq_add g x i m, anyEq, Bool.or_assoc]

theorem I64At.append {A : List Allocation} {k : Nat} {a x : Int} (h : I64At A k a x) (L : List Allocation) : I64At (A ++ L) k a x :=
  h.frame (by obtain ⟨sa, als, kd, dl, dr, ⟨h1, h2⟩, h3⟩ := h; exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1)

/-- **The loop of `slice_contains`** over the chunks from the `i`-th on, none of the elements before is `x`. -/
theorem contains_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns) (hp : SliceContains.Ptrs fp ns)
    (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE) (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.SliceFold.fold_none__closure_0_ = nsE.slice_contains__closure_0_)
    (n m t ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : I64 x) (hg : ∀ i, i < n → I64 (g i)) (hnm : n = 8 * m + t) (ht : t < 8)
    (pre : List Allocation) (hs : SliceRef 8 8 pre n (some (ks, a))) (hXX : I64At pre kX aX x) (hE : ∀ i, i < n → I64At pre ks (a + 8 * (i : Nat)) (g i))
    (r : Nat) (hrs : ks ≠ r) (hrX : kX ≠ r) (raddr x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 : Int) (b0 : AbstractByte BasicProvenance)
    (hr : LocalAddr raddr 1 1) (h0 : LocalAddr x0 1 1) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 16) (h3 : LocalAddr a3 1 0) (h10 : LocalAddr a10 1 0)
    (h15 : LocalAddr a15 8 8) (h16 : LocalAddr a16 1 0) (h23 : LocalAddr a23 1 0) (h4 : LocalAddr a4 8 40) (h6 : LocalAddr a6 1 0) (h7 : LocalAddr a7 8 8) (h9 : LocalAddr a9 8 8)
    (d2 : Bytes) (hd2 : d2.length = 16) (D0 D1 D2 D3 : Allocation) (hD0 : DeadLocal D0) (hD1 : DeadLocal D1) (hD2 : DeadLocal D2) (hD3 : DeadLocal D3)
    (J : List Allocation) (hJ : ∀ a ∈ J, DeadLocal a) (hR : pre[r]? = some ⟨#[b0], raddr, 1, .Stack, true, ()⟩)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) :
    ∀ (j i : Nat) (junk : List Allocation) (d15 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      i + j = m → d15.size = 8 → (∀ a ∈ junk, DeadLocal a) → anyEq g x (8 * i) = false →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp pre r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ containsLocals pre.length kX aX d2 (ptrBytes ks (a + 64 * (i : Nat)) ++ (u64Bytes (8 * (j : Nat))).toList ++ (ptrBytes ks (a + 64 * (m : Nat)) ++ (u64Bytes (t : Nat)).toList) ++ (u64Bytes 8).toList)
            d15 D0 D1 D2 D3 J junk x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9) acc
          (containsFrame ns pre.length J.length x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    minirust_open hb hp
    have hrl : r < pre.length := (List.getElem?_eq_some_iff.mp hR).1
    have hks : ks < pre.length := by
      obtain ⟨sa, als, kd, sl, S, sr, e1, -⟩ := hs
      exact (List.getElem?_eq_some_iff.mp e1).1
    have hkX : kX < pre.length := by
      obtain ⟨sa, als, kd, dl, dr, ⟨e1, -⟩, -⟩ := hXX
      exact (List.getElem?_eq_some_iff.mp e1).1
    have hbd : 0 < a ∧ a + 8 * (n : Int) < U64_MOD ∧ (n : Int) < TWO_POW_60 := by
      obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
      omega
    obtain ⟨hbd0, hbd1, hbd2⟩ := hbd
    obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, rfl⟩ := Bytes.sixteen hd2
    obtain ⟨D0d, D0a, D0al, D0k, D0l, D0e⟩ := D0
    obtain ⟨D1d, D1a, D1al, D1k, D1l, D1e⟩ := D1
    obtain ⟨D2d, D2a, D2al, D2k, D2l, D2e⟩ := D2
    obtain ⟨D3d, D3a, D3al, D3k, D3l, D3e⟩ := D3
    obtain ⟨rfl, rfl⟩ := hD0
    obtain ⟨rfl, rfl⟩ := hD1
    obtain ⟨rfl, rfl⟩ := hD2
    obtain ⟨rfl, rfl⟩ := hD3
    have HI := fun (L : List Allocation) (p : Int) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (N : Nat) (NI : Int) h1 h2 h3 h4 h5 (h6 : NI = N) (h7 : SliceRef 8 8 pre N (some (ks, p))) (h8 : ks ≠ r) =>
      sliceIter_summary o prog gp fp vp ns.SliceIter (.Int ⟨.Signed, 8⟩) 8 8 h_SliceIter p_SliceIter rfl (by omega) (by simp [ElemAlign]) (pre ++ L) k r raddr x0 x1 acc cf callers
        nb ub c out (some (ks, p)) N NI h1 h2 h3 h4 h5 h6 (h7.append L) (fun _ _ e => by cases e; exact h8)
    simp only [vecPtr, vecPtrAt] at HI
    intro j
    induction j with
    | zero =>
      intro i junk d15 acc c hi hd hj hf
      clear hbE hpE hcl
      obtain rfl : i = m := by omega
      have hg2 : ∀ j, j < t → I64 (g (8 * i + j)) := fun j h => hg _ (by omega)
      have hs2 : SliceRef 8 8 pre t (some (ks, a + 64 * (i : Nat))) := by
        have h := hs.drop (by omega) (j := 8 * i) (by omega)
        rwa [show n - 8 * i = t by omega, show ((8 * (8 * i) : Nat) : Int) = 64 * (i : Int) by omega] at h
      have hE2 : ∀ j, j < t → I64At pre ks (a + 64 * (i : Nat) + 8 * (j : Nat)) (g (8 * i + j)) := fun j h => by
        have := hE (8 * i + j) (by omega)
        rwa [show a + 8 * ((8 * i + j : Nat) : Int) = a + 64 * (i : Nat) + 8 * (j : Nat) by omega] at this
      have he : anyEq g x n = anyEq (fun j => g (8 * i + j)) x t := by rw [hnm, anyEq_add, hf, Bool.false_or]
      rw [he]
      obtain ⟨p, hp⟩ : ∃ p : Int, p = a + 64 * (i : Nat) := ⟨_, rfl⟩
      have hp0 : 0 < p ∧ p + 8 * (t : Int) < U64_MOD := by omega
      rw [← hp] at hs2 hE2 ⊢
      have HN := fun (L : List Allocation) (kp : Nat) (ap : Int) (hap : LocalAddr ap 8 8) (hxp : pre.length + 8 ≠ kp) (hsp : ks ≠ kp) =>
        fun (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
            (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) q1 q2 q3 q4 q5 q6 q7 q9 q10 q11 =>
        chunksExactNext_none o prog gp fp vp ns.ChunksExactNext h_ChunksExactNext p_ChunksExactNext kp (pre.length + 8) ap a4 ks p 0 0 rfl (ptrBytes ks p ++ (u64Bytes (t : Nat)).toList) rfl hap h4 hxp hsp (by omega) (by omega)
          (pre ++ L) k r raddr x0 x1 acc cf callers nb ub c out q1 q2 q3 q4 q5 q6 q7 ((hs2.take (Nat.zero_le t)).append L) q9 q10 q11
      have HA := fun (L : List Allocation) (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 16) (hskx : ks ≠ kx) (hXkx : kX ≠ kx) =>
        fun (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
            (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        containsAny_summary o prog gp fp vp ns.ContainsAny h_ContainsAny p_ContainsAny t ks kX p aX x (fun j => g (8 * i + j)) hx hg2 kx ax hax hskx hXkx
          (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (hs2.append L) (hXX.append L) (fun j h => (hE2 j h).append L)
      generalize anyEq (fun j => g (8 * i + j)) x t = bv at *
      generalize p + 8 * ((anyStop (fun j => g (8 * i + j)) x t 0 : Nat) : Int) = pe at *
      replace HI := fun L => HI L p
      have hQ : Unit → SliceRef 8 8 pre t (some (ks, p)) := fun _ => hs2
      obtain ⟨tI, htI⟩ : ∃ tI : Int, tI = (t : Int) := ⟨_, rfl⟩
      simp only [← htI] at HN HA ⊢
      replace HI := fun L k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HI L k r raddr x0 x1 acc cf callers nb ub c out t tI h1 h2 h3 h4 h5 htI (hQ ())
      obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
      have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
      simp only [hln] at f3
      subst f4
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd
      have hT : 0 ≤ tI ∧ tI < TWO_POW_60 ∧ p + 8 * tI < U64_MOD := by omega
      obtain ⟨hT0, hT1, hT2⟩ := hT
      obtain ⟨hp1, -⟩ := hp0
      have hp2 : p < U64_MOD := by omega
      obtain ⟨sa', als', kd', sl', S', sr', v1, v2, v3, v4, ⟨v5, v6, v7⟩, v8⟩ := hQ ()
      have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp v1).1
      have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
      have v2' : (S'.length : Int) = 8 * tI := by omega
      clear hln hs hE hs2 hE2 hg2 hg hnm ht he hf hp htI hbd0 hbd1 hbd2 hi v2 v8
      subst v3
      simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, List.cons_append, List.nil_append] at f1
      minirust_facts
      simp only [containsLocals, containsFrame, callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [ChunksExactNext.ChunksExact_next]
      minirust_call2 HN entering 2
      simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [SliceIter.slice_iter]
      minirust_call2 HI entering 2
      simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [ContainsAny.Iter_any]
      minirust_call2 HA entering 3
      simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      cases bv
      all_goals
        (try simp only [boolBytes, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append] at ⊢)
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine] at ⊢)
            first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
          on_goal 1 => minirust_junk_parts
    | succ j ih =>
      intro i junk d15 acc c hi hd hj hf
      have H := containsChunk o prog gp fp vp ns.SliceFold h_SliceFold p_SliceFold nsE hbE hpE hcl pre n ks kX a aX x g hx hg hs hXX hE (8 * i) (by omega)
      clear hbE hpE hcl
      minirust_forget SliceFold
      have hs2 : SliceRef 8 8 pre (8 * j + 8) (some (ks, a + 64 * (i : Nat))) := by
        have h := (hs.drop (by omega) (j := 8 * i) (by omega)).take (m := 8 * j + 8) (by omega)
        rwa [show ((8 * (8 * i) : Nat) : Int) = 64 * (i : Int) by omega] at h
      have he1 : anyEq g x (8 * (i + 1)) = anyEq (fun j => g (8 * i + j)) x 8 := by rw [show 8 * (i + 1) = 8 * i + 8 by omega, anyEq_add, hf, Bool.false_or]
      have he2 : anyEq (fun j => g (8 * i + j)) x 8 = true → anyEq g x n = true := fun h => by
        rw [show n = 8 * (i + 1) + (n - 8 * (i + 1)) by omega, anyEq_add, he1, h, Bool.true_or]
      replace ih := fun junk d15 acc c h2 h3 h4 => ih (i + 1) junk d15 acc c (by omega) h2 h3 (he1.trans h4)
      obtain ⟨p, hp⟩ : ∃ p : Int, p = a + 64 * (i : Nat) := ⟨_, rfl⟩
      obtain ⟨pm, hpm⟩ : ∃ p : Int, p = a + 64 * (m : Nat) := ⟨_, rfl⟩
      obtain ⟨tI, htI⟩ : ∃ tI : Int, tI = (t : Int) := ⟨_, rfl⟩
      obtain ⟨jI, hjI⟩ : ∃ jI : Int, jI = 8 * (j : Int) := ⟨_, rfl⟩
      have hp1 : 0 < p ∧ p + 64 < U64_MOD ∧ 0 < pm ∧ pm < U64_MOD ∧ 0 ≤ tI ∧ tI < TWO_POW_60 ∧ 0 ≤ jI ∧ jI + 8 < TWO_POW_60 := by omega
      rw [show a + 8 * ((8 * i : Nat) : Int) = p by omega] at H
      simp only [show a + 64 * ((i + 1 : Nat) : Int) = p + 64 by omega, ← hpm, ← htI, ← hjI] at ih
      rw [← hp] at hs2
      simp only [← hp, ← hpm, ← htI, show (8 : Int) * ((j + 1 : Nat) : Int) = jI + 8 by omega] at ⊢
      have hsc : SliceRef 8 8 pre 8 (some (ks, p)) := hs2.take (by omega)
      have hQ : Unit → _ := fun _ => And.intro hs2 hsc
      have hjj : Unit → jI = ((8 * j : Nat) : Int) := fun _ => by omega
      have HN := fun (L : List Allocation) (kp : Nat) (ap : Int) (hap : LocalAddr ap 8 8) (hxp : pre.length + 8 ≠ kp) (hsp : ks ≠ kp) =>
        fun (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
            (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) q1 q2 q3 q4 q5 q6 q7 q9 q10 q11 =>
        chunksExactNext_some o prog gp fp vp ns.ChunksExactNext h_ChunksExactNext p_ChunksExactNext kp (pre.length + 8) ap a4 ks p (8 * j) jI (hjj ()) (ptrBytes ks pm ++ (u64Bytes tI).toList) rfl hap h4 hxp hsp (by omega)
          (pre ++ L) k r raddr x0 x1 acc cf callers nb ub c out q1 q2 q3 q4 q5 q6 q7 ((hQ ()).1.append L) q9 q10 q11
      replace HI := fun L k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 => HI L p k r raddr x0 x1 acc cf callers nb ub c out 8 8 h1 h2 h3 h4 h5 rfl (hQ ()).2
      simp only [show p + ((8 : Nat) : Int) * 8 = p + 64 by omega] at HI
      generalize anyEq (fun j => g (8 * i + j)) x 8 = bv at *
      obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := H
      obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
      have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
      simp only [hln] at f3
      subst f4
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd
      obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := hp1
      obtain ⟨sa', als', kd', sl', S', sr', v1, v2, v3, v4, ⟨v5, v6, v7⟩, v8⟩ := hs2
      have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp v1).1
      have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
      have v2' : (S'.length : Int) = 8 * jI + 64 := by omega
      clear hln hs hE hsc hg hnm ht hf hp hpm htI hjI hbd0 hbd1 hbd2 hi he1 v2 v8
      subst v3
      dsimp only [Run3, iterV] at *
      simp only [FnIn, FnAt, Map.get?] at *
      simp only [i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, List.cons_append, List.nil_append] at f1
      minirust_facts
      simp only [containsLocals, containsFrame, callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [ChunksExactNext.ChunksExact_next]
      minirust_call2 HN entering 2
      simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [SliceIter.slice_iter]
      minirust_call2 HI entering 2
      simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_walk_to [MiniRust.fn3]
      minirust_call2 H entering 4
      simp only [callFrame1, callFrame2, callFrame3, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      cases bv
      · (try simp only [boolBytes, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append] at ⊢)
        clear he2
        minirust_walk_to_block 3 0
        refine ih (junk ++ _) _ _ _ ?_ ?_ ?_
        · rfl
        rotate_left
        · rfl
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hj a h
        · clear ha
          revert a h
          minirust_junk_parts
      · rw [he2 rfl]
        clear he2 ih
        (try simp only [boolBytes, if_true, List.cons_append, List.nil_append] at ⊢)
        minirust_walk_to []
        all_goals
          refine Reaches.here (M := BasicMemory) ?_
          unfold CallExit
          apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
          on_goal 2 =>
            (try simp only [soloMachine] at ⊢)
            first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
          on_goal 1 => minirust_junk_parts

/-- `contains_loop` from its start, the numbers as the steps leave them. -/
theorem contains_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns) (hp : SliceContains.Ptrs fp ns)
    (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE) (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.SliceFold.fold_none__closure_0_ = nsE.slice_contains__closure_0_)
    (n m t ks kX : Nat) (mI tI : Int) (hmI : mI = 8 * m) (htI : tI = t) (a aX x : Int) (g : Nat → Int) (hx : I64 x) (hg : ∀ i, i < n → I64 (g i)) (hnm : n = 8 * m + t) (ht : t < 8)
    (pre : List Allocation) (hs : SliceRef 8 8 pre n (some (ks, a))) (hXX : I64At pre kX aX x) (hE : ∀ i, i < n → I64At pre ks (a + 8 * (i : Nat)) (g i))
    (r : Nat) (hrs : ks ≠ r) (hrX : kX ≠ r) (raddr x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 : Int) (b0 : AbstractByte BasicProvenance)
    (hr : LocalAddr raddr 1 1) (h0 : LocalAddr x0 1 1) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 16) (h3 : LocalAddr a3 1 0) (h10 : LocalAddr a10 1 0)
    (h15 : LocalAddr a15 8 8) (h16 : LocalAddr a16 1 0) (h23 : LocalAddr a23 1 0) (h4 : LocalAddr a4 8 40) (h6 : LocalAddr a6 1 0) (h7 : LocalAddr a7 8 8) (h9 : LocalAddr a9 8 8)
    (d2 : Bytes) (hd2 : d2.length = 16) (D0 D1 D2 D3 : Allocation) (hD0 : DeadLocal D0) (hD1 : DeadLocal D1) (hD2 : DeadLocal D2) (hD3 : DeadLocal D3)
    (J : List Allocation) (hJ : ∀ a ∈ J, DeadLocal a) (hR : pre[r]? = some ⟨#[b0], raddr, 1, .Stack, true, ()⟩)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) :
    ∀ (d15 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat), d15.size = 8 →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp pre r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ containsLocals pre.length kX aX d2 (ptrBytes ks a ++ (u64Bytes mI).toList ++ ptrBytes ks (a + 8 * mI) ++ (u64Bytes tI).toList ++ (u64Bytes 8).toList)
            d15 D0 D1 D2 D3 J [] x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9) acc
          (containsFrame ns pre.length J.length x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 nb ub r raddr :: cf :: callers) out c) := by
  intro d15 acc c hd
  have h := contains_loop o prog gp fp vp ns hb hp nsE hbE hpE hcl n m t ks kX a aX x g hx hg hnm ht pre hs hXX hE r hrs hrX raddr x0 x1 x2 a3 a10 a15 a16 a23 a4 a6 a7 a9 b0
    hr h0 h1 h2 h3 h10 h15 h16 h23 h4 h6 h7 h9 d2 hd2 D0 D1 D2 D3 hD0 hD1 hD2 hD3 J hJ hR cf callers nb ub out m 0 [] d15 acc c (by omega) hd (by simp) rfl
  simp only [show a + 64 * ((0 : Nat) : Int) = a by omega, show a + 64 * (m : Int) = a + 8 * mI by omega, ← hmI, ← htI, ← List.append_assoc] at h
  exact h

/-- **`<i64 as SliceContains>::slice_contains(&x, s)`** on a slice of the `n` elements `g i`: is one of them `x`? -/
theorem sliceContains_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns) (hp : SliceContains.Ptrs fp ns)
    (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE) (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.SliceFold.fold_none__closure_0_ = nsE.slice_contains__closure_0_) (n ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : I64 x) (hg : ∀ i, i < n → I64 (g i)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 16 → ks ≠ r → kX ≠ r → SliceRef 8 8 pre n (some (ks, a)) → I64At pre kX aX x → (∀ i, i < n → I64At pre ks (a + 8 * (i : Nat)) (g i)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kX aX).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes (n : Nat)).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceContains.i64_slice_contains ns) 16 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hrs hrX hs hXX hE
    have hb0 := hb
    have hp0 := hp
    subst hk
    minirust_open hb hp
    delta SliceContains.c0 SliceContains.c1 SliceContains.c2 SliceContains.c3 SliceContains.c4 SliceContains.c5 SliceContains.c6 SliceContains.c7 SliceContains.c8 SliceContains.c9 SliceContains.c10 SliceContains.c11 at *
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    obtain ⟨m, t, hnm, ht⟩ : ∃ m t, n = 8 * m + t ∧ t < 8 := ⟨n / 8, n % 8, by omega, by omega⟩
    obtain ⟨nI, hnI⟩ : ∃ nI : Int, nI = (n : Int) := ⟨_, rfl⟩
    obtain ⟨mI, hmI⟩ : ∃ mI : Int, mI = 8 * (m : Int) := ⟨_, rfl⟩
    obtain ⟨tI, htI⟩ : ∃ tI : Int, tI = (t : Int) := ⟨_, rfl⟩
    have HNW := chunksExactNew_some o prog gp fp vp ns.ChunksExactNew h_ChunksExactNew p_ChunksExactNew ks a n m t nI mI tI hnI hmI htI hnm ht
    have hXs : Unit → _ := fun _ => And.intro hmI (And.intro htI (And.intro hnm (And.intro hs (And.intro hXX hE))))
    have hs0 := hs
    obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
    obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
    have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp e1).1
    have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
    have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
    simp only [hln] at f3
    subst f4
    subst e3
    rw [← hnI]
    have hn0 : 0 ≤ nI := by omega
    have hn1 : nI < TWO_POW_60 := by omega
    have e2' : (S.length : Int) = 8 * nI := by omega
    have hm0 : 0 ≤ mI := by omega
    have hm1 : mI ≤ nI := by omega
    have ht0 : 0 ≤ tI := by omega
    have ht1 : tI < 8 := by omega
    have hmt : mI + tI ≤ nI := by omega
    clear hE hln hnI hmI htI hnm e2 e8 ht1
    simp only [ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at f1
    minirust_facts
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_steps_to [ChunksExactNew.slice_chunks_exact]
    minirust_call2 HNW entering 3
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to_block 3 0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hXs ()
    refine contains_start o prog gp fp vp ns hb0 hp0 nsE hbE hpE hcl n m t ks kX mI tI g1 g2 _ _ x g hx hg g3 ht pre g4 g5 g6 r hrs hrX raddr _ _ _ _ _ _ _ _ _ _ _ _ b0
      hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_ _ _ _ _ ?_ ?_ ?_ ?_ _ ?_ hR cf callers nb ub out _ _ _ ?_
    all_goals first | assumption | (minirust_call_side; done) | exact ⟨rfl, rfl⟩ | rfl

/-- **`<[i64]>::contains(&x)`** on a slice of the `n` elements `g i`: is one of them `x`? -/
theorem contains_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceContains.Names) (hb : SliceContains.Body prog ns) (hp : SliceContains.Ptrs fp ns) (nsE : ContainsEq.Names) (hbE : ContainsEq.Body prog nsE) (hpE : ContainsEq.Ptrs fp nsE) (hcl : ns.SliceFold.fold_none__closure_0_ = nsE.slice_contains__closure_0_)
    (n ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : I64 x) (hg : ∀ i, i < n → I64 (g i)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 8 8 → ks ≠ r → kX ≠ r → SliceRef 8 8 pre n (some (ks, a)) → I64At pre kX aX x → (∀ i, i < n → I64At pre ks (a + 8 * (i : Nat)) (g i)) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks a ++ (u64Bytes (n : Nat)).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SliceContains.slice_contains ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hrs hrX hs hXX hE
    have HC := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 h7 h8 =>
      sliceContains_summary o prog gp fp vp ns hb hp nsE hbE hpE hcl n ks kX a aX x g hx hg (pre ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6 h7 h8
        (hs.append L) (hXX.append L) (fun i h => (hE i h).append L)
    clear hbE hpE hcl hE
    generalize anyEq g x n = bv at *
    subst hk
    minirust_open hb hp
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    obtain ⟨nI, hnI⟩ : ∃ nI : Int, nI = (n : Int) := ⟨_, rfl⟩
    rw [← hnI] at HC ⊢
    obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
    obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
    have hks : ks < pre.length := (List.getElem?_eq_some_iff.mp e1).1
    have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
    have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
    simp only [hln] at f3
    subst f4
    subst e3
    have hn0 : 0 ≤ nI := by omega
    have hn1 : nI < TWO_POW_60 := by omega
    have e2' : (S.length : Int) = 8 * nI := by omega
    clear hln hnI e2 e8
    simp only [ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at f1
    minirust_facts
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    minirust_walk_to [SliceContains.i64_slice_contains]
    minirust_call2 HC entering 3
    simp only [callFrame1, callFrame2, soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, vecPtr, vecPtrAt, vecAddr, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
    cases bv
    all_goals
      simp only [boolBytes, if_true, if_false, Bool.false_eq_true, List.cons_append, List.nil_append] at ⊢
      minirust_walk_to []
      all_goals
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        apply Exists.intro; apply Exists.intro; apply Exists.intro; apply And.intro
        on_goal 2 =>
          (try simp only [soloMachine] at ⊢)
          first | (minirust_simp; done) | (minirust_simp; with_reducible rfl) | with_reducible rfl
        on_goal 1 => minirust_junk_parts

end MiniRust.Library
