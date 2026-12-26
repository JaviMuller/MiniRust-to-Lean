import MiniRustStd.Bundles.Contains
import MiniRustStd.Iter.MapAdaptor
import MiniRustStd.Iter.SliceMaxRow
import MiniRustStd.Slice.IterNext
import MiniRustTools.Calls.Walk
import MiniRustTools.Closures.RefClone
import MiniRustTools.Types.Literals
/-!
# `iter.any(|y| *y == x)` over a slice of `T`s

The loop of `slice_contains` over the elements behind the last chunk of 8.
`T` is `i64` or `u64` (`usize`): its sign is the parameter `sg`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- Is `x` one of `g 0`, …, `g (n - 1)`? -/
def anyEq (g : Nat → Int) (x : Int) : Nat → Bool
  | 0 => false
  | i + 1 => anyEq g x i || decide (g i = x)

theorem anyEq_iff (g : Nat → Int) (x : Int) : ∀ n, anyEq g x n = true ↔ ∃ i, i < n ∧ g i = x
  | 0 => by simp [anyEq]
  | n + 1 => by
    simp only [anyEq, Bool.or_eq_true, anyEq_iff g x n, decide_eq_true_eq]
    constructor
    · rintro (⟨i, h, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, e⟩
    · rintro ⟨i, h, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact .inl ⟨i, h, e⟩
      · exact .inr e

/-- The index behind the first of the `j` elements `g i`, `g (i + 1)`, … that is `x` (`i + j` if there is none): where `any` stops. -/
def anyStop (g : Nat → Int) (x : Int) : Nat → Nat → Nat
  | 0, i => i
  | j + 1, i => if g i = x then i + 1 else anyStop g x j (i + 1)

theorem IntAt.frame {sg : Signedness} {A B : List Allocation} {k : Nat} {a x : Int} (h : IntAt sg A k a x) (hk : B[k]? = A[k]?) : IntAt sg B k a x := by
  obtain ⟨sa, als, kd, dl, dr, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨sa, als, kd, dl, dr, ⟨hk.trans h1, h2⟩, h3⟩

/-- `Iter::any`'s frame at the head of its loop. -/
def containsAnyFrame (sg : Signedness) (ns : ContainsAny.Names) (k : Nat) (x0 x1 x2 a4 a7 a13 a14 a16 a3 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := ContainsAny.Iter_any ns sg 8 (.Int ⟨sg, 8⟩) 8
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 3⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨k + 4⟩, ())⟩), (⟨13⟩, ⟨a13, some (⟨k + 5⟩, ())⟩),
      (⟨14⟩, ⟨a14, some (⟨k + 6⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨k + 7⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 8⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the pointer to the iterator, the environment (the pointer to `x`), the last discriminant. -/
def containsAnyLocals (kx : Nat) (ax : Int) (kX : Nat) (aX : Int) (d7 : Array (AbstractByte BasicProvenance)) (x0 x1 x2 a4 a7 a13 a14 a16 a3 : Int) : List Allocation :=
  [⟨#[.Uninit], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩,
   ⟨#[], a4, 1, .Stack, true, ()⟩, ⟨d7, a7, 8, .Stack, true, ()⟩, ⟨#[], a13, 1, .Stack, true, ()⟩, ⟨#[], a14, 1, .Stack, true, ()⟩,
   ⟨#[], a16, 1, .Stack, true, ()⟩, ⟨#[], a3, 1, .Stack, true, ()⟩]

/-- A `slice::Iter<T>` over the elements from `p` to `e`, in the allocation `kx`. -/
abbrev iterAt (ks : Nat) (p e ax : Int) : Allocation := ⟨(ptrBytes ks p ++ ptrBytes ks e).toArray, ax, 8, .Stack, true, ()⟩

/-- **The loop of `any(|y| *y == *x)`** on the elements `g i`, …, `g (n - 1)`; none of those before is `x`. The iterator ends behind the first `x`. -/
theorem containsAny_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (sg : Signedness) (ns : ContainsAny.Names) (hb : ContainsAny.Body prog ns sg 8 (.Int ⟨sg, 8⟩) 8) (hp : ContainsAny.Ptrs fp ns)
    (n ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : IntIn sg x) (hg : ∀ i, i < n → IntIn sg (g i))
    (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 16) (hskx : ks ≠ kx) (hXkx : kX ≠ kx)
    (k r : Nat) (hrx : kx ≠ r) (_hrs : ks ≠ r) (_hrX : kX ≠ r) (raddr x0 x1 x2 a4 a7 a13 a14 a16 a3 : Int) (b0 : AbstractByte BasicProvenance)
    (hr : LocalAddr raddr 1 1) (h0 : LocalAddr x0 1 1) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 8) (h4 : LocalAddr a4 1 0) (h7 : LocalAddr a7 8 8)
    (h13 : LocalAddr a13 1 0) (h14 : LocalAddr a14 1 0) (h16 : LocalAddr a16 1 0) (h3 : LocalAddr a3 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) :
    ∀ (j i : Nat) (P junk : List Allocation) (d7 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      i + j = n → P.length = k → d7.size = 8 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) → anyEq g x i = false →
      P[r]? = some ⟨#[b0], raddr, 1, .Stack, true, ()⟩ → P[kx]? = some (iterAt ks (a + 8 * (i : Nat)) (a + 8 * (n : Nat)) ax) →
      SliceRef 8 8 P n (some (ks, a)) → IntAt sg P kX aX x → (∀ i, i < n → IntAt sg P ks (a + 8 * (i : Nat)) (g i)) →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp (P.set kx (iterAt ks (a + 8 * (anyStop g x j i : Nat)) (a + 8 * (n : Nat)) ax)) r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ (containsAnyLocals kx ax kX aX d7 x0 x1 x2 a4 a7 a13 a14 a16 a3 ++ junk)) acc
          (containsAnyFrame sg ns k x0 x1 x2 a4 a7 a13 a14 a16 a3 nb ub r raddr :: cf :: callers) out c) := by
  cases sg
  all_goals
    simp only [IntIn] at *
    minirust_open hb hp
    have hbox : BoxAddr ax (([] : Bytes).length + 16 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using hax
    intro j
    induction j with
    | zero =>
      intro i P junk d7 acc c hi hk hd7 hj hf hR hX hs hXX hE
      obtain rfl : i = n := by omega
      have hkl : kx < P.length := (List.getElem?_eq_some_iff.mp hX).1
      rw [hf, anyStop]
      have hpe : 0 < a + 8 * (i : Int) ∧ a + 8 * (i : Int) < U64_MOD := by
        obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
        omega
      have hset : P.set kx (iterAt ks (a + 8 * (i : Nat)) (a + 8 * (i : Nat)) ax) = P := List.set_of_getElem?_eq hX
      generalize a + 8 * (i : Int) = p at *
      have hXs : Unit → _ := fun _ => hX
      have HN := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
          (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) =>
        sliceIterNext_none_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨_, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) (P ++ L) k r raddr x0 x1 acc cf callers
          nb ub c out kx ax .Stack [] [] (some (ks, p)) h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl]; simpa [vecPtr] using hXs ()) rfl hbox h7 hpe.1 hpe.2
      simp only [List.length_nil, Int.natCast_zero, Int.add_zero, optPtrBytes_none] at HN
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd7
      subst hk
      clear hs hXX hE hXs hf
      simp only [iterAt, ptrBytes, List.cons_append, List.nil_append] at hX
      minirust_facts
      simp only [containsAnyLocals, containsAnyFrame, soloMachine, ptrBytes, List.cons_append, List.nil_append] at ⊢
      minirust_steps_to_top [SliceIterNext.Iter_next]
      minirust_call' HN entering 2
      simp only [soloMachine, List.replicate_succ, List.replicate_zero] at ⊢
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    | succ j ih =>
      intro i P junk d7 acc c hi hk hd7 hj hf hR hX hs hXX hE
      have hkl : kx < P.length := (List.getElem?_eq_some_iff.mp hX).1
      have hgi := hg i (by omega)
      have hEi := hE i (by omega)
      have hs1 : SliceRef 8 8 P (j + 1) (some (ks, a + 8 * (i : Nat))) := by
        have h := hs.drop (by omega) (j := i) (by omega)
        rwa [show n - i = j + 1 by omega, show ((8 * i : Nat) : Int) = 8 * (i : Int) by omega] at h
      have hend : a + 8 * (i : Int) + (8 : Nat) * ((j : Int) + 1) = a + 8 * (n : Nat) := by omega
      have hn1 : a + 8 * (i : Int) + (8 : Nat) = a + 8 * ((i + 1 : Nat) : Int) := by omega
      have hXs : Unit → _ := fun _ => hX
      have HN := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
          (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) (h8 : ks ≠ r) =>
        sliceIterNext_some_summary o prog gp fp vp ns.SliceIterNext (.Int ⟨_, 8⟩) 8 8 h_SliceIterNext p_SliceIterNext rfl (by omega) (by omega) (by simp [ElemAlign]) (P ++ L) k r raddr x0 x1 acc cf callers
          nb ub c out kx ax .Stack [] [] ks (a + 8 * (i : Nat)) j h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl, hend]; simpa using hXs ()) rfl hbox h7 (hs1.append L) h8 hskx
      simp only [List.length_nil, Int.natCast_zero, Int.add_zero, List.nil_append, List.append_nil, hend, hn1, List.set_append_left _ _ hkl] at HN
      replace ih := fun junk d7 acc c h1 h2 h3 => ih (i + 1) (P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax)) junk d7 acc c (by omega) (by simpa using hk) h1 h2 h3
        (by rw [List.getElem?_set_ne hrx]; exact hR) (List.getElem?_set_self hkl) (hs.frame (fun k a h => by cases h; exact List.getElem?_set_ne hskx.symm))
        (hXX.frame (List.getElem?_set_ne hXkx.symm)) (fun i h => (hE i h).frame (List.getElem?_set_ne hskx.symm))
      simp only [List.set_set] at ih
      have hR1 : (P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax))[r]? = _ := (List.getElem?_set_ne hrx).trans hR
      obtain ⟨sa, als, kd, dl, dr, ⟨e1, e2, e3⟩, e4⟩ := hEi
      obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
      simp only [intBytes] at e1 e3 f1 f3
      have hE1 : (P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax))[ks]? = _ := (List.getElem?_set_ne hskx.symm).trans e1
      have hF1 : (P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax))[kX]? = _ := (List.getElem?_set_ne hXkx.symm).trans f1
      have hPl : (P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax)).length = P.length := List.length_set
      have hsn : anyEq g x (i + 1) = decide (g i = x) := by rw [anyEq, hf, Bool.false_or]
      have hany : g i = x → anyEq g x n = true := fun h => (anyEq_iff g x n).mpr ⟨i, by omega, h⟩
      have hst1 : g i = x → a + 8 * ((anyStop g x (j + 1) i : Nat) : Int) = a + 8 * ((i + 1 : Nat) : Int) := fun h => by rw [anyStop, ite_eq_left h]
      have hst2 : g i ≠ x → anyStop g x (j + 1) i = anyStop g x j (i + 1) := fun h => by rw [anyStop, ite_eq_right h]
      rw [e4] at HN
      generalize hP1 : P.set kx (iterAt ks (a + 8 * ((i + 1 : Nat) : Int)) (a + 8 * (n : Nat)) ax) = P1 at *
      generalize a + 8 * ((i + 1 : Nat) : Int) = p1 at *
      rw [hsn] at ih
      generalize g i = y at *
      first
      | (obtain ⟨hx1, hx2⟩ := I64.bounds hx; obtain ⟨hy1, hy2⟩ := I64.bounds hgi)
      | (obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hgi)
      have hl1 : ks < P.length := (List.getElem?_eq_some_iff.mp e1).1
      have hl2 : kX < P.length := (List.getElem?_eq_some_iff.mp f1).1
      have hln : ∀ z : Int, (i64Bytes z).length = 8 := fun _ => rfl
      have hlu : ∀ z : Int, (u64Bytes z).toList.length = 8 := fun _ => rfl
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd7
      subst hk
      subst f4
      simp only [hln, hlu] at e3 f3
      clear hln hlu hs hs1 hE hXs hf hsn hn1 hend e4
      simp only [iterAt, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hX hE1 hF1
      by_cases hxy : y = x
      · rw [hany hxy, hst1 hxy]
        clear hany ih hst1 hst2
        subst hxy
        minirust_facts
        simp only [containsAnyLocals, containsAnyFrame, soloMachine, ptrBytes, List.cons_append, List.nil_append] at ⊢
        minirust_steps_to_top [SliceIterNext.Iter_next]
        minirust_call' HN entering 2
        simp only [soloMachine, ptrBytes, ← hPl] at ⊢
        minirust_run 24
        refine Reaches.here (M := BasicMemory) ?_
        unfold CallExit
        refine ⟨_, _, _, ?_, rfl⟩
        minirust_junk_parts
      · rw [hst2 hxy]
        clear hany hst1 hst2
        minirust_facts
        simp only [containsAnyLocals, containsAnyFrame, soloMachine, ptrBytes, List.cons_append, List.nil_append] at ⊢
        minirust_steps_to_top [SliceIterNext.Iter_next]
        minirust_call' HN entering 2
        simp only [soloMachine, ptrBytes, ← hPl] at ⊢
        minirust_steps_to_block 1 0
        simp only [hPl] at ⊢
        refine ih (junk ++ _) _ _ _ ?_ ?_ ?_
        · rfl
        rotate_left
        · rw [decide_eq_false hxy]
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hj a h
        · clear ha
          revert a h
          minirust_junk_parts

/-- **`any(|y| *y == *x)`** of a `slice::Iter<T>` over the `n` elements `g i` of a slice: is one of them `x`? The iterator ends behind the first one that is. -/
theorem containsAny_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (sg : Signedness) (ns : ContainsAny.Names) (hb : ContainsAny.Body prog ns sg 8 (.Int ⟨sg, 8⟩) 8) (hp : ContainsAny.Ptrs fp ns) (n ks kX : Nat) (a aX x : Int) (g : Nat → Int) (hx : IntIn sg x) (hg : ∀ i, i < n → IntIn sg (g i))
    (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 16) (hskx : ks ≠ kx) (hXkx : kX ≠ kx) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → kx ≠ r → ks ≠ r → kX ≠ r → pre[kx]? = some (iterAt ks a (a + 8 * (n : Nat)) ax) → SliceRef 8 8 pre n (some (ks, a)) → IntAt sg pre kX aX x →
      (∀ i, i < n → IntAt sg pre ks (a + 8 * (i : Nat)) (g i)) →
      Reaches o (CallExit prog gp fp vp (pre.set kx (iterAt ks (a + 8 * (anyStop g x n 0 : Nat)) (a + 8 * (n : Nat)) ax)) r raddr 1 (boolBytes (anyEq g x n)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kX aX).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ContainsAny.Iter_any ns sg 8 (.Int ⟨sg, 8⟩) 8) 11 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2 hrx hrs hrX hX hs hXX hE
  have hb0 := hb
  have hp0 := hp
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hXs : Unit → _ := fun _ => And.intro hX (And.intro hs (And.intro hXX hE))
  have hpe : 0 < a ∧ a < U64_MOD ∧ 0 < a + 8 * (n : Int) ∧ a + 8 * (n : Int) < U64_MOD := by
    obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
    omega
  have hks : ks < pre.length := by
    obtain ⟨sa, als, kd, sl, S, sr, e1, e2, e3, e4, ⟨e5, e6, e7⟩, e8⟩ := hs
    exact (List.getElem?_eq_some_iff.mp e1).1
  obtain ⟨sX, alX, kdX, dlX, drX, ⟨f1, f2, f3⟩, f4⟩ := hXX
  have hl2 : kX < pre.length := (List.getElem?_eq_some_iff.mp f1).1
  have hkl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hln : ∀ z : Int, (intBytes sg z).length = 8 := fun _ => intBytes_length _ _
  simp only [hln] at f3
  subst f4
  clear hs hE hln
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, hz⟩ := Bytes.eight (intBytes_length sg x)
  rw [hz] at f1
  clear hz
  simp only [iterAt, ptrBytes, List.cons_append, List.nil_append] at hX f1
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_block 1 0
  obtain ⟨h1', h2', h3', h4'⟩ := hXs ()
  refine containsAny_loop o prog gp fp vp sg ns hb0 hp0 n ks kX _ _ x g hx hg kx ax hax hskx hXkx _ r hrx hrs hrX raddr _ _ _ _ _ _ _ _ _ b0 hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    cf callers nb ub out n 0 pre [] _ _ _ (by omega) rfl rfl (by simp) rfl hR (by simpa using h1') h2' h3' h4'
  all_goals (solve | minirust_call_side)

end MiniRust.Library
