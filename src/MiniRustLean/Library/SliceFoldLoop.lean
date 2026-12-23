import MiniRustLean.Library.MapAdaptor
import MiniRustLean.Proof.SliceRef

/-!
# The loop of `<slice::Iter<T> as Iterator>::fold` with `map_fold`'s closure

By induction on the elements left, over a row of calls (`FoldRow`) on the pointers to the elements; then the closure is dropped. The slice is in
the memory before every call (`SliceRef`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `slice::Iter<T>`'s fields: the pointer to the first element, the end's, the marker. -/
abbrev sliceIterF : List (Nat × Ty) :=
  [(0, .Tuple [(0, .Ptr (.Raw .None))] ⟨8, 8, none⟩ none), (8, .Ptr (.Raw .None)), (16, .Tuple [] ⟨0, 1, none⟩ none)]

/-- `slice::Iter::fold`'s frame at the head of its loop (block 13); `J0`, `J1`: how many allocations of its temporaries lie before and
behind the accumulator, the index and the length. -/
def sliceFoldFrame (f : Function) (k J0 J1 : Nat) (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int) (nb : BbName) (ub : Option BbName)
    (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨k + 4⟩, ())⟩), (⟨26⟩, ⟨a26, some (⟨k + 5⟩, ())⟩),
      (⟨42⟩, ⟨a42, some (⟨k + 6⟩, ())⟩), (⟨43⟩, ⟨a43, some (⟨k + 7⟩, ())⟩), (⟨44⟩, ⟨a44, some (⟨k + 8⟩, ())⟩),
      (⟨45⟩, ⟨a45, some (⟨k + 9⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨k + (J0 + 10)⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨k + (J0 + 1 + 10)⟩, ())⟩),
      (⟨17⟩, ⟨a17, some (⟨k + (J0 + 2 + 10)⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + (J0 + (J1 + 3) + 10)⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨13⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the iterator `ib`, the closure's environment `eb`, the index `i`, the length `n`, the drop flags. -/
def sliceFoldLocals (ib eb : Bytes) (i n : Int) (J0 J1 : List Allocation)
    (x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int) (junk : List Allocation) : List Allocation :=
  ⟨#[], x0, 1, .Stack, true, ()⟩ :: ⟨ib.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨#[], x2, 1, .Stack, true, ()⟩ ::
   ⟨eb.toArray, x3, 8, .Stack, true, ()⟩ :: ⟨#[], a14, 1, .Stack, true, ()⟩ :: ⟨#[], a26, 1, .Stack, true, ()⟩ :: ⟨#[], a42, 1, .Stack, true, ()⟩ ::
   ⟨#[.Init 0 none], a43, 1, .Stack, true, ()⟩ :: ⟨#[.Init 1 none], a44, 1, .Stack, true, ()⟩ :: ⟨#[.Init 0 none], a45, 1, .Stack, true, ()⟩ ::
   (J0 ++ (⟨#[], a15, 1, .Stack, true, ()⟩ :: ⟨u64Bytes i, a16, 8, .Stack, true, ()⟩ :: ⟨u64Bytes n, a17, 8, .Stack, true, ()⟩ ::
    (J1 ++ (⟨#[], a25, 1, .Stack, true, ()⟩ :: junk))))

/-- **The loop of `slice::Iter::fold`**, by induction on the elements left. -/
theorem sliceFoldUnit_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldUnit.Names) (tot : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : SliceFoldUnit.Body prog ns tot pt sz al fl fs fa sz xt rt rs ral rs) (hp : SliceFoldUnit.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (htot8 : tot % 8 = 0) (htot : tot ≤ 9223372036854775807)
    (n : Nat) (ks : Nat) (a : Int) (eb' : Bytes) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb' mid post)
    (J0 J1 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack) (hJ1 : ∀ a ∈ J1, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 tot)
    (h14 : LocalAddr a14 1 0) (h26 : LocalAddr a26 1 0) (h42 : LocalAddr a42 1 0) (h43 : LocalAddr a43 1 1) (h44 : LocalAddr a44 1 1)
    (h45 : LocalAddr a45 1 1) (h15 : LocalAddr a15 1 0) (h16 : LocalAddr a16 8 8) (h17 : LocalAddr a17 8 8) (h25 : LocalAddr a25 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 0 1) :
    ∀ (j i : Nat) (eb : Bytes) (pre junk : List Allocation) (acc : List Access) (c : Nat),
      i + (j + 1) = n → pre.length = k → eb.length = tot → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.MapFoldCallUnit.map_fold__closure_0_ tot 8 unitV ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) [] eb' mid (j + 1) i [] eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ sliceFoldLocals (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) eb i n J0 J1 x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25 junk) acc
          (sliceFoldFrame (SliceFoldUnit.Iter_fold ns tot pt sz al fl fs fa sz xt rt rs ral rs) k J0.length J1.length x0 x1 x2 x3 a14 a26 a42 a43 a44 a45 a15 a16 a17 a25
            nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  minirust_forget MapFoldCallUnit
  minirust_forget MapFoldDrop
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hsaI : (sz : Int) % al = 0 := by exact_mod_cast hsa
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  intro j
  induction j with
  | zero =>
    intro i eb pre junk acc c hij hk heb hj hrow
    subst hk
    obtain ⟨hI, -, a1, e1, m, hc, -, ha1, hrow⟩ := hrow
    obtain rfl : a1 = [] := List.eq_nil_of_length_eq_zero ha1
    have hl1 := hc.1
    have he1 := hc.2.1
    obtain ⟨-, rfl, rfl⟩ := hrow
    obtain rfl : n = i + 1 := by omega
    obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
    obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
    have hl2 := hdrop.1
    obtain ⟨⟨pd, hpd⟩, _, lsd, bld, std, rfl, hnd, hD⟩ := hdrop.call
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    subst heb
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hI
    have hSl : (S.length : Int) = sz * (i + 1 : Nat) := by exact_mod_cast hSl0
    have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * i + sz ≤ sz * (i + 1 : Nat) := by
      have := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ (i + 1 : Nat) by omega) (show (0 : Int) ≤ sz by omega)
      rwa [Int.mul_add, Int.mul_one] at this
    have hszn' : (sz : Int) * (i + 1 : Nat) < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
    have hnn : (((i + 1 : Nat) : Nat) : Int) ≤ sz * ((i + 1 : Nat) : Nat) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (((i + 1 : Nat) : Nat) : Int) by omega)
      omega
    have hszb : (sz : Int) < 9223372036854775808 := by omega
    have hin : (i : Int) ≤ sz * i := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (i : Int) by omega)
      omega
    have hal2 : (sa + sl.length + sz * (i : Int)) % al = 0 := by
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hcomm : (i : Int) * sz = sz * i := Int.mul_comm _ _
    rw [← hcomm] at hal2
    dsimp only at hC
    rw [← hcomm] at hC
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
    dsimp only [unitV] at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [sliceFoldLocals, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 hC entering 4
    simp only [soloMachine, ptrBytes, ← hl1] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hD entering 2
    simp only [soloMachine, ← hl2, ← hl1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts
  | succ j ih =>
    intro i eb pre junk acc c hij hk heb hj hrow
    subst hk
    obtain ⟨hI, -, a1, e1, m, hc, -, ha1, hrow⟩ := hrow
    obtain rfl : a1 = [] := List.eq_nil_of_length_eq_zero ha1
    have hl1 := hc.1
    have he1 := hc.2.1
    replace ih := ih (i + 1) e1 m
    replace ih := fun junk acc c h => ih junk acc c (by omega) hl1 (he1.trans heb) h hrow
    have hne : ¬ ((i : Int) + 1 = n) := by omega
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    subst heb
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, rfl, hsl, has, hszn⟩ := hI
    have hSl : (S.length : Int) = sz * n := by exact_mod_cast hSl0
    have m0 : (0 : Int) ≤ sz * i := Int.mul_nonneg (by omega) (by omega)
    have m1 : (sz : Int) * i + sz ≤ sz * n := by
      have := Int.mul_le_mul_of_nonneg_left (show (i : Int) + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
      rwa [Int.mul_add, Int.mul_one] at this
    have hszn' : (sz : Int) * n < 9223372036854775808 := by exact_mod_cast Nat.lt_succ_of_le hszn
    have hnn : ((n : Nat) : Int) ≤ sz * (n : Nat) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ ((n : Nat) : Int) by omega)
      omega
    have hszb : (sz : Int) < 9223372036854775808 := by omega
    have hin : (i : Int) ≤ sz * i := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ (i : Int) by omega)
      omega
    have hal2 : (sa + sl.length + sz * (i : Int)) % al = 0 := by
      rw [Int.add_emod, hsl, Int.mul_emod, hsaI]; simp
    have hcomm : (i : Int) * sz = sz * i := Int.mul_comm _ _
    rw [← hcomm] at hal2
    dsimp only at hC
    rw [← hcomm] at hC
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
    dsimp only [unitV] at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [sliceFoldLocals, sliceFoldFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 hC entering 4
    simp only [soloMachine, ptrBytes, ← hl1] at ⊢
    minirust_steps_to_block 13 0
    simp only [sliceFoldLocals, sliceFoldFrame, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
      Int.natCast_add, Int.cast_ofNat_Int] at ih
    simp only [hl1] at ⊢
    refine ih (junk ++ _) _ _ ?hj
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hj b h
    · clear hb
      revert b h
      minirust_junk_parts

end MiniRust.Library
