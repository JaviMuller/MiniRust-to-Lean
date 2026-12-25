import MiniRustStd.Iter.SliceFoldVecLoop
import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustTools.Types.Literals

/-!
# `slice::Iter::fold` with a `Vec` as accumulator, for a closure without an environment

For a slice with elements.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `sliceFoldVec_cons` for a closure without an environment. -/
theorem sliceFoldVec_cons_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (n : Nat) (ks : Nat) (a : Int) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es) (pre P0 : List Allocation) (ids0 : List Nat) (Own : Nat → Owns)
    (hOk : ∀ i, OwnsOk vecV (Own i)) (hTy : ∀ i M a ids, Own i M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (htk : P0.take pre.length = pre) (hpl : pre.length ≤ P0.length) (hids0 : ∀ i ∈ ids0, pre.length ≤ i) (hS : SliceRef sz al pre n (some (ks, a)))
    (hn : 0 < n) (hlt : ∀ i ∈ ids0, i < P0.length) (hO : Own 0 P0 a0 ids0) (vE : Val BasicMemory) (hE : TypedAt P0 (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (he : eb = [])
    (hrow : FoldRowH o prog gp fp vp ns.one__closure_0_ es ea vecV ⟨sharedRefTy sz al, 8, 8⟩ (fun i => ptrBytes ks (a + sz * (i : Nat))) eb pre Own 0 n) :
    ∀ (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String), P0.length = k → pre.length ≤ r → r ∉ ids0 → RetSlot P0 r raddr 24 8 → LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 → LocalAddr x1 8 16 → LocalAddr x2 8 24 → LocalAddr x3 ea es →
      Reaches o (CallExitOwn prog gp fp vp P0 r raddr vecV ids0 (Own n) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P0 ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨((ptrBytes ks a ++ ptrBytes ks (a + sz * n))).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨a0.toArray, x2, 8, .Stack, true, ()⟩, ⟨eb.toArray, x3, ea, .Stack, true, ()⟩])
          acc (callFrame3 (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) 29 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    have hb0 := hb
    have hp0 := hp
    minirust_open hb hp
    intro k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hprl hr0 hslot hr h0 h1 h2 h3
    subst hk
    have hPe : pre ++ P0.drop pre.length = P0 := by conv => rhs; rw [← List.take_append_drop pre.length P0, htk]
    have hSP : SliceRef sz al P0 n (some (ks, a)) := by rw [← hPe]; exact hS.append _
    clear hPe
    obtain ⟨vA, hvA⟩ := hTy 0 P0 a0 ids0 hO
    have hA := hvA P0
    clear hvA
    obtain ⟨sa, als, kks, sl, S, sr, hSk, hSl0, ha, hsl, has, hszn⟩ := hSP
    have ha00 := ha0
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
    obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
    have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
    have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
    have f2 := hea.pow2
    have hpt0 := hpt
    simp only [T, x86_64] at hpt
    have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
    have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
    have ep := hal.pow2
    obtain ⟨N, hN⟩ : ∃ N : Int, N = ((n : Nat) : Int) := ⟨_, rfl⟩
    have hSl : (S.length : Int) = sz * N := by rw [hN]; exact_mod_cast hSl0
    have hszn' : (sz : Int) * N < TWO_POW_63 := by rw [hN]; exact_mod_cast Nat.lt_succ_of_le hszn
    have m0 : N ≤ sz * N := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ N by omega)
      omega
    have hN0 : 0 < N := by omega
    have hszN : (sz : Int) ≤ sz * N := by
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ N by omega) (show (0 : Int) ≤ sz by omega)
      omega
    have hdiv : (sz : Int) * N / sz = N := Int.mul_ediv_cancel_left _ (by omega)
    have hmod : (sz : Int) * N % sz = 0 := Int.mul_emod_right _ _
    have hdivt : ((sz : Int) * N).tdiv sz = N := Int.mul_tdiv_cancel_left _ (by omega)
    have hmodt : ((sz : Int) * N).tmod sz = 0 := Int.mul_tmod_right _ _
    obtain ⟨has0, has1, has2⟩ := has
    have hksl : ks < P0.length := (List.getElem?_eq_some_iff.mp hSk).1
    have hesd : eb.length = es := heb
    have hfacts : Unit → _ := fun _ => And.intro hN (And.intro hrow (And.intro hS (And.intro hOk (And.intro hTy (And.intro hO (And.intro hids0 (And.intro hlt (And.intro htk hslot))))))))
    have hrl := (hslot.elim).choose_spec.2.1
    subst heb
    rw [← hN]
    clear hN hrow hSl0 hszn hS hOk hTy hO hids0 hlt htk
    have haa := ha
    subst ha
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour ha0
    dsimp only [vecV, Entry.vecTy] at hdecA hencA hchkA habiA hretA
    subst he
    (try simp only [List.length_nil] at hdec henc hchk habi hret h3 hesa hes)
    minirust_facts
    simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero,
      List.toList_toArray] at ⊢
    minirust_steps_to_block 13 0
    obtain ⟨hN, hrow, hS, hOk, hTy, hO, hids0, hlt, htk, hslot⟩ := hfacts ()
    subst hN
    refine sliceFoldVec_start o prog gp fp vp ns _ ea pt sz al fl sg ne neI hb0 hp0 hpt0 hsz hsa hal hea hesa hes n ks _ _ _ ha00 rfl pre P0 ids0 Own hOk hTy htk hpl hids0 hS
      20 46 _ r raddr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf callers nb ub out hslot hr0 hprl _ _ _ hn rfl hlt hO ?hM rfl rfl ?hd0 ?hd1 hrow
    case hM => rfl
    case hd0 =>
      simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
      minirust_junk_parts
    case hd1 =>
      simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
      minirust_junk_parts
    all_goals first | (minirust_call_side; done) | simp

end MiniRust.Library
