import MiniRustLean.Library.SliceFoldValLoop
import MiniRustLean.Library.SliceFoldLoop
import MiniRustLean.Library.BundlesFold
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Proof.RefCallIn
/-!
# `slice::Iter::fold` with an accumulator of 8 bytes, the closure without an environment

`sliceFoldVal_cons_empty`.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `sliceFoldVal_cons` for a closure without an environment. -/
theorem sliceFoldVal_cons_empty (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (at_ : Ty) (fl : List (Nat × Ty))
    (hb : SliceFold.Body prog ns es ea pt sz al at_ fl sz) (hp : SliceFold.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hat : at_.layout T = .Sized 8 8) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807)
    (n : Nat) (hn : 0 < n) (ks : Nat) (a : Int) (a0 eb res eb' : Bytes) (pre post : List Allocation) (ha0 : a0.length = 8)
    (heb : eb.length = es) (vA vE : Val BasicMemory) (hA : TypedAt pre at_ vA a0) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (he : eb = [])
    (hrow : FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.fold_none__closure_0_ es ea ⟨at_, 8, 8⟩ ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res eb' post n 0 a0 eb pre) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) ⟨at_, 8, 8⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨at_, 8, 8⟩ (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 eb pre res post := by
  have hb0 := hb
  have hp0 := hp
  have hl := hrow.length_eq
  minirust_open hb hp
  refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, SliceFold.Iter_fold ns es ea pt sz al at_ fl sz, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) (by omega) hrl
  replace hE := hE.append L
  replace hA := hA.append L
  replace hrow := hrow.append (fun _ L h => h.append L) L
  clear hrl hl
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hS := hrow.1
  obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, ha, hsl, has, hszn⟩ := hS
  have hA0 := hA
  have ha00 := ha0
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have hat0 := hat
  have hpt0 := hpt
  simp only [T, x86_64] at hpt hat
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  obtain ⟨N, hN⟩ : ∃ N : Int, N = ((n + 1 : Nat) : Int) := ⟨_, rfl⟩
  have hSl : (S.length : Int) = sz * N := by rw [hN]; exact_mod_cast hSl0
  have hszn' : (sz : Int) * N < 9223372036854775808 := by rw [hN]; exact_mod_cast Nat.lt_succ_of_le hszn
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
  have hksl : ks < pre.length := (List.getElem?_eq_some_iff.mp hS).1
  subst heb
  subst ha
  rw [← hN]
  have hNs : Unit → _ := fun _ => hN
  have hrows : Unit → _ := fun _ => hrow
  clear hN hrow hSl0 hszn
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := Bytes.eight ha0
  dsimp only [iterV] at hr h0 h1 h2 h3 hslot hdec henc hchk habi hret hdecA hencA hchkA habiA hretA
  subst he
  (try simp only [List.length_nil] at hdec henc hchk habi hret h3 hesa hes)
  minirust_facts
  simp only [callFrame3, soloMachine, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero,
    List.toList_toArray] at ⊢
  minirust_steps_to_block 13 0
  have hN := hNs ()
  subst hN
  have hrow := hrows ()
  refine sliceFoldVal_start o prog gp fp vp ns _ ea pt sz al at_ fl hb0 hp0 hpt0 hsz hsa hal hat0 hea hesa hes (n + 1) ks _ res eb' _ ha00 post 20 46
    _ r raddr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf callers nb ub out hslot n _ _ pre _ _ _ rfl rfl ha00 ⟨_, hA0⟩ rfl ?hM rfl rfl ?hd0 ?hd1 hrow
  case hM => rfl
  case hd0 =>
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
    minirust_junk_parts
  case hd1 =>
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
    minirust_junk_parts
  all_goals first | (minirust_call_side; done) | simp

end MiniRust.Library
