import MiniRustLean.Library.SliceFoldValEmpty
import MiniRustLean.Library.SliceFoldValEnv
import MiniRustLean.Library.SliceFoldLoop
import MiniRustLean.Library.BundlesFold
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Proof.RefCallIn
/-!
# `slice::Iter::fold` with an accumulator of 8 bytes

`sliceFoldVal_cons` and `sliceFoldVal_nil`: the fold over any closure given by a row of its calls (`FoldRow`).
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<slice::Iter<T> as Iterator>::fold`** over no elements: the first accumulator. -/
theorem sliceFoldVal_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (at_ : Ty) (fl : List (Nat × Ty))
    (hb : SliceFold.Body prog ns es ea pt sz al at_ fl sz) (hp : SliceFold.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hat : at_.layout T = .Sized 8 8) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807)
    (q : Option (Nat × Int)) (hq : 0 < vecAddr al q ∧ vecAddr al q < 18446744073709551616) (a0 eb : Bytes) (pre : List Allocation) (ha0 : a0.length = 8)
    (heb : eb.length = es) (vA vE : Val BasicMemory) (hA : TypedAt pre at_ vA a0) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) ⟨at_, 8, 8⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨at_, 8, 8⟩ (vecPtr al q ++ vecPtr al q) a0 eb pre a0 pre := by
  minirust_open hb hp
  refine ⟨rfl, ⟨_, by constructor <;> assumption⟩, SliceFold.Iter_fold ns es ea pt sz al at_ fl sz, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hE := hE.append L
  replace hA := hA.append L
  clear hrl
  generalize pre ++ L = pre at *
  subst hk
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl, hR, hR'⟩ := hslot.elim8
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := Bytes.eight ha0
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have ep := hal.pow2
  have hpt0 := hpt
  simp only [T, x86_64] at hpt hat
  subst heb
  dsimp only [iterV] at *
  (try simp only [FnIn, FnAt, Map.get?] at *)
  obtain ⟨hq1, hq2⟩ := hq
  rcases (show eb = [] ∨ eb ≠ [] by exact Classical.em _) with rfl | hne <;> rcases q with _ | ⟨ks, a⟩
  all_goals
    (try simp only [List.length_nil] at *)
    simp only [vecAddr] at hq1 hq2
    minirust_facts
    simp only [callFrame3, soloMachine, vecPtr, u64Bytes, ptrBytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero,
      List.toList_toArray] at ⊢
    minirust_run 24 then
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts

/-- **`<slice::Iter<T> as Iterator>::fold`** with an accumulator of 8 bytes, over a slice of `n > 0` elements: the closure is called on the accumulator
and the pointer to each element (`FoldRow`), `res` is what the last call returns. -/
theorem sliceFoldVal_cons (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFold.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (at_ : Ty) (fl : List (Nat × Ty))
    (hb : SliceFold.Body prog ns es ea pt sz al at_ fl sz) (hp : SliceFold.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hat : at_.layout T = .Sized 8 8) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807)
    (n : Nat) (hn : 0 < n) (ks : Nat) (a : Int) (a0 eb res eb' : Bytes) (pre post : List Allocation) (ha0 : a0.length = 8)
    (heb : eb.length = es) (vA vE : Val BasicMemory) (hA : TypedAt pre at_ vA a0) (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (hrow : FoldRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.fold_none__closure_0_ es ea ⟨at_, 8, 8⟩ ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res eb' post n 0 a0 eb pre) :
    Fn3To o prog gp fp vp ns.Iter_fold (iterV sliceIterF) ⟨at_, 8, 8⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨at_, 8, 8⟩ (ptrBytes ks a ++ ptrBytes ks (a + sz * n)) a0 eb pre res post := by
  by_cases he : eb = []
  · exact sliceFoldVal_cons_empty o prog gp fp vp ns es ea pt sz al at_ fl hb hp hpt hsz hsa hal hat hea hesa hes n hn ks a a0 eb res eb' pre post ha0 heb vA vE hA hE he hrow
  · exact sliceFoldVal_cons_env o prog gp fp vp ns es ea pt sz al at_ fl hb hp hpt hsz hsa hal hat hea hesa hes n hn ks a a0 eb res eb' pre post ha0 heb vA vE hA hE he hrow

end MiniRust.Library
