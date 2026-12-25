import MiniRustStd.Iter.SliceFoldVecMem
import MiniRustStd.Bundles.FoldVec
import MiniRustTools.Types.Literals

/-!
# `slice::Iter::fold` with a `Vec` as accumulator, over an empty slice

The first accumulator comes back.
-/


namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`<slice::Iter<T> as Iterator>::fold`** over an empty slice, with a `Vec` as accumulator: the first accumulator comes back. -/
theorem sliceFoldVec_nil (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SliceFoldDrop.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty)) (sg : Signedness) (ne : Nat) (neI : Int)
    (hb : SliceFoldDrop.Body prog ns es ea pt sz al fl sz sg ne neI) (hp : SliceFoldDrop.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ I64_MAX)
    (q : Option (Nat × Int)) (hq : 0 < vecAddr al q ∧ vecAddr al q < U64_MOD) (a0 eb : Bytes) (ha0 : a0.length = 24) (heb : eb.length = es)
    (P0 : List Allocation) (ids0 : List Nat) (Own : Owns) (hOk : OwnsOk vecV Own) (hTy : ∀ M a ids, Own M a ids → ∃ v, ∀ L, TypedAt L vecV.ty v a)
    (hlt : ∀ i ∈ ids0, i < P0.length) (hO : Own P0 a0 ids0) (vE : Val BasicMemory) (hE : TypedAt P0 (.Tuple fl ⟨es, ea, none⟩ none) vE eb) :
    ∀ (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String), P0.length = k → r ∉ ids0 → RetSlot P0 r raddr 24 8 → LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 → LocalAddr x1 8 16 → LocalAddr x2 8 24 → LocalAddr x3 ea es →
      Reaches o (CallExitOwn prog gp fp vp P0 r raddr vecV ids0 Own cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P0 ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(vecPtr al q ++ vecPtr al q).toArray, x1, 8, .Stack, true, ()⟩,
            ⟨a0.toArray, x2, 8, .Stack, true, ()⟩, ⟨eb.toArray, x3, ea, .Stack, true, ()⟩])
          acc (callFrame3 (SliceFoldDrop.Iter_fold ns es ea pt sz al fl sz sg ne neI) 29 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  intro k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hr0 hslot hr h0 h1 h2 h3
  subst hk
  obtain ⟨vA, hvA⟩ := hTy P0 a0 ids0 hO
  have hA := hvA P0
  clear hvA hTy
  obtain ⟨hrlz, hRz⟩ : r < P0.length ∧ True := ⟨(hslot.elim).choose_spec.2.1, trivial⟩
  have hfin := fun (Lc : List Allocation) (acc : List Access) (c : Nat) (hd : ∀ a ∈ Lc, a.live = false ∧ a.kind = .Stack) =>
    FoldMem.finish (prog := prog) (gp := gp) (fp := fp) (vp := vp) (raddr := raddr) (A := vecV) (cf := cf) (callers := callers) (nb := nb) (out := out) (acc := acc) (c := c)
      (FoldMem.start (m := Lc.length) hlt) (OwnAt.start hOk hO hlt) ha0 rfl hd hrlz hr0
  simp only [List.append_nil] at hfin
  replace hfin : Unit → _ := fun _ => hfin
  clear hO hOk hlt hRz
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, hrl, hR, hR'⟩ := hslot.elim24
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, rfl⟩ := Bytes.twentyfour ha0
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have ep := hal.pow2
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  subst heb
  dsimp only [vecV, Entry.vecTy] at hdecA hencA hchkA habiA hretA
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
      refine hfin () _ _ _ ?_
      minirust_junk_parts

end MiniRust.Library
