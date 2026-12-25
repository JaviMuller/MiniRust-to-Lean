import MiniRustLean.Library.Vec.ConvertToVecDStart
import MiniRustLean.Library.Vec.ConvertToVecDEnter
import MiniRustLean.Library.Vec.ConvertToVecDStep
import MiniRustLean.Library.Vec.ConvertToVecDFinish
import MiniRustLean.Library.Vec.ConvertToVecDZero

/-!
# `<T as ConvertVec>::to_vec` for elements that own memory

The clone of the element type is a hypothesis (`RefCloneTo`, `Proof/RefClone.lean`), so the summary holds for every element type of
alignment 8 whose `clone` returns a new representation of the same value. `convertToVecD_vals`: a slice of any length.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

/-- **`<T as ConvertVec>::to_vec(s, Global)`** of a slice of `n > 0` elements that own memory: each is cloned (`hcl`) into a new
buffer; the result represents the same values in new allocations. `hty`: what `rp` represents is a value of the type `pt`. -/
theorem convertToVecD_summary {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (n : Nat) (hxn : xs.length = n) (hn0 : 0 < n) (hn : sz * n ≤ VEC_BYTES_MAX)
    (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.Node_clone pt sz 8 rp x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (ks : Nat) (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes) (sp : Int) (idsx : List Nat),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      pre[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ →
      S.length = sz * n →
      (sa + sl.length) % 8 = 0 →
      LocalAddr sa 1 (sl.length + S.length + sr.length) →
      ks ≠ r →
      sp = sa + sl.length →
      Rep.seq sz rp pre xs idsx S →
      Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = 24 ∧
        CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => Rep.vec sz 8 rp A xs ids' res) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ks sp ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨26⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp idsx hk hslot hr h0 h1 h2 hS hSl hsl has hkr hsp hxs
  have hn' : sz * n < TWO_POW_63 := by omega
  have hsp8 : sp % 8 = 0 := hsp ▸ hsl
  have hQ : SliceRef sz 8 pre n (some (ks, sp)) := ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, has, by omega⟩
  refine Reaches.of_depth (d := callers.length + 2) (by simp only [soloMachine, minirust_depth]) ?_
  refine ReachesF.bind (R := CloneStart prog gp fp vp ns pt sz n (sz * n) ks sp pre k cf callers nb ub r raddr out x0 x1 x2)
    (ReachesF.floor (convertToVecD_start o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 n hn0 hn pre k r raddr x0 x1 x2 acc cf callers nb ub c out
      ks sa als kks sl S sr sp hk hslot hr h0 h1 h2 hS hSl hsl has hkr hsp) (by simp only [soloMachine, minirust_depth]; omega)) ?_
  intro m1 hm1
  have hd1 : callers.length + 2 ≤ Entry.depth m1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hm1
    simp only [soloMachine, minirust_depth]; omega
  refine ReachesF.bind (ReachesF.floor (convertToVecD_enter o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 rp xs n hn0 hn' ks sp pre k hk hQ
    cf callers nb ub r raddr out x0 x1 x2 m1 hm1) hd1) ?_
  rintro m2 ⟨i3, kb, i7, i10, i12, i13, i20, a3, a21, a26, a27, a34, a35, a36, a46, a47, a48, ab, a7, a10, a12, a13, a20, hA, hA2, hm2⟩
  have hdep : ∀ j m, CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 x0 x1 x2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 j m →
      callers.length + 2 ≤ Entry.depth m := by
    rintro j m ⟨_, _, _, _, _, _, _, rfl, _⟩
    simp only [soloMachine, minirust_depth]; omega
  refine Reaches.cycleEx (fun j m => j ≤ n ∧ CloneInv prog gp fp vp ns pt sz n ks sp rp xs pre k cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 x0 x1 x2 a3 a21 a26 a27 a34 a35 a36 a46 a47 a48 ab a7 a10 a12 a13 a20 j m)
    (fun j => n - j) ?_ (fun j m h => hdep j m h.2) 0 m2 ⟨Nat.zero_le _, hm2⟩
  rintro j m ⟨hjn, hm⟩
  by_cases hj : j < n
  · refine (convertToVecD_step o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 rp hg hty xs n hxn hn' ks sp pre k hk hcl sa als kks sl S sr idsx
      hS hSl hsp hsp8 has hxs cf callers nb ub r raddr out i3 kb i7 i10 i12 i13 i20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hA2 j hj m hm).mono
      (fun m' h => .inl ⟨j + 1, ⟨hj, h⟩, by omega⟩) (fun _ _ h => h)
  · obtain rfl : j = n := by omega
    exact (convertToVecD_finish o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 rp hg xs j hn0 hxn hn' ks sp pre k hk cf callers nb ub r raddr out
      hslot hr hQ i3 kb i7 i10 i12 i13 i20 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hA2 m hm).mono (fun _ h => .inr h) (fun _ _ h => h)

/-- **The memory `A` holds the values `xs` in a slice behind the pointer `q`**, each represented by `rp`; `ids`: what they own. -/
def SliceVals {α : Type} (sz : Nat) (rp : Rep α) (A : List Allocation) (xs : List α) (ids : List Nat) : Option (Nat × Int) → Prop
  | none => xs = [] ∧ ids = []
  | some (ks, sp) => ∃ (sa : Int) (als : Nat) (kks : AllocationKind) (sl S sr : Bytes),
      A[ks]? = some ⟨(sl ++ S ++ sr).toArray, sa, als, kks, true, ()⟩ ∧ S.length = sz * xs.length ∧ sp = sa + sl.length ∧
      sp % 8 = 0 ∧ LocalAddr sa 1 (sl.length + S.length + sr.length) ∧ Rep.seq sz rp A xs ids S

theorem SliceVals.append {α : Type} {sz : Nat} {rp : Rep α} (hg : rp.Good) {A : List Allocation} (L : List Allocation) {xs : List α}
    {ids : List Nat} : ∀ {q : Option (Nat × Int)}, SliceVals sz rp A xs ids q → SliceVals sz rp (A ++ L) xs ids q
  | none, h => h
  | some (_, _), ⟨sa, als, kks, sl, S, sr, h, h1, h2, h3, h4, h5⟩ =>
    ⟨sa, als, kks, sl, S, sr, getElem?_append_of_some h, h1, h2, h3, h4, (Rep.seq_good hg).append L h5⟩

theorem SliceVals.sliceRef {α : Type} {sz : Nat} {rp : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat} {n : Nat}
    (hn : xs.length = n) (hb : sz * n ≤ I64_MAX) :
    ∀ {q : Option (Nat × Int)}, SliceVals sz rp A xs ids q → SliceRef sz 8 A n q
  | none, h => by subst hn; exact by simp [SliceRef, h.1]
  | some (_, _), ⟨sa, als, kks, sl, S, sr, h, h1, h2, h3, h4, _⟩ => by
    subst hn; exact ⟨sa, als, kks, sl, S, sr, h, h1, h2, h3, h4, hb⟩

/-- A `Vec`'s three words, and its elements as a slice. -/
theorem Rep.vec_cases {α : Type} {sz : Nat} (hsz : 0 < sz) {rp : Rep α} {A : List Allocation} {xs : List α} {ids : List Nat} {bs : Bytes}
    (h : Rep.vec sz 8 rp A xs ids bs) : ∃ (cap : Nat) (q : Option (Nat × Int)) (ids' : List Nat),
      bs = vecHdr cap (vecPtr 8 q) xs.length ∧ cap ≤ I64_MAX ∧ xs.length ≤ cap ∧ sz * xs.length ≤ I64_MAX ∧
      (vecAddr 8 q % 8 = 0 ∧ 0 < vecAddr 8 q ∧ vecAddr 8 q < U64_MOD) ∧
      (∀ i ∈ ids', i ∈ ids) ∧ (∀ k a, q = some (k, a) → k ∈ ids) ∧ SliceVals sz rp A xs ids' q ∧ ∃ d, VecBuf sz 8 A cap q d := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨cap, kb, ab, d, ids', h1, h2, h3, rfl, rfl, h4, h5, h6, h7, h8, h9⟩
  · exact ⟨0, none, [], by simp [vecPtr, vecAddr], by omega, by simp, by simp, by simp [vecAddr], by simp, by simp, ⟨rfl, rfl⟩, [], rfl, rfl⟩
  · have hc : cap ≤ sz * cap := Nat.le_mul_of_pos_left cap hsz
    have hm : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ h2
    refine ⟨cap, some (kb, ab), ids', rfl, by omega, h2, by omega, ⟨h5, h6, by simp only [vecAddr]; omega⟩,
      fun i hi => List.mem_cons_of_mem _ hi, ?_, ⟨ab, 8, .Heap, [], d.take (sz * xs.length), d.drop (sz * xs.length), ?_, ?_, ?_, h5, ?_, h9⟩, d, h1, h3, h4,
      ⟨h5, h6, h7⟩, h8⟩
    · intro k a h; cases h; exact List.mem_cons_self
    · simpa using h4
    · rw [List.length_take]; omega
    · simp
    · refine ⟨by simp, h6, ?_⟩
      simp only [List.length_nil, List.length_take, List.length_drop]; omega

/-- `convertToVecD_summary` and `convertToVecD_zero` in one statement. -/
theorem convertToVecD_vals {α : Type} (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ConvertToVecD.Names) (pt : Ty) (sz : Nat) (hb : ConvertToVecD.Body prog ns pt sz sz 8 8) (hp : ConvertToVecD.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hsz2 : sz ≤ I64_MAX)
    (rp : Rep α) (hg : rp.Good) (hty : ∀ A x ids bs, rp A x ids bs → bs.length = sz → ∃ v, TypedBytes pt v bs)
    (xs : List α) (hn : sz * xs.length ≤ VEC_BYTES_MAX)
    (hcl : ∀ x ∈ xs, RefCloneTo o prog gp fp vp ns.Node_clone pt sz 8 rp x) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (q : Option (Nat × Int)) (idsx : List Nat),
      pre.length = k →
      RetSlot pre r raddr 24 8 →
      LocalAddr raddr 8 24 →
      LocalAddr x0 8 24 →
      LocalAddr x1 8 16 →
      LocalAddr x2 1 0 →
      SliceVals sz rp pre xs idsx q →
      (∀ k a, q = some (k, a) → k ≠ r) →
      Reaches o (fun m => ∃ (ids' : List Nat) (res : Bytes), (∀ i ∈ ids', k ≤ i) ∧ ids'.Nodup ∧ res.length = 24 ∧
        CallExitH prog gp fp vp pre r raddr 8 res.toArray ids' (fun A => Rep.vec sz 8 rp A xs ids' res) cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(vecPtr 8 q ++ (u64Bytes xs.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨#[], x2, 1, .Stack, true, ()⟩])
          acc ({ func := ConvertToVecD.Node_to_vec ns pt sz sz 8 8
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨26⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out q idsx hk hslot hr h0 h1 h2 hQ hqr
  by_cases h : xs = []
  · subst h
    refine (convertToVecD_zero o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 pre k r raddr x0 x1 x2 acc cf callers nb ub c out q hk hslot
      hr h0 h1 h2 (hQ.sliceRef rfl (by simp)) hqr).mono (fun m hm => ?_) fun _ _ h => h
    refine ⟨[], vecHdr 0 (vecPtr 8 none) 0, by simp, .nil, by rfl, ?_⟩
    obtain ⟨junk, accs, ch, hj, e⟩ := hm
    exact ⟨junk, accs, ch, .of_dead hj, .inl ⟨rfl, rfl, by simp [vecPtr, vecAddr]⟩, e⟩
  · have hl : 0 < xs.length := List.length_pos_iff.mpr h
    rcases q with _ | ⟨ks, sp⟩
    · exact absurd hQ.1 h
    · obtain ⟨sa, als, kks, sl, S, sr, hS, hSl, hsp, hsp8, has, hs⟩ := hQ
      exact convertToVecD_summary o prog gp fp vp ns pt sz hb hp hpt hsz hsa hsz2 rp hg hty xs xs.length rfl hl hn hcl
        pre k r raddr x0 x1 x2 acc cf callers nb ub c out ks sa als kks sl S sr sp idsx hk hslot hr h0 h1 h2 hS hSl (hsp ▸ hsp8) has
        (hqr _ _ rfl) hsp hs

end MiniRust.Library
