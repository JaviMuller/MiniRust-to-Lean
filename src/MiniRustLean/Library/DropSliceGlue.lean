import MiniRustLean.Library.DropSliceNop
import MiniRustLean.Library.BundlesBox
/-!
# `drop_in_place::<[T]>` for elements that need a drop

The loop that drops the elements of a slice one by one, for every `T` with drop glue (its alignment is 8: such a `T`
holds a pointer), from the drops of the elements, one after the other (`DropsRow`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `drop_in_place::<[T]>` of elements that need a drop, without `drop_in_place::<T>`.
minirust_generic_library DropSlice from "rust/vec4.json" fn 106 also 109 leaving 25

/-- **The drop glue `n` run on `j` consecutive elements** of `sz` bytes, from the `i`-th behind the address `a` of
allocation `kb`, one after the other, `kb` live with `N` bytes before each. -/
def DropsRow (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (sz kb : Nat) (a : Int) (N : Nat) : Nat → Int → List Allocation → List Allocation → Prop
  | 0, _, pre, post => post = pre
  | j + 1, i, pre, post => LiveAt pre kb a N ∧
      ∃ m, DropsTo o prog gp fp vp n kb (a + i * sz) pre m ∧ DropsRow o prog gp fp vp n sz kb a N j (i + 1) m post

theorem DropsRow.append {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {sz kb : Nat} {a : Int} {N : Nat} (L : List Allocation) : ∀ {j : Nat} {i : Int} {pre post : List Allocation},
    DropsRow o prog gp fp vp n sz kb a N j i pre post → DropsRow o prog gp fp vp n sz kb a N j i (pre ++ L) (post ++ L)
  | 0, _, _, _, h => congrArg (· ++ L) h
  | _ + 1, _, _, _, ⟨hL, m, hd, h⟩ => ⟨hL.append L, m ++ L, hd.append L, h.append L⟩

theorem DropsRow.length_eq {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {sz kb : Nat} {a : Int} {N : Nat} : ∀ {j : Nat} {i : Int} {pre post : List Allocation},
    DropsRow o prog gp fp vp n sz kb a N j i pre post → post.length = pre.length
  | 0, _, _, _, h => congrArg _ h
  | _ + 1, _, _, _, ⟨_, _, hd, h⟩ => h.length_eq.trans hd.length_eq

/-- The frame of the slice's glue at the head of its loop (block 6). -/
def sliceLoopFrame (ns : DropSlice.Names) (pt : Ty) (sz : Nat) (k : Nat) (x0 x1 a2 a3 a4 a5 a6 a7 a8 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := DropSlice.ptr_drop_in_place ns pt sz
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩),
      (⟨6⟩, ⟨a6, some (⟨k + 6⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨k + 7⟩, ())⟩), (⟨8⟩, ⟨a8, some (⟨k + 8⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- The locals of the slice's glue at the head of its loop: the pointer, the slice, its length, the counter. -/
def sliceLoopLocals (kb : Nat) (ab n i x0 x1 a2 a3 a4 a5 a6 a7 a8 : Int) (d7 d8 : Array (AbstractByte BasicProvenance)) :
    List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kb ab ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩,
   ⟨(ptrBytes kb ab ++ (u64Bytes n).toList).toArray, a2, 8, .Stack, true, ()⟩, ⟨u64Bytes n, a3, 8, .Stack, true, ()⟩,
   ⟨u64Bytes i, a4, 8, .Stack, true, ()⟩,
   ⟨#[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit], a5, 8, .Stack, true, ()⟩,
   ⟨#[.Uninit], a6, 1, .Stack, true, ()⟩, ⟨d7, a7, 8, .Stack, true, ()⟩, ⟨d8, a8, 1, .Stack, true, ()⟩]

theorem Bytes.size8 {d : Array (AbstractByte BasicProvenance)} (h : d.size = 8) :
    ∃ a b c d' e f g i, d = #[a, b, c, d', e, f, g, i] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [a, b, c, d', e, f, g, i], _ => exact ⟨a, b, c, d', e, f, g, i, rfl⟩

/-- **The loop**, by induction on the elements left. -/
theorem dropSlice_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropSlice.Names) (pt : Ty) (sz : Nat) (hb : DropSlice.Body prog ns pt sz)
    (hp : DropSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0)
    (kb : Nat) (ab : Int) (N : Nat) (n : Int) (hab : LocalAddr ab 8 N) (hN : n * sz ≤ N) (hN' : (N : Int) ≤ 9223372036854775807)
    (k r : Nat) (raddr x0 x1 a2 a3 a4 a5 a6 a7 a8 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (h2 : LocalAddr a2 8 16)
    (h3 : LocalAddr a3 8 8) (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 8 8) (h6 : LocalAddr a6 1 1)
    (h7 : LocalAddr a7 8 8) (h8 : LocalAddr a8 1 1)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (post : List Allocation) (hslot : RetSlot post r raddr 0 1) :
    ∀ (j : Nat) (i : Int) (pre junk : List Allocation) (d7 d8 : Array (AbstractByte BasicProvenance))
      (acc : List Access) (c : Nat),
      0 ≤ i → i + j = n → pre.length = k → d7.size = 8 → d8.size = 1 →
      (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      DropsRow o prog gp fp vp ns.ptr_drop_in_place_25 sz kb ab N j i pre post →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (sliceLoopLocals kb ab n i x0 x1 a2 a3 a4 a5 a6 a7 a8 d7 d8 ++ junk)) acc
          (sliceLoopFrame ns pt sz k x0 x1 a2 a3 a4 a5 a6 a7 a8 nb ub r raddr :: cf :: callers) out c) := by
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  minirust_open hb hp
  intro j
  induction j with
  | zero =>
    intro i pre junk d7 d8 acc c hi hij hk hd7 hd8 hj hrow
    obtain rfl : post = pre := hrow
    obtain rfl : i = n := by omega
    have e5 : i ≤ i * sz := by
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ sz by omega) hi
      omega
    subst hk
    obtain ⟨hrl, hR⟩ := hslot.elim0
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.size8 hd7
    obtain ⟨l8⟩ := d8
    obtain ⟨b8, rfl⟩ := List.length_eq_one_iff.mp hd8
    minirust_facts
    simp only [sliceLoopLocals, sliceLoopFrame, soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_of_getElem?_eq hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp
      try (rintro a (ha) <;> solve_by_elim)
      try solve_by_elim)
  | succ j ih =>
    intro i pre junk d7 d8 acc c hi hij hk hd7 hd8 hj hrow
    subst hk
    obtain ⟨hL, m, hd, hrow⟩ := hrow
    have hlen := hd.length_eq
    replace ih := ih (i + 1) m
    replace ih := fun junk d7 d8 acc c h1 h2 h3 => ih junk d7 d8 acc c (by omega) (by omega) hlen h1 h2 h3 hrow
    obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
    obtain ⟨dk, alk, kdk, hdk, hK⟩ := hL
    have e5 : n ≤ n * sz := by
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ sz by omega) (show 0 ≤ n by omega)
      omega
    have e6 : (sz : Int) * n = n * sz := Int.mul_comm ..
    have e7 : (0 : Int) ≤ i * sz := Int.mul_nonneg hi (by omega)
    have e8 : i * sz + sz ≤ n * sz := by
      have := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ n by omega) (show (0 : Int) ≤ sz by omega)
      rwa [Int.add_mul, Int.one_mul] at this
    have e9 : (ab + i * sz) % 8 = 0 := by
      have h2 : (sz : Int) % 8 = 0 := by omega
      rw [Int.add_emod, Int.mul_emod, show ab % 8 = 0 from hab.1, h2]; simp
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.size8 hd7
    obtain ⟨l8⟩ := d8
    obtain ⟨b8, rfl⟩ := List.length_eq_one_iff.mp hd8
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [sliceLoopLocals, sliceLoopFrame, soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    simp only [soloMachine, List.append_assoc, List.cons_append] at ⊢
    refine ih (junk ++ _) _ _ _ _ rfl rfl ?_
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hj a h
    · solve_by_elim

/-- **`drop_in_place::<[T]>`** on the `len` elements at the start of a `Vec`'s buffer, for a `T` that needs a drop: the
drops of the elements, one after the other. -/
theorem dropSlice (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropSlice.Names) (pt : Ty) (sz : Nat) (hb : DropSlice.Body prog ns pt sz)
    (hp : DropSlice.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0)
    (pre post : List Allocation) (p : Option (Nat × Int)) (cap len : Nat) (d : Bytes)
    (hB : VecBuf sz 8 pre cap p d) (hle : len ≤ cap)
    (hrow : ∀ kb ab, p = some (kb, ab) →
      DropsRow o prog gp fp vp ns.ptr_drop_in_place_25 sz kb ab d.length len 0 pre post)
    (hnone : p = none → post = pre) :
    DropsSliceTo o prog gp fp vp ns.ptr_drop_in_place (vecPtr 8 p) len pre post := by
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  minirust_open hb hp
  have hlen : post.length = pre.length := by
    rcases p with _ | ⟨kb, ab⟩
    · rw [hnone rfl]
    · exact (hrow kb ab rfl).length_eq
  refine ⟨⟨_, by constructor <;> assumption⟩, hlen, DropSlice.ptr_drop_in_place ns pt sz, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out hk hrl0 hslot hr hx0 hx1
  replace hB := hB.append L
  replace hrow := fun kb ab h => (hrow kb ab h).append L
  replace hnone := fun h => congrArg (· ++ L) (hnone h)
  have hslot' : RetSlot (post ++ L) r raddr 0 1 := by
    unfold RetSlot at hslot ⊢
    rw [List.getElem?_append_right (by omega)] at hslot ⊢
    rw [hlen]; exact hslot
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  have e2 : (sz : Int) * cap ≤ 9223372036854775807 := by exact_mod_cast hB.le
  have e3 : (d.length : Int) = sz * cap := by exact_mod_cast hB.length
  have e4 : (sz : Int) * len ≤ sz * cap := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by omega)
  have e5 : (len : Int) ≤ sz * len := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ len by omega)
    omega
  have e6 : (sz : Int) * len = len * sz := Int.mul_comm ..
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  minirust_facts
  simp only [callFrame1, soloMachine] at ⊢
  rcases p with _ | ⟨kb, ab⟩
  · obtain ⟨rfl, rfl⟩ := hB
    obtain rfl : len = 0 := by omega
    obtain rfl := hnone rfl
    obtain ⟨hrl, hR⟩ := hslot.elim0
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_run 40 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      rw [List.set_of_getElem?_eq hR]
      refine ⟨_, _, _, ?_, rfl⟩
      simp)
  · replace hrow := hrow kb ab rfl
    obtain ⟨hc0, hc1, hK, hab, hdl'⟩ := hB
    obtain ⟨hab1, hab2, hab3⟩ := id hab
    simp only [soloMachine, vecPtr, vecPtrAt, vecAddr, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at *
    minirust_facts
    minirust_steps_to_block 6 0
    exact dropSlice_loop o prog gp fp vp ns pt sz hb0 hp0 hpt0 hsz hsa kb ab d.length len hab (by omega) (by omega)
      _ r raddr _ _ _ _ _ _ _ _ _ hr hx0 hx1 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ cf callers nb ub out post hslot'
      len 0 pre [] _ _ _ _ (by omega) (by omega) rfl rfl rfl (by simp) hrow

end MiniRust.Library
