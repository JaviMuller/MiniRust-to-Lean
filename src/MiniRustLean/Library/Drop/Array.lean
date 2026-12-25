import MiniRustLean.Library.Drop.Owned

/-!
# `drop_in_place::<[T; N]>` for elements that need a drop

The loop that drops the elements of an array one by one (`glue_array`: the glue of an array is that of a struct with one field per
element, so `DropsV.struct` gives the drop of the values).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `drop_in_place::<[T; N]>`, without `drop_in_place::<T>`.
minirust_generic_library DropArray from "../rust/drop.json" fn 19 also 20, 22, 24 leaving 12

theorem DropsChain.frame {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {N kx : Nat} {a : Int}
    (L : List Allocation) : ∀ {gs : List (FnName × Nat)} {pre post : List Allocation},
    DropsChain o prog gp fp vp N kx a gs pre post → DropsChain o prog gp fp vp N kx a gs (pre ++ L) (post ++ L)
  | [], _, _, h => congrArg (· ++ L) h
  | _ :: _, _, _, ⟨hL, m, hd, h⟩ => ⟨hL.append L, m ++ L, hd.append L, h.frame L⟩

/-- The glue functions of the elements `i`, …, `i + j - 1` of an array, with their offsets behind `off`. -/
def elemGlues (g : FnName) (sz off i j : Nat) : List (FnName × Nat) := (List.range' i j).map fun q => (g, off + q * sz)

/-- The frame of the array's glue at the head of its loop (block 6). -/
def arrayLoopFrame (ns : DropArray.Names) (pt : Ty) (n sz : Nat) (k : Nat) (x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { dropFrame1 (DropArray.ptr_drop_in_place ns pt n (n * sz)) 7 k x0 x1 nb ub with
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 6⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨k + 7⟩, ())⟩), (⟨8⟩, ⟨a8, some (⟨k + 8⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 9⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨k + 10⟩, ())⟩)]
    next_block := ⟨6⟩ }

/-- The locals of the array's glue at the head of its loop: the pointer, the reference, the slice, its length, the counter. -/
def arrayLoopLocals (b1 b4 b5 bi : Array (AbstractByte BasicProvenance)) (x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Int) (d9 d10 : Array (AbstractByte BasicProvenance)) : List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨b1, x1, 8, .Stack, true, ()⟩,
   ⟨b1, a2, 8, .Stack, true, ()⟩, ⟨b1, a3, 8, .Stack, true, ()⟩,
   ⟨b4, a4, 8, .Stack, true, ()⟩, ⟨b5, a5, 8, .Stack, true, ()⟩,
   ⟨bi, a6, 8, .Stack, true, ()⟩,
   ⟨#[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit], a7, 8, .Stack, true, ()⟩,
   ⟨#[.Uninit], a8, 1, .Stack, true, ()⟩, ⟨d9, a9, 8, .Stack, true, ()⟩, ⟨d10, a10, 1, .Stack, true, ()⟩]

/-- **The loop**, by induction on the elements left. -/
theorem dropArray_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropArray.Names) (pt : Ty) (sz n : Nat) (hb : DropArray.Body prog ns pt n (n * sz))
    (hp : DropArray.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hn : n * sz ≤ I64_MAX)
    (kx : Nat) (ax : Int) (N off : Nat) (hax : BoxAddr ax N) (hoff : off % 8 = 0) (hle : off + n * sz ≤ N)
    (k : Nat) (x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Int)
    (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 8) (h2 : LocalAddr a2 8 8) (h3 : LocalAddr a3 8 8) (h4 : LocalAddr a4 8 16)
    (h5 : LocalAddr a5 8 8) (h6 : LocalAddr a6 8 8) (h7 : LocalAddr a7 8 8) (h8 : LocalAddr a8 1 1)
    (h9 : LocalAddr a9 8 8) (h10 : LocalAddr a10 1 1)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (post : List Allocation) :
    ∀ (j i : Nat) (pre junk : List Allocation) (d9 d10 : Array (AbstractByte BasicProvenance))
      (acc : List Access) (c : Nat),
      i + j = n → pre.length = k → d9.size = 8 → d10.size = 1 →
      (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      DropsChain o prog gp fp vp N kx ax (elemGlues ns.ptr_drop_in_place_12 sz off i j) pre post →
      ReachesF o (callers.length + 2) (CallExitZ prog gp fp vp post cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (arrayLoopLocals (ptrBytes kx (ax + off)).toArray (ptrBytes kx (ax + off) ++ (u64Bytes n).toList).toArray (u64Bytes n) (u64Bytes i) x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 d9 d10 ++ junk)) acc
          (arrayLoopFrame ns pt n sz k x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 nb ub :: cf :: callers) out c) := by
  have hmk := Ty.meta_kind_of_sized hpt
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  minirust_open hb hp
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have e5 : n ≤ n * sz := Nat.le_mul_of_pos_right n hsz
  intro j
  induction j with
  | zero =>
    intro i pre junk d9 d10 acc c hij hk hd9 hd10 hj hrow
    obtain rfl : post = pre := hrow
    obtain rfl : i = n := by omega
    subst hk
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.size8 hd9
    obtain ⟨l10⟩ := d10
    obtain ⟨b10, rfl⟩ := List.length_eq_one_iff.mp hd10
    minirust_facts
    simp only [arrayLoopLocals, arrayLoopFrame, dropFrame1, soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
    minirust_run 24 then (
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExitZ
      refine ⟨_, _, _, ?_, rfl⟩
      simp
      try (rintro a (ha) <;> solve_by_elim)
      try solve_by_elim)
  | succ j ih =>
    intro i pre junk d9 d10 acc c hij hk hd9 hd10 hj hrow
    subst hk
    rw [elemGlues, List.range'_succ, List.map_cons] at hrow
    obtain ⟨hL, m, hd, hrow⟩ := hrow
    have hlen := hd.length_eq
    replace ih := ih (i + 1) m
    replace ih := fun junk d9 d10 acc c h1 h2 h3 => ih junk d9 d10 acc c (by omega) hlen h1 h2 h3 hrow
    have ead : ax + ((off + i * sz : Nat) : Int) = ax + off + (i : Int) * sz := by push_cast; omega
    dsimp only at hd
    rw [ead] at hd
    obtain ⟨⟨p1, hp1⟩, hlen1, _, ls1, bl1, st1, rfl, hf1, hc1⟩ := hd
    obtain ⟨dk, alk, kdk, hdk, hK⟩ := hL
    have hcI : (n : Int) * sz = ((n * sz : Nat) : Int) := by push_cast; rfl
    have hcI' : (sz : Int) * n = ((n * sz : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
    have hiI : (i : Int) * sz = ((i * sz : Nat) : Int) := by push_cast; rfl
    have e8 : i * sz + sz ≤ n * sz := by
      have := Nat.mul_le_mul_right sz (show i + 1 ≤ n by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have e9 : (ax + off + (i : Int) * sz) % 8 = 0 := by
      have h2 : i * sz % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
      omega
    simp only [Nat.cast_add, Nat.cast_one] at ih
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.size8 hd9
    obtain ⟨l10⟩ := d10
    obtain ⟨b10, rfl⟩ := List.length_eq_one_iff.mp hd10
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [arrayLoopLocals, arrayLoopFrame, dropFrame1, soloMachine, ptrBytes, u64Bytes, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hc1 entering 2
    simp only [soloMachine, List.append_assoc, List.cons_append] at ⊢
    refine ih (junk ++ _) _ _ _ _ rfl rfl ?_
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hj a h
    · solve_by_elim

/-- The loop from its start, with the counter's bytes as the program wrote them. -/
theorem dropArray_loop0 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : DropArray.Names) (pt : Ty) (sz n : Nat) (hb : DropArray.Body prog ns pt n (n * sz))
    (hp : DropArray.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hn : n * sz ≤ I64_MAX)
    (kx : Nat) (ax : Int) (N off : Nat) (hax : BoxAddr ax N) (hoff : off % 8 = 0) (hle : off + n * sz ≤ N)
    (k : Nat) (x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Int)
    (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 8) (h2 : LocalAddr a2 8 8) (h3 : LocalAddr a3 8 8) (h4 : LocalAddr a4 8 16)
    (h5 : LocalAddr a5 8 8) (h6 : LocalAddr a6 8 8) (h7 : LocalAddr a7 8 8) (h8 : LocalAddr a8 1 1)
    (h9 : LocalAddr a9 8 8) (h10 : LocalAddr a10 1 1)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (post : List Allocation) :
    ∀ (b1 b4 b5 bi : Array (AbstractByte BasicProvenance)) (_ : b1 = (ptrBytes kx (ax + off)).toArray)
      (_ : b4 = (ptrBytes kx (ax + off) ++ (u64Bytes n).toList).toArray) (_ : b5 = u64Bytes n) (_ : bi = u64Bytes ((0 : Nat) : Int)) (pre : List Allocation) (d9 d10 : Array (AbstractByte BasicProvenance))
      (acc : List Access) (c : Nat),
      pre.length = k → d9.size = 8 → d10.size = 1 →
      DropsChain o prog gp fp vp N kx ax (elemGlues ns.ptr_drop_in_place_12 sz off 0 n) pre post →
      ReachesF o (callers.length + 2) (CallExitZ prog gp fp vp post cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (arrayLoopLocals b1 b4 b5 bi x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 d9 d10 ++ [])) acc
          (arrayLoopFrame ns pt n sz k x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 nb ub :: cf :: callers) out c) := by
  rintro b1 b4 b5 bi rfl rfl rfl rfl pre d9 d10 acc c hk hd9 hd10 hch
  exact dropArray_loop o prog gp fp vp ns pt sz n hb hp hpt hsz hsa hn kx ax N off hax hoff hle k x0 x1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hx0 hx1 h2 h3 h4 h5 h6 h7 h8 h9 h10 cf callers nb ub out post n 0 pre [] d9 d10 acc c (by omega) hk hd9 hd10 (fun a h => by cases h) hch

/-- **`drop_in_place::<[T; N]>`** for a `T` of `sz` bytes that needs a drop: the drops of the `n` elements, one after the other. -/
theorem glue_array {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {ns : DropArray.Names} {pt : Ty} {sz n : Nat} (hb : DropArray.Body prog ns pt n (n * sz))
    (hp : DropArray.Ptrs fp ns) (hpt : pt.layout T = .Sized sz 8) (hsz : 0 < sz) (hsa : sz % 8 = 0) (hn : n * sz ≤ I64_MAX) :
    GlueRuns o prog gp fp vp ns.ptr_drop_in_place (n * sz) (fun _ => True) (elemGlues ns.ptr_drop_in_place_12 sz 0 0 n) := by
  rintro kx ax kd d off pre post hK hax hoff hle - hch
  have hch : DropsChain o prog gp fp vp d.length kx ax (elemGlues ns.ptr_drop_in_place_12 sz off 0 n) pre post := by
    simpa [elemGlues, Function.comp_def] using hch
  have hb0 := hb
  have hp0 := hp
  have hpt0 := hpt
  minirust_open hb hp
  refine ⟨⟨_, by constructor <;> assumption⟩, hch.length_eq,
    DropArray.ptr_drop_in_place ns pt n (n * sz), _, _, _, rfl, by assumption, ?_⟩
  intro L k x0 x1 acc cf callers nb ub c out hk hx0 hx1
  replace hch := hch.frame L
  replace hK := getElem?_append_of_some (l₂ := L) hK
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  generalize hN : d.length = N at *
  have hmk := Ty.meta_kind_of_sized hpt
  simp only [T, x86_64] at hpt
  obtain ⟨hax0, hax1, hax2⟩ := id hax
  have e5 : n ≤ n * sz := Nat.le_mul_of_pos_right n hsz
  have e9 : (n * sz) % 8 = 0 := by rw [Nat.mul_mod, hsa]; simp
  have hcI : (n : Int) * sz = ((n * sz : Nat) : Int) := by push_cast; rfl
  have hcI' : (sz : Int) * n = ((n * sz : Nat) : Int) := by push_cast; exact Int.mul_comm _ _
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_block 6 0
  exact dropArray_loop0 o prog gp fp vp ns pt sz n hb0 hp0 hpt0 hsz hsa hn kx ax N off hax hoff hle
    _ _ _ _ _ _ _ _ _ _ _ _ hx0 hx1 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    cf callers nb ub out post _ _ _ _
    (by simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] <;> minirust_bytes_eq)
    (by simp only [ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] <;> minirust_bytes_eq)
    (by minirust_bytes_eq) (by minirust_bytes_eq) pre _ _ _ _ rfl rfl rfl hch

end MiniRust.Library
