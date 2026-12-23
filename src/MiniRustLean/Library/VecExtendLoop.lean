import MiniRustLean.Library.VecReserve
import MiniRustLean.Library.RangeNext
import MiniRustLean.Proof.RefCall
import MiniRustLean.Proof.IntVar
import MiniRustLean.Proof.CallMem

/-!
# The loop of `Vec::<T>::extend_with`, for every element type

`for _ in 1..n { ptr::write(ptr, value.clone()); .. }` over the uninitialised rest of the buffer. `T`'s own `clone` is an
argument (`RefCallTo`), so the loop holds for every element type whose `clone` returns the bytes it reads.
`EWInv` is the invariant, `EWEnd` the state after the last iteration.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

-- `Vec::<T>::extend_with(&mut self, n, value)`, without `<T as Clone>::clone`.
minirust_generic_library ExtendWith from "rust/vec2.json" fn 76 also 80, 84, 88
  uses VecReserve, VecAsMutPtr, VecLen, PtrWrite, RangeNext leaving 155


/-- The buffer `d` with `j` copies of the element `pl` written behind its first `a` bytes. -/
def fillBytes (d pl : Bytes) (a j : Nat) : Bytes :=
  d.take a ++ (List.replicate j pl).flatten ++ d.drop (a + j * pl.length)

theorem fillBytes_length {d pl : Bytes} {a j : Nat} (h : a + j * pl.length ≤ d.length) :
    (fillBytes d pl a j).length = d.length := by
  simp only [fillBytes, List.length_append, List.length_take, List.length_drop, List.length_flatten, List.map_replicate,
    List.sum_replicate_nat]
  omega

theorem fillBytes_zero (d pl : Bytes) (a : Nat) : fillBytes d pl a 0 = d := by simp [fillBytes]

/-- One more copy, written as `ptr::write` leaves the buffer. -/
theorem fillBytes_succ {d pl : Bytes} {a j : Nat} (h : a + j * pl.length + pl.length ≤ d.length) :
    (fillBytes d pl a j).take (a + j * pl.length) ++
      (pl ++ (fillBytes d pl a j).drop (a + j * pl.length + pl.length)) = fillBytes d pl a (j + 1) := by
  have h1 : (d.take a ++ (List.replicate j pl).flatten).length = a + j * pl.length := by
    simp only [List.length_append, List.length_take, List.length_flatten, List.map_replicate, List.sum_replicate_nat]
    omega
  have h2 : (j + 1) * pl.length = j * pl.length + pl.length := by rw [Nat.add_mul, Nat.one_mul]
  unfold fillBytes
  rw [List.take_left' h1, ← List.drop_drop, List.drop_left' h1, List.drop_drop, h2, ← Nat.add_assoc,
    List.replicate_succ', List.flatten_append]
  simp

/-- `extend_with`'s frame at its loop head (block 7, statement 0): locals 0 to 3 (the return place, `self`, `n`,
`value`) and 20, 25, 26, 42 at `k` to `k + 7`; locals 7 (`ptr`), 12 (the `SetLenOnDrop`), 15, 16 and 19 (the range) at
`i7` to `i19`. -/
def extendWithLoopFrame (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := ExtendWith.Vec_extend_with ns sz al pt sz al M
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨20⟩, ⟨a20, some (⟨k + 4⟩, ())⟩), (⟨25⟩, ⟨a25, some (⟨k + 5⟩, ())⟩),
      (⟨26⟩, ⟨a26, some (⟨k + 6⟩, ())⟩), (⟨42⟩, ⟨a42, some (⟨k + 7⟩, ())⟩),
      (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨12⟩, ⟨a12, some (⟨i12⟩, ())⟩),
      (⟨15⟩, ⟨a15, some (⟨i15⟩, ())⟩), (⟨16⟩, ⟨a16, some (⟨i16⟩, ())⟩),
      (⟨19⟩, ⟨a19, some (⟨i19⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨7⟩
    next_stmt := 0
    extra := () }

/-- The five slots the loop changes, in the order the executor writes them. -/
def ewUpd (E : List Allocation) (kb i7 i12 i19 k5 : Nat) (B P S R D : Allocation) :
    List Allocation :=
  ((((E.set kb B).set i7 P).set i12 S).set i19 R).set k5 D

/-- The ten writes of an iteration, as the executor leaves them, are `ewUpd` of the last five. -/
theorem ewUpd_step (E : List Allocation) (kb i7 i12 i19 k5 : Nat)
    (h1 : kb ≠ i7) (h2 : kb ≠ i12) (h3 : kb ≠ i19) (h4 : kb ≠ k5) (h5 : i7 ≠ i12) (h6 : i7 ≠ i19)
    (h7 : i7 ≠ k5) (h8 : i12 ≠ i19) (h9 : i12 ≠ k5) (h10 : i19 ≠ k5)
    (B P S R D R' D' B' P' S' : Allocation) :
    (((((((((E.set kb B).set i7 P).set i12 S).set i19 R).set k5 D).set i19 R').set k5 D').set kb
      B').set i7 P').set i12 S' = ewUpd E kb i7 i12 i19 k5 B' P' S' R' D' := by
  apply List.ext_getElem?
  intro i
  simp only [ewUpd, List.getElem?_set]
  by_cases a1 : kb = i <;> by_cases a2 : i7 = i <;> by_cases a3 : i12 = i <;>
    by_cases a4 : i19 = i <;> by_cases a5 : k5 = i <;> simp_all

/-- The five slots after `j` writes. `d`: the buffer before the loop; `len`: the length of the `Vec`. -/
def ewMem (pl : Bytes) (sz al len n : Nat) (E : List Allocation) (k i7 i12 i19 : Nat) (a7 a12 a19 a25 : Int)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes) (j : Nat) (D : Array (AbstractByte BasicProvenance)) :
    List Allocation :=
  ewUpd E kb i7 i12 i19 (k + 5)
    ⟨(fillBytes d pl (sz * len) j).toArray, ab, al, .Heap, true, ()⟩
    ⟨(ptrBytes kb (ab + ((sz * len + j * sz : Nat) : Int))).toArray, a7, 8, .Stack, true, ()⟩
    ⟨(ptrBytes kx hx).toArray ++ u64Bytes ((len + j : Nat) : Int), a12, 8, .Stack, true, ()⟩
    ⟨u64Bytes ((j + 1 : Nat) : Int) ++ u64Bytes n, a19, 8, .Stack, true, ()⟩
    ⟨D, a25, 8, .Stack, true, ()⟩

/-- The loop state at its head (block 7, statement 0) after `j` writes. `hx`: the address of the `Vec`'s length. -/
def EWInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int)
    (pl : Bytes) (len n : Nat) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes) (j : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (Tl : List Allocation) (acc : List Access) (c : Nat) (d0 d1 d2 d3 d4 d5 d6 d7 : AbstractByte BasicProvenance),
    (j ≤ n - 1) ∧ (∀ a ∈ Tl, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog gp fp vp
      (ewMem pl sz al len n E k i7 i12 i19 a7 a12 a19 a25 kx hx kb ab d j #[d0, d1, d2, d3, d4, d5, d6, d7] ++ Tl)
      acc (extendWithLoopFrame ns pt sz al M k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 nb ub r raddr :: cf :: callers) out c

/-- The loop's exit at block 11, statement 4 (after `Range::next` returned `None`, the iteration's temporaries dead). -/
def EWEnd (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int)
    (pl : Bytes) (len n : Nat) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes) (j : Nat)
    (m : Machine BasicMemory) : Prop :=
  ∃ (Tl : List Allocation) (acc : List Access) (c : Nat) (d0 d1 d2 d3 d4 d5 d6 d7 : AbstractByte BasicProvenance),
    (∀ a ∈ Tl, a.live = false ∧ a.kind = .Stack) ∧
    m = soloMachine prog gp fp vp
      (ewMem pl sz al len n E k i7 i12 i19 a7 a12 a19 a25 kx hx kb ab d j #[d0, d1, d2, d3, d4, d5, d6, d7] ++ Tl)
      acc ({ extendWithLoopFrame ns pt sz al M k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 nb ub r raddr with
        next_block := ⟨11⟩, next_stmt := 4 } :: cf :: callers) out c


/-- `Range::next`'s side conditions: the range's slot through the loop's `set`s. -/
local macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      simp (disch := first | omega | (simp only [List.length_set, List.length_append]; omega)) only
        [List.getElem?_append_left, List.getElem?_set_self, List.getElem?_set_ne]
      try rfl))


-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- One iteration of the loop (`j + 1 < n`): `Range::next` returns `Some`, a clone of `value` is written at `ptr`, `ptr`
and the length advance; back at the head after `j + 1` writes. -/
theorem extendWith_loop_step (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807) (hln : len + n < 9223372036854775808)
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 al sz) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : LocalAddr ab al d.length) (hhx : LocalAddr hx 8 8)
    (hd1 : k + 3 ≠ kb) (hd2' : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (j : Nat) (hj : j + 1 < n) (m : Machine BasicMemory)
    (hm : EWInv prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d j m) :
    Reaches o (fun m' => ∃ j', EWInv prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d j' m' ∧
        n - j' < n - j)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨Tl, acc, c, d0, d1, d2, d3, d4, d5, d6, d7, -, hTl, rfl⟩ := hm
  minirust_open hb hp
  subst hl
  have hjs : j * pl.length + pl.length ≤ n * pl.length := by
    have := Nat.mul_le_mul_right pl.length (show j + 1 ≤ n by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hoa : (pl.length * len + j * pl.length) % al = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod j, hsa]; simp
  have hfl : (fillBytes d pl (pl.length * len) j).length = d.length := fillBytes_length (by omega)
  have hfs := fillBytes_succ (d := d) (pl := pl) (a := pl.length * len) (j := j) (by omega)
  have hof2 : pl.length * len + (j + 1) * pl.length = pl.length * len + j * pl.length + pl.length := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hfc, hcc⟩ := hcl.whole
  have hT0 := hT
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  simp only [FnIn, FnAt, Map.get?] at hpc hfc
  simp only [ewMem] at ⊢
  generalize hBd : fillBytes d pl (pl.length * len) j = bj at *
  generalize hof : pl.length * len + j * pl.length = off at *
  have hel : (ab + (off : Int)) % al = 0 := by
    have h : ((off : Nat) : Int) % al = 0 := by exact_mod_cast hoa
    rw [Int.add_emod, hab.1, h]; simp
  minirust_facts
  simp only [soloMachine, extendWithLoopFrame, ewUpd, ptrBytes] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call' (rangeNext_some o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext ((j + 1 : Nat) : Int) n (by omega) (by omega)
    (by omega)) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
  minirust_steps_to_top [MiniRust.refFn]
  minirust_call2 hcc entering 2
  simp only [soloMachine, ptrBytes, u64Bytes] at ⊢
  minirust_steps_to [PtrWrite.ptr_write]
  minirust_call2 (ptrWrite_summary o prog gp fp vp ns.PtrWrite pt h_PtrWrite p_PtrWrite pl.length al hpt0 hsz hsz2 hal v pl rfl off) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, hfs] at ⊢
  have hfl' : (fillBytes d pl (pl.length * len) (j + 1)).length = d.length := by rw [← hfs]; simp; omega
  generalize hBd' : fillBytes d pl (pl.length * len) (j + 1) = bj' at *
  minirust_steps_to_block 7 0
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨j + 1, ?_, by omega⟩
  iterate 11 apply Exists.intro
  refine ⟨by omega, ?hT, ?eq⟩
  case eq =>
    unfold ewMem
    rw [ewUpd_step E kb i7 i12 i19 (k + 5) hd5 hd6 hd7 (Ne.symm he1) hd8 hd9 (Ne.symm he2) hd10
      (Ne.symm he3) (Ne.symm he4), hBd', hof2,
      show ab + ((off + pl.length : Nat) : Int) = ab + off + pl.length by push_cast; omega,
      show ((len + (j + 1) : Nat) : Int) = ((len + j : Nat) : Int) + 1 by push_cast; omega,
      show ((j + 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 by push_cast; omega]
    rfl
  case hT => minirust_junk_parts

-- The executor takes the hypotheses from the context.
set_option linter.unusedVariables false in
/-- The loop's last call (`n ≤ j + 1`): `Range::next` returns `None`; the loop exits to block 11. -/
theorem extendWith_loop_exit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807) (hln : len + n < 9223372036854775808)
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 al sz) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : LocalAddr ab al d.length) (hhx : LocalAddr hx 8 8)
    (hd1 : k + 3 ≠ kb) (hd2' : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (j : Nat) (hj : n ≤ j + 1) (m : Machine BasicMemory)
    (hm : EWInv prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d j m) :
    Reaches o (EWEnd prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d j)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  obtain ⟨Tl, acc, c, d0, d1, d2, d3, d4, d5, d6, d7, hjn, hTl, rfl⟩ := hm
  minirust_open hb hp
  minirust_facts
  simp only [ewMem] at ⊢
  generalize hBd : fillBytes d pl (sz * len) j = bj at *
  minirust_int_var P hP : (ab + ((sz * len + j * sz : Nat) : Int))
  minirust_int_var L hL : ((len + j : Nat) : Int)
  minirust_int_var J hJ : ((j + 1 : Nat) : Int)
  minirust_int_var N hN : (n : Int)
  have hvP := hP (); have hvL := hL (); have hvJ := hJ (); have hvN := hN ()
  have hjs : j * sz ≤ n * sz := Nat.mul_le_mul_right _ (by omega)
  have ha2 := hab.2.1
  have ha3 := hab.2.2
  have hP0 : 0 < P := by omega
  have hP1 : P < 18446744073709551616 := by omega
  have hL0 : 0 ≤ L := by omega
  have hL1 : L < 9223372036854775808 := by omega
  have hJ1 : J < 18446744073709551616 := by omega
  have hN0 : 0 ≤ N := by omega
  have hNJ : N ≤ J := by omega
  clear hvP hvL hvJ hvN
  simp only [soloMachine, extendWithLoopFrame, ewUpd, ptrBytes] at ⊢
  minirust_steps_to [RangeNext.range_next]
  minirust_call' (rangeNext_none o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext J N hJ1 hN0
    (by omega) (kd := .Stack)) entering 2
  simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append,
    Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_steps_to_block 11 4
  refine Reaches.here (M := BasicMemory) ?_
  iterate 11 apply Exists.intro
  constructor
  swap
  · simp only [ewMem, ewUpd, hBd, ← (hP ()), ← (hL ()), ← (hJ ()), ← (hN ()), List.append_assoc]; rfl
  · minirust_junk_parts

/-- The whole loop: `n - 1` writes. -/
theorem extendWith_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendWith.Names) (pt : Ty) (sz al : Nat) (M : Int) (hb : ExtendWith.Body prog ns sz al pt sz al M)
    (hp : ExtendWith.Ptrs fp ns)
    (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807) (hal : ElemAlign al) (hpt : pt.layout T = .Sized sz al)
    (hsa : sz % al = 0) (v : Val BasicMemory) (pl : Bytes) (hl : pl.length = sz) (hT : TypedBytes pt v pl)
    (hcl : RefCallTo o prog gp fp vp ns.impls_clone sz al pt sz al pl pl)
    (len n : Nat) (E : List Allocation) (k : Nat) (x0 x1 x2 x3 a20 a25 a26 a42 : Int)
    (i7 i12 i15 i16 i19 : Nat) (a7 a12 a15 a16 a19 : Int)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (kx : Nat) (hx : Int) (kb : Nat) (ab : Int) (d : Bytes)
    (hd : sz * len + n * sz ≤ d.length) (hd2 : d.length ≤ 9223372036854775807) (hln : len + n < 9223372036854775808)
    (hk3 : k + 3 < E.length) (h7 : i7 < E.length) (h12 : i12 < E.length) (h19 : i19 < E.length)
    (hkb : kb < E.length) (hk5 : k + 5 < E.length)
    (hV : E[k + 3]? = some ⟨pl.toArray, x3, al, .Stack, true, ()⟩)
    (h20 : E[k + 4]? = some ⟨#[], a20, 1, .Stack, true, ()⟩)
    (hx3 : LocalAddr x3 al sz) (ha7 : LocalAddr a7 8 8) (ha12 : LocalAddr a12 8 16)
    (ha19 : LocalAddr a19 8 16) (ha25 : LocalAddr a25 8 8) (hab : LocalAddr ab al d.length) (hhx : LocalAddr hx 8 8)
    (hd1 : k + 3 ≠ kb) (hd2' : k + 3 ≠ i7) (hd3 : k + 3 ≠ i12) (hd4 : k + 3 ≠ i19)
    (hd5 : kb ≠ i7) (hd6 : kb ≠ i12) (hd7 : kb ≠ i19) (hd8 : i7 ≠ i12) (hd9 : i7 ≠ i19)
    (hd10 : i12 ≠ i19) (he1 : k + 5 ≠ kb) (he2 : k + 5 ≠ i7) (he3 : k + 5 ≠ i12)
    (he4 : k + 5 ≠ i19) (he5 : k + 4 ≠ kb) (he6 : k + 4 ≠ i7) (he7 : k + 4 ≠ i12) (he8 : k + 4 ≠ i19)
    (m : Machine BasicMemory) (hm : EWInv prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d 0 m) :
    ReachesF o (callers.length + 2) (EWEnd prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d (n - 1))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m := by
  refine Reaches.cycleEx (EWInv prog gp fp vp ns pt sz al M pl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d) (fun j => n - j) ?_ (by minirust_inv_depth EWInv) 0 _ hm
  intro j m hm
  by_cases hj : j + 1 < n
  · exact (extendWith_loop_step o prog gp fp vp ns pt sz al M hb hp hsz hsz2 hal hpt hsa v pl hl hT hcl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d hd hd2 hln hk3 h7 h12 h19 hkb hk5 hV h20 hx3 ha7 ha12 ha19 ha25 hab hhx hd1 hd2' hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 he1 he2 he3 he4 he5 he6 he7 he8 j hj m hm).mono
      (fun _ h => .inl h) (fun _ _ h => h)
  · have hjn : j = n - 1 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hm; omega
    subst hjn
    exact (extendWith_loop_exit o prog gp fp vp ns pt sz al M hb hp hsz hsz2 hal hpt hsa v pl hl hT hcl len n E k x0 x1 x2 x3 a20 a25 a26 a42 i7 i12 i15 i16 i19 a7 a12 a15 a16 a19 cf callers nb ub r raddr out kx hx kb ab d hd hd2 hln hk3 h7 h12 h19 hkb hk5 hV h20 hx3 ha7 ha12 ha19 ha25 hab hhx hd1 hd2' hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 he1 he2 he3 he4 he5 he6 he7 he8 (n - 1) (by omega) m hm).mono
      (fun _ h => .inr h) (fun _ _ h => h)

end MiniRust.Library
