import MiniRustLean.Library.BundlesIter
import MiniRustLean.Library.SliceIterNext
import MiniRustLean.Library.IntOps2
import MiniRustLean.Library.MapFoldCall
import MiniRustLean.Library.SliceSplitFirst

/-!
# The loop of `slice::Iter::position`, for every element type and every closure

`it.position(p)` calls `p` on the pointers to the elements in order until it returns `true`, and gives the index of that element, counted
from the iterator's first; `None` if `p` returned `false` for all. The iterator is left behind the last element looked at. What the calls
do is a hypothesis (`PosRow`): each may change the closure's environment and the memory that lies before the iterator's allocation.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

-- `<slice::Iter<T> as Iterator>::position::<F>(&mut self, p)`.
minirust_generic_library SlicePosition from "rust/position.json" fn 5 also 8, 10, 12 uses SliceIterNext leaving 17

/-- `bool`. -/
abbrev boolV : VTy := ⟨.Bool, 1, 1⟩

/-- The byte of a `bool`. -/
def boolBytes (b : Bool) : Bytes := [.Init (if b then 1 else 0) none]

/-- **The calls of `position`'s closure** `n` on the items `g i`, `g (i + 1)`, …, `j` of them left: each returns `false`, up to the one that
returns `true` (`res` is its number) or to the last (`res = none`); `post` is the memory behind the last call. `I` holds in the memory
before every call (what the iterator itself reads: the slice). -/
def PosRow (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (I : List Allocation → Prop) (n : FnName) (es ea : Nat) (X : VTy) (g : Nat → Bytes)
    (res : Option Nat) (post : List Allocation) : Nat → Nat → Bytes → List Allocation → Prop
  | 0, _, _, pre => res = none ∧ pre = post
  | j + 1, i, eb, pre => I pre ∧ ∃ (b : Bool) (e1 : Bytes) (m : List Allocation),
      ClosureTo o prog gp fp vp n es ea X boolV eb (g i) pre (boolBytes b) e1 m ∧
      (b = true ∧ res = some i ∧ m = post ∨ b = false ∧ PosRow o prog gp fp vp I n es ea X g res post j (i + 1) e1 m)

theorem PosRow.length_eq {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {I : List Allocation → Prop} {n : FnName} {es ea : Nat} {X : VTy} {g : Nat → Bytes}
    {res : Option Nat} {post : List Allocation} :
    ∀ {j i : Nat} {eb : Bytes} {pre : List Allocation}, PosRow o prog gp fp vp I n es ea X g res post j i eb pre → post.length = pre.length
  | 0, _, _, _, h => by rw [h.2]
  | _ + 1, _, _, _, ⟨_, _, _, _, hc, .inl h⟩ => by rw [← h.2.2]; exact hc.1
  | _ + 1, _, _, _, ⟨_, _, _, _, hc, .inr h⟩ => h.2.length_eq.trans hc.1

/-- The allocation of the iterator over the elements `i`, …, `n - 1` of the slice at `(ks, a)`. -/
def posIter (sz ks : Nat) (a : Int) (n : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (i : Nat) : Allocation :=
  ⟨(dl ++ (ptrBytes ks (a + sz * i) ++ ptrBytes ks (a + sz * n)) ++ dr).toArray, ax, 8, kd, true, ()⟩

/-- `position`'s frame at the head of its loop (block 6); `J0`: how many allocations of its temporaries lie before the index. -/
def posFrame (f : Function) (k J0 : Nat) (x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨13⟩, ⟨a13, some (⟨k + 3⟩, ())⟩),
      (⟨16⟩, ⟨a16, some (⟨k + 4⟩, ())⟩), (⟨23⟩, ⟨a23, some (⟨k + 5⟩, ())⟩), (⟨29⟩, ⟨a29, some (⟨k + 6⟩, ())⟩), (⟨31⟩, ⟨a31, some (⟨k + 7⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨k + 8⟩, ())⟩), (⟨11⟩, ⟨a11, some (⟨k + (J0 + 9)⟩, ())⟩), (⟨12⟩, ⟨a12, some (⟨k + (J0 + 1 + 9)⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨6⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the pointer to the iterator, the closure's environment `eb`, the length `n`, the index `i`. -/
def posLocals (itp eb : Bytes) (ea : Nat) (n i : Int) (d16 : Array (AbstractByte BasicProvenance)) (J0 : List Allocation)
    (x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 : Int) (junk : List Allocation) : List Allocation :=
  ⟨(List.replicate 16 .Uninit).toArray, x0, 8, .Stack, true, ()⟩ :: ⟨itp.toArray, x1, 8, .Stack, true, ()⟩ :: ⟨eb.toArray, x2, ea, .Stack, true, ()⟩ ::
   ⟨#[], a13, 1, .Stack, true, ()⟩ :: ⟨d16, a16, 8, .Stack, true, ()⟩ :: ⟨#[], a23, 1, .Stack, true, ()⟩ :: ⟨#[], a29, 1, .Stack, true, ()⟩ ::
   ⟨#[], a31, 1, .Stack, true, ()⟩ :: ⟨u64Bytes n, a3, 8, .Stack, true, ()⟩ ::
   (J0 ++ (⟨u64Bytes i, a11, 8, .Stack, true, ()⟩ :: ⟨#[], a12, 1, .Stack, true, ()⟩ :: junk))

/-- **The loop of `position`**, by induction on the elements left. -/
theorem slicePosition_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0)
    (n : Nat) (ks : Nat) (a : Int) (res : Option Nat) (post L : List Allocation) (jx : Nat) (hjx : jx < L.length)
    (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 16 + dr.length))
    (J0 : List Allocation) (hJ0 : ∀ a ∈ J0, a.live = false ∧ a.kind = .Stack)
    (k r : Nat) (raddr x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 : Int)
    (hr : LocalAddr raddr 8 16) (hx0 : LocalAddr x0 8 16) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 ea es) (h13 : LocalAddr a13 1 0)
    (h16 : LocalAddr a16 8 8) (h23 : LocalAddr a23 1 0) (h29 : LocalAddr a29 1 0) (h31 : LocalAddr a31 1 0) (h3 : LocalAddr a3 8 8)
    (h11 : LocalAddr a11 8 8) (h12 : LocalAddr a12 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot (post ++ L) r raddr 16 8) (hrl : post.length ≤ r) (hrx : post.length + jx ≠ r) :
    ∀ (j i : Nat) (eb : Bytes) (P junk : List Allocation) (d16 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      i + j = n → (P ++ L).length = k → eb.length = es → d16.size = 8 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      PosRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.main__closure_0_ es ea ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res post j i eb P →
      (n : Int) < 9223372036854775808 → 0 < a + sz * n → a + sz * n < 18446744073709551616 →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp (post ++ L.set jx (posIter sz ks a n ax kd dl dr (res.elim n (· + 1)))) r raddr 8
          (optU64Bytes (Option.map (fun (i : Nat) => (i : Int)) res)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ L.set jx (posIter sz ks a n ax kd dl dr i) ++
            posLocals (ptrBytes (post.length + jx) (ax + dl.length)) eb ea n i d16 J0 x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 junk) acc
          (posFrame (SlicePosition.Iter_position ns es ea pt sz al fl sz) k J0.length x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12
            nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  have hpt0 := hpt
  simp only [T, x86_64] at hpt
  intro j
  induction j with
  | zero =>
    intro i eb P junk d16 acc c hij hk heb hd16 hj hrow hn hn0 hn1
    obtain ⟨rfl, rfl⟩ := hrow
    obtain rfl : i = n := by omega
    simp only [Option.elim_none, Option.map_none]
    have hX : (P ++ L.set jx (posIter sz ks a i ax kd dl dr i))[P.length + jx]? = some (posIter sz ks a i ax kd dl dr i) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_set_self hjx]
    replace hslot : RetSlot (P ++ L.set jx (posIter sz ks a i ax kd dl dr i)) r raddr 16 8 := by
      unfold RetSlot at hslot ⊢
      rw [List.getElem?_append_right hrl] at hslot ⊢
      rwa [List.getElem?_set_ne (by omega)]
    replace hk : (P ++ L.set jx (posIter sz ks a i ax kd dl dr i)).length = k := by simpa using hk
    generalize P ++ L.set jx (posIter sz ks a i ax kd dl dr i) = A at *
    generalize P.length + jx = kx at *
    subst hk
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd16
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hrl', hR⟩ := hslot.elim16
    have hea0 := hea.pos
    subst heb
    have hkxl : kx < A.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [posIter] at hX
    have hN := sliceIterNext_none o prog gp fp vp ns.SliceIterNext pt sz al h_SliceIterNext p_SliceIterNext hpt0 hsz hsa hal
    try simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [posLocals, posFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
      Array.replicate, List.replicate_succ, List.replicate_zero, List.append_assoc] at ⊢
    minirust_steps_to_top [SliceIterNext.Iter_next]
    minirust_call' (hN _ _ _ _ _ _ _ _ _ _ _ _ _ kx ax kd dl dr (some (ks, a + sz * i))) entering 2
    simp only [soloMachine, optPtrBytes_none, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
      Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_run 24 then minirust_exit
  | succ j ih =>
    intro i eb P junk d16 acc c hij hk heb hd16 hj hrow hn hn0 hn1
    have hlp := hrow.length_eq
    obtain ⟨hI, b, e1, m, hc, hrow⟩ := hrow
    have hl1 := hc.1
    have he1 := hc.2.1
    have hX : (P ++ L.set jx (posIter sz ks a n ax kd dl dr i))[P.length + jx]? = some (posIter sz ks a n ax kd dl dr i) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_set_self hjx]
    have hset : (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).set (P.length + jx) (posIter sz ks a n ax kd dl dr (i + 1)) =
        P ++ L.set jx (posIter sz ks a n ax kd dl dr (i + 1)) := by
      rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, List.set_set]
    have hsl : ∀ (Q : List Allocation) (y : Allocation), Q.length = P.length → RetSlot (Q ++ L.set jx y) r raddr 16 8 := by
      intro Q y hQ
      unfold RetSlot at hslot ⊢
      rw [List.getElem?_append_right (by omega)] at hslot ⊢
      rwa [List.getElem?_set_ne (by omega), hQ, ← hlp]
    have hks : ks < P.length := by
      obtain ⟨_, _, _, _, _, _, h, _⟩ := hI
      exact (List.getElem?_eq_some_iff.mp h).1
    have hS := (hI.append (L.set jx (posIter sz ks a n ax kd dl dr i))).part hsa i (j + 1) (by omega)
    have hS1 := (hI.append (L.set jx (posIter sz ks a n ax kd dl dr (i + 1)))).part hsa i (j + 1) (by omega)
    have hC := (hc.append (L.set jx (posIter sz ks a n ax kd dl dr (i + 1)))).call
    have hlA : (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).length = k := by simpa using hk
    have hlA1 : (P ++ L.set jx (posIter sz ks a n ax kd dl dr (i + 1))).length = (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).length := by simp
    have hlA2 : (m ++ L.set jx (posIter sz ks a n ax kd dl dr (i + 1))).length = (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).length := by simp [hl1]
    have hsA := hsl P (posIter sz ks a n ax kd dl dr i) rfl
    have hsA1 := hsl P (posIter sz ks a n ax kd dl dr (i + 1)) rfl
    have hsA2 := hsl m (posIter sz ks a n ax kd dl dr (i + 1)) hl1
    have hrP : P.length ≤ r := by omega
    have hkx : ks ≠ P.length + jx := by omega
    have hkxl : P.length + jx < (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).length := by simp; omega
    have hksl : ks < (P ++ L.set jx (posIter sz ks a n ax kd dl dr i)).length := by simp; omega
    have hkP : P.length ≤ k := by simp at hk; omega
    replace ih := ih (i + 1) e1 m
    have hlm : (m ++ L).length = k := by simp only [List.length_append] at hk ⊢; omega
    replace ih := fun junk d16 acc c h2 h3 h4 => ih junk d16 acc c (by omega) hlm (he1.trans heb) h2 h3 h4 hn hn0 hn1
    clear hlm
    rw [hlp] at *
    clear hslot hrl hk hc hI hsl
    generalize P ++ L.set jx (posIter sz ks a n ax kd dl dr i) = A at *
    generalize P ++ L.set jx (posIter sz ks a n ax kd dl dr (i + 1)) = A1 at *
    obtain ⟨A2, hA2⟩ : ∃ A2, A2 = m ++ L.set jx (posIter sz ks a n ax kd dl dr (i + 1)) := ⟨_, rfl⟩
    rw [← hA2] at hC hsA2 hlA2 ih
    have hA2' : Unit → _ := fun _ => hA2
    clear hA2
    generalize P.length + jx = kx at *
    subst hlA
    have hi1 : a + (sz : Int) * ((i + 1 : Nat) : Int) = a + sz * i + sz := by push_cast; rw [Int.mul_add, Int.mul_one]; omega
    have hi2 : a + (sz : Int) * (n : Int) = a + sz * i + sz * ((j : Int) + 1) := by
      rw [show (n : Int) = i + (j + 1) by omega, Int.mul_add]; omega
    have hN := sliceIterNext_some o prog gp fp vp ns.SliceIterNext pt sz al h_SliceIterNext p_SliceIterNext hpt0 hsz hsa hal
    simp only [posIter, hi1, hi2] at hX hset
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd16
    have hea0 := hea.pos
    subst heb
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hC
    dsimp only [boolV] at hC hpc hnc
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [posLocals, posFrame, soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
      Array.replicate, List.replicate_succ, List.replicate_zero, List.append_assoc] at ⊢
    minirust_steps_to_top [SliceIterNext.Iter_next]
    minirust_call' (hN _ _ _ _ _ _ _ _ _ _ _ _ _ kx ax kd dl dr ks (a + sz * i) j) entering 2
    rw [List.set_append_left _ _ hkxl, hset] at ⊢
    clear hN hset hX hS hsA
    obtain ⟨sa, als, kks, sl, S, sr, hS, hSl0, hae, hsal, has, hszn⟩ := hS1
    have hSl : (sz : Int) ≤ S.length := by
      have h := Nat.mul_le_mul_left sz (show 1 ≤ j + 1 by omega)
      rw [Nat.mul_one, ← hSl0] at h; exact_mod_cast h
    have hszn' : (sz : Int) < 9223372036854775808 := by
      have h := Nat.mul_le_mul_left sz (show 1 ≤ j + 1 by omega)
      omega
    obtain ⟨has0, has1, has2⟩ := has
    try dsimp only at hC
    clear hi1 hi2 hSl0 hszn
    have hins : (i : Int) < n := by omega
    minirust_facts
    simp only [soloMachine, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append, ← hlA1] at ⊢
    minirust_steps_to_top [MiniRust.fn2]
    minirust_call2 hC entering 3
    clear hC
    have hA2 := hA2' ()
    have h12 : A1.length = A2.length := hlA1.trans hlA2.symm
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hrow⟩
    · simp only [Option.elim_some, Option.map_some]
      rw [← hA2] at ⊢
      clear hA2 hA2' ih
      simp only [soloMachine, boolBytes, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
        ite_true, h12] at ⊢
      clear h12
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hrl', hR⟩ := hsA2.elim16
      minirust_run 24 then minirust_exit
    · clear hA2 hA2'
      have hrows : Unit → _ := fun _ => hrow
      clear hrow
      simp only [soloMachine, boolBytes, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
        Bool.false_eq_true, ite_false, h12] at ⊢
      clear h12
      minirust_steps_to_block 6 0
      simp only [posLocals, posFrame, u64Bytes, ptrBytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append,
        Array.replicate, List.replicate_succ, List.replicate_zero, Int.natCast_add, Int.cast_ofNat_Int, ← hlA2] at ih
      refine ih (junk ++ _) _ _ _ ?h8 ?hj (hrows ())
      · rfl
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hj b h
      · clear hb
        revert b h
        minirust_junk_parts

/-- `slicePosition_loop` from its start, with the locals as one list `M`: `n0` dead temporaries before the index. -/
theorem slicePosition_start (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SlicePosition.Names) (es ea : Nat) (pt : Ty) (sz al : Nat) (fl : List (Nat × Ty))
    (hb : SlicePosition.Body prog ns es ea pt sz al fl sz) (hp : SlicePosition.Ptrs fp ns) (hpt : pt.layout T = .Sized sz al) (hsz : 0 < sz)
    (hsa : sz % al = 0) (hal : ElemAlign al) (hea : ElemAlign ea) (hes : es ≤ 9223372036854775807) (hesa : es % ea = 0)
    (n : Nat) (ks : Nat) (a : Int) (res : Option Nat) (post P L : List Allocation) (jx : Nat) (hjx : jx < L.length)
    (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (hdl : dl.length % 8 = 0) (hax : BoxAddr ax (dl.length + 16 + dr.length))
    (n0 k r : Nat) (raddr x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 : Int)
    (hr : LocalAddr raddr 8 16) (hx0 : LocalAddr x0 8 16) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 ea es) (h13 : LocalAddr a13 1 0)
    (h16 : LocalAddr a16 8 8) (h23 : LocalAddr a23 1 0) (h29 : LocalAddr a29 1 0) (h31 : LocalAddr a31 1 0) (h3 : LocalAddr a3 8 8)
    (h11 : LocalAddr a11 8 8) (h12 : LocalAddr a12 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot (post ++ L) r raddr 16 8) (hrl : post.length ≤ r) (hrx : post.length + jx ≠ r)
    (eb : Bytes) (A M : List Allocation) (acc : List Access) (c : Nat)
    (hA : A = P ++ L.set jx (posIter sz ks a n ax kd dl dr 0)) (hk : A.length = k) (heb : eb.length = es) :
      M = posLocals (ptrBytes (post.length + jx) (ax + dl.length)) eb ea n (0 : Nat) (Array.replicate 8 .Uninit) ((M.drop 9).take n0)
        x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 [] →
      ((M.drop 9).take n0).length = n0 → (∀ a ∈ (M.drop 9).take n0, a.live = false ∧ a.kind = .Stack) →
      PosRow o prog gp fp vp (fun A => SliceRef sz al A n (some (ks, a))) ns.main__closure_0_ es ea ⟨sharedRefTy sz al, 8, 8⟩
        (fun i => ptrBytes ks (a + sz * (i : Nat))) res post n 0 eb P →
      (n : Int) < 9223372036854775808 → 0 < a + sz * n → a + sz * n < 18446744073709551616 →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp (post ++ L.set jx (posIter sz ks a n ax kd dl dr (res.elim n (· + 1)))) r raddr 8
          (optU64Bytes (Option.map (fun (i : Nat) => (i : Int)) res)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp (A ++ M) acc
          (posFrame (SlicePosition.Iter_position ns es ea pt sz al fl sz) k n0 x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12
            nb ub r raddr :: cf :: callers) out c) := by
  intro hM l0 d0 hrow hn hn0 hn1
  subst hA
  have := slicePosition_loop o prog gp fp vp ns es ea pt sz al fl hb hp hpt hsz hsa hal hea hes hesa n ks a res post L jx hjx ax kd dl dr hdl hax
    ((M.drop 9).take n0) d0 k r raddr x0 x1 x2 a13 a16 a23 a29 a31 a3 a11 a12 hr hx0 hx1 hx2 h13 h16 h23 h29 h31 h3 h11 h12 cf callers nb ub out
    hslot hrl hrx n 0 eb P [] (Array.replicate 8 .Uninit) acc c (by omega) (by simpa using hk) heb (by simp) (by simp) hrow hn hn0 hn1
  rw [← hM, l0] at this
  exact this

end MiniRust.Library
