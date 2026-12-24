import MiniRustLean.Library.NextRow
import MiniRustLean.Library.VecPush
/-!
# `Vec::extend_desugared` over any `next`

The buffer is large enough for all elements: no growth.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- The bytes of the elements `g i`, `g (i + 1)`, … (`j` of them). -/
def elemsI64 (g : Nat → Int) : Nat → Nat → Bytes
  | _, 0 => []
  | i, j + 1 => i64Bytes (g i) ++ elemsI64 g (i + 1) j

theorem elemsI64_length (g : Nat → Int) : ∀ i j, (elemsI64 g i j).length = 8 * j
  | _, 0 => rfl
  | i, j + 1 => by rw [elemsI64, List.length_append, elemsI64_length]; simp [i64Bytes, i64LE]; omega

theorem elemsI64_eq (g : Nat → Int) : ∀ i j, elemsI64 g i j = (List.range j).flatMap fun q => i64Bytes (g (i + q))
  | _, 0 => rfl
  | i, j + 1 => by
    rw [elemsI64, elemsI64_eq g (i + 1) j, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero, Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-- The memory `P` with the elements `n`, …, `n + j - 1` written into the buffer `kb` of the `Vec` `kx`, whose first `n` elements are `A`. -/
def extended (P : List Allocation) (kx : Nat) (ax : Int) (kb : Nat) (ab : Int) (cap n j : Nat) (d : Bytes) (es : Bytes) : List Allocation :=
  (P.set kb ⟨(d.take (8 * n) ++ (es ++ d.drop (8 * n + 8 * j))).toArray, ab, 8, .Heap, true, ()⟩).set kx
    ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) (n + j : Nat)).toArray, ax, 8, .Stack, true, ()⟩

theorem extended_zero {P : List Allocation} {kx : Nat} {ax : Int} {kb : Nat} {ab : Int} {cap n : Nat} {d : Bytes}
    (hX : P[kx]? = some ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) n).toArray, ax, 8, .Stack, true, ()⟩)
    (hB : P[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩) : extended P kx ax kb ab cap n 0 d [] = P := by
  unfold extended
  rw [Nat.mul_zero, Nat.add_zero, List.nil_append, List.take_append_drop, List.set_eq_self_of_getElem? hB, Nat.add_zero, List.set_eq_self_of_getElem? hX]

theorem extended_succ {P : List Allocation} {kx : Nat} {ax : Int} {kb : Nat} {ab : Int} {cap n j : Nat} {d e1 es : Bytes} (hne : kb ≠ kx)
    (he : e1.length = 8) (hd : 8 * n + 8 * (j + 1) ≤ d.length) :
    extended (extended P kx ax kb ab cap n 1 d e1) kx ax kb ab cap (n + 1) j (d.take (8 * n) ++ (e1 ++ d.drop (8 * n + 8))) es =
      extended P kx ax kb ab cap n (j + 1) d (e1 ++ es) := by
  unfold extended
  have hl : (d.take (8 * n) ++ e1).length = 8 * (n + 1) := by rw [List.length_append, List.length_take, he]; omega
  have h1 : (d.take (8 * n) ++ (e1 ++ d.drop (8 * n + 8))).take (8 * (n + 1)) = d.take (8 * n) ++ e1 := by
    rw [← List.append_assoc, ← hl, List.take_left]
  have h2 : (d.take (8 * n) ++ (e1 ++ d.drop (8 * n + 8))).drop (8 * (n + 1) + 8 * j) = d.drop (8 * n + 8 * (j + 1)) := by
    rw [← List.append_assoc, ← hl, List.drop_length_add_append, List.drop_drop]; congr 1; omega
  rw [h1, h2, List.set_comm _ _ hne.symm, List.set_set, List.set_set, List.append_assoc, List.append_assoc, show n + 1 + j = n + (j + 1) by omega]

theorem extended_length (P : List Allocation) (kx : Nat) (ax : Int) (kb : Nat) (ab : Int) (cap n j : Nat) (d es : Bytes) :
    (extended P kx ax kb ab cap n j d es).length = P.length := by simp [extended]

theorem extended_take {P pre : List Allocation} (hP : P.take pre.length = pre) {kx kb : Nat} (hx : pre.length ≤ kx) (hb : pre.length ≤ kb) (ax ab : Int)
    (cap n j : Nat) (d es : Bytes) : (extended P kx ax kb ab cap n j d es).take pre.length = pre := by
  rw [extended, List.take_set_of_le hx, List.take_set_of_le hb, hP]

theorem extended_ne {P : List Allocation} {kx kb r : Nat} (hx : r ≠ kx) (hb : r ≠ kb) (ax ab : Int) (cap n j : Nat) (d es : Bytes) :
    (extended P kx ax kb ab cap n j d es)[r]? = P[r]? := by
  rw [extended, List.getElem?_set_ne hx.symm, List.getElem?_set_ne hb.symm]

theorem extended_hdr {P : List Allocation} {kx kb : Nat} (hx : kx < P.length) (ax ab : Int) (cap n j : Nat) (d es : Bytes) :
    (extended P kx ax kb ab cap n j d es)[kx]? = some ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) (n + j : Nat)).toArray, ax, 8, .Stack, true, ()⟩ := by
  rw [extended, List.getElem?_set_self (by simpa using hx)]

theorem extended_buf {P : List Allocation} {kx kb : Nat} (hb : kb < P.length) (hne : kb ≠ kx) (ax ab : Int) (cap n j : Nat) (d es : Bytes) :
    (extended P kx ax kb ab cap n j d es)[kb]? = some ⟨(d.take (8 * n) ++ (es ++ d.drop (8 * n + 8 * j))).toArray, ab, 8, .Heap, true, ()⟩ := by
  rw [extended, List.getElem?_set_ne hne.symm, List.getElem?_set_self (by simpa using hb)]

/-- `Vec::extend_desugared`'s frame at the head of its loop (block 1). -/
def extendNextFrame (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (k : Nat) (x0 x1 x2 a3 a6 a32 a34 a35 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := ExtendNext.Vec_extend_desugared ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨32⟩, ⟨a32, some (⟨k + 5⟩, ())⟩),
      (⟨34⟩, ⟨a34, some (⟨k + 6⟩, ())⟩), (⟨35⟩, ⟨a35, some (⟨k + 7⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the reference to the `Vec`, the iterator `ib`, the last discriminant. -/
def extendNextLocals (kx : Nat) (ax : Int) (ib : Bytes) (d6 : Array (AbstractByte BasicProvenance)) (x0 x1 x2 a3 a6 a32 a34 a35 : Int) : List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨ib.toArray, x2, 8, .Stack, true, ()⟩,
   ⟨#[], a3, 1, .Stack, true, ()⟩, ⟨d6, a6, 8, .Stack, true, ()⟩, ⟨#[], a32, 1, .Stack, true, ()⟩, ⟨#[], a34, 1, .Stack, true, ()⟩,
   ⟨#[.Init 0 none], a35, 1, .Stack, true, ()⟩]

/-- **The loop of `Vec::extend_desugared`**, by induction on the elements left; the `Vec` has room for them. -/
theorem extendNext_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (t : Ty) (g : Nat → Int) (pre : List Allocation)
    (kx : Nat) (ax : Int) (kb : Nat) (ab : Int) (cap : Nat) (hcap : 8 * cap ≤ 9223372036854775807) (hax : LocalAddr ax 8 24) (hab : LocalAddr ab 8 (8 * cap))
    (hkx : pre.length ≤ kx) (hkb : pre.length ≤ kb) (hbx : kb ≠ kx)
    (k r : Nat) (hrx : r ≠ kx) (hrb : r ≠ kb) (raddr x0 x1 x2 a3 a6 a32 a34 a35 : Int)
    (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 isz) (h3 : LocalAddr a3 1 0) (h6 : LocalAddr a6 8 8)
    (h32 : LocalAddr a32 1 0) (h34 : LocalAddr a34 1 0) (h35 : LocalAddr a35 1 1)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String) :
    ∀ (j i n : Nat) (ib d : Bytes) (P junk : List Allocation) (d6 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      P.length = k → P.take pre.length = pre → ib.length = isz → d6.size = 8 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      P[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ →
      P[kx]? = some ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) n).toArray, ax, 8, .Stack, true, ()⟩ →
      P[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ → d.length = 8 * cap → n + j ≤ cap →
      NextRow o prog gp fp vp ns.StepBy_next isz 8 t g pre j i ib →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp (extended P kx ax kb ab cap n j d (elemsI64 g i j)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ (extendNextLocals kx ax ib d6 x0 x1 x2 a3 a6 a32 a34 a35 ++ junk)) acc
          (extendNextFrame ns isz mf k x0 x1 x2 a3 a6 a32 a34 a35 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  intro j
  induction j with
  | zero =>
    intro i n ib d P junk d6 acc c hk hP hib hd6 hj hR hX hB hdl hn hrow
    obtain ⟨ib', hnx⟩ := hrow
    rw [show elemsI64 g i 0 = [] from rfl, extended_zero hX hB]
    obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, HN⟩ := hnx.at hP
    have hkl : kx < P.length := (List.getElem?_eq_some_iff.mp hX).1
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd6
    subst hk
    subst hib
    dsimp only [optI64V] at HN hpc hnc
    simp only [FnIn, FnAt, Map.get?] at *
    simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
    minirust_facts
    simp only [extendNextLocals, extendNextFrame, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call' HN entering 2
    simp only [soloMachine, noneI64, u64Bytes, List.toList_toArray, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts
  | succ j ih =>
    intro i n ib d P junk d6 acc c hk hP hib hd6 hj hR hX hB hdl hn hrow
    obtain ⟨ib1, hnx, hgi, -, hrow⟩ := hrow
    have hkl : kx < P.length := (List.getElem?_eq_some_iff.mp hX).1
    have hbl : kb < P.length := (List.getElem?_eq_some_iff.mp hB).1
    obtain ⟨hl1, ⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, HN⟩ := hnx.at hP
    have hel : (i64Bytes (g i)).length = 8 := by simp [i64Bytes, i64LE]
    have hdl' : (d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))).length = 8 * cap := by
      simp only [List.length_append, List.length_take, List.length_drop, hel]; omega
    replace ih := ih (i + 1) (n + 1) ib1 (d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))) (extended P kx ax kb ab cap n 1 d (i64Bytes (g i)))
    rw [extended_succ hbx hel (by omega), ← show elemsI64 g i (j + 1) = i64Bytes (g i) ++ elemsI64 g (i + 1) j from rfl] at ih
    replace ih := fun junk d6 acc c h2 h3 => ih junk d6 acc c ((extended_length ..).trans hk) (extended_take hP hkx hkb ..) (hl1.trans hib) h2 h3
      (by rw [extended_ne hrx hrb]; exact hR) (extended_hdr hkl ..) (extended_buf hbl hbx ..) hdl' (by omega) hrow
    -- the calls on the `Vec`
    have hXs : Unit → _ := fun _ => hX
    have hap : 0 < vecAddr 8 (some (kb, ab)) := hab.2.1
    have hap1 : vecAddr 8 (some (kb, ab)) < 18446744073709551616 := by have := hab.2.2; simp only [vecAddr]; push_cast at this; omega
    have hbox : BoxAddr ax (([] : Bytes).length + 24 + ([] : Bytes).length) := by simpa [BoxAddr, LocalAddr] using hax
    have HL := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) =>
      vecLen_summary o prog gp fp vp ns.VecLen 1152921504606846975 h_VecLen p_VecLen 8 (P ++ L) k r raddr x0 x1 acc cf callers
        nb ub c out kx ax .Stack [] [] (some (kb, ab)) cap n h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl]; simpa using hXs ()) rfl hbox h7
        (by omega) (by omega) (by omega)
    have HA := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) =>
      vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr 8 (P ++ L) k r raddr x0 x1 acc cf callers
        nb ub c out kx ax .Stack [] [] (some (kb, ab)) cap n h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl]; simpa using hXs ()) rfl hbox h7 hap hap1
    have hoff : ((n : Nat) : Int) * (8 : Nat) = ((8 * n : Nat) : Int) := by push_cast; exact Int.mul_comm ..
    have hoff2 : 8 * n + 8 ≤ d.length := by omega
    have hoff3 : 8 * n % 8 = 0 := by omega
    have hoff4 : 8 * n ≤ 9223372036854775807 := by omega
    have HP := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 =>
      mutPtrAdd_summary o prog gp fp vp ns.MutPtrAdd 8 h_MutPtrAdd p_MutPtrAdd 8 (by simp [ElemAlign]) n (8 * n : Nat) (by omega) (by omega) (by omega) (by omega) hoff
        (P ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab .Heap d h1 h2 h3 h4 h5 h6 (by rw [List.getElem?_append_left hbl]; exact hB)
        (by rw [hdl]; exact hab) (by omega) (by omega)
    have HW := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 h7 =>
      ptrWrite_summary o prog gp fp vp ns.PtrWrite (.Int ⟨.Signed, 8⟩) h_PtrWrite p_PtrWrite 8 8 rfl (by omega) (by omega) (by simp [ElemAlign]) (.Int (g i)) (i64Bytes (g i)) hel (8 * n)
        (P ++ L) k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab .Heap d h1 h2 h3 h4 h5 h6 (TypedAt.int _ (encodeInt_i64 hgi) (by decide))
        (by rw [List.getElem?_append_left hbl]; exact hB) (by rw [hdl]; exact hab) hoff2 hoff3 h7
    simp only [List.set_append_left _ _ hbl] at HW
    have hX1 : (P.set kb ⟨(d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩)[kx]? = P[kx]? := List.getElem?_set_ne hbx
    have hP2 : (P.set kb ⟨(d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩).set kx
        ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) (n + 1 : Nat)).toArray, ax, 8, .Stack, true, ()⟩ = extended P kx ax kb ab cap n 1 d (i64Bytes (g i)) := rfl
    have hP1l : (P.set kb ⟨(d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩).length = P.length := List.length_set
    have hP2l : (extended P kx ax kb ab cap n 1 d (i64Bytes (g i))).length = P.length := extended_length ..
    generalize extended P kx ax kb ab cap n 1 d (i64Bytes (g i)) = P2 at *
    generalize P.set kb ⟨(d.take (8 * n) ++ (i64Bytes (g i) ++ d.drop (8 * n + 8))).toArray, ab, 8, .Heap, true, ()⟩ = P1 at *
    have HS := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
        (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 (h7 : kx ≠ r) =>
      vecSetLen_summary o prog gp fp vp ns.SetLen 8 h_SetLen p_SetLen 8 (P1 ++ L) k r raddr x0 x1 x2 acc cf callers
        nb ub c out kx ax .Stack [] [] (some (kb, ab)) cap n (n + 1 : Nat) h1 h2 h3 h4 h5 h6 (by rw [List.getElem?_append_left (by omega), hX1]; simpa using hXs ()) rfl hbox h7
        (by omega) (by omega)
    simp only [List.set_append_left _ _ (show kx < P1.length by omega), List.nil_append, List.append_nil, hP2] at HS
    simp only [List.length_nil, Int.natCast_zero, Int.add_zero] at HS HL HA
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd6
    subst hk
    subst hib
    dsimp only [optI64V] at HN hpc hnc
    obtain ⟨hg0, hg1⟩ := I64.bounds hgi
    have hncap : (n : Int) ≠ cap := by omega
    simp only [FnIn, FnAt, Map.get?] at *
    have hXp : P1[kx]? = _ := hX1.trans hX
    simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX hXp
    clear hXs hX1 hP hdl' hP2 hrow hnx
    minirust_facts
    simp only [extendNextLocals, extendNextFrame, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call' HN entering 2
    simp only [soloMachine, someI64, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes, List.toList_toArray, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [VecLen.Vec_len]
    minirust_call2 HL entering 2
    simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray] at ⊢
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    minirust_call2 HA entering 2
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes, List.toList_toArray] at ⊢
    minirust_steps_to [MutPtrAdd.mut_ptr_add]
    minirust_call2 HP entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray] at ⊢
    minirust_steps_to [PtrWrite.ptr_write]
    minirust_call2 HW entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, ← hP1l] at ⊢
    minirust_steps_to [SetLen.Vec_set_len]
    minirust_call2 HS entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, hP1l, ← hP2l] at ⊢
    minirust_steps_to_block 1 0
    simp only [hP2l] at ⊢
    refine ih (junk ++ _) _ _ _ ?h8 ?hj
    case h8 => rfl
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hj a h
    · clear ha
      revert a h
      minirust_junk_parts

/-- **`Vec::extend_desugared`** (`extend` with an iterator without an exact length) on the `Vec` at `kx` with `n` elements in the buffer `kb` of
capacity `cap`, called with the iterator `ib`: `next` gives `g i`, …, `g (i + j - 1)`, then `None`; there is room for them. -/
theorem extendNext_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : ExtendNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : ExtendNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (j i : Nat) (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hrow : NextRow o prog gp fp vp ns.StepBy_next isz 8 (mapV mf isz).ty g pre j i ib) :
    ∀ (P : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      P.length = k → P.take pre.length = pre → pre.length ≤ P.length → RetSlot P r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 isz →
      pre.length ≤ kx → pre.length ≤ kb → kb ≠ kx → r ≠ kx → r ≠ kb →
      P[kx]? = some ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) n).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 24 →
      P[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ → LocalAddr ab 8 (8 * cap) → d.length = 8 * cap → n + j ≤ cap → 8 * cap ≤ 9223372036854775807 →
      Reaches o (CallExit prog gp fp vp (extended P kx ax kb ab cap n j d (elemsI64 g i j)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨ib.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ExtendNext.Vec_extend_desugared ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 22 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro P k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kb ab cap n d hk hP hPl hslot hr h0 h1 h2 hkx hkb hbx hrx hrb hX hax hB hab hdl hn hcap
  have hb0 := hb
  have hp0 := hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hI' := hI.of_take hP
  have HL := fun acc c a3 a6 a32 a34 a35 g1 g2 g3 g4 g5 d6 hd6 =>
    extendNext_loop o prog gp fp vp ns isz mf hb0 hp0 his his2 his8 (mapV mf isz).ty g pre kx ax kb ab cap hcap hax hab hkx hkb hbx
      k r hrx hrb raddr x0 x1 x2 a3 a6 a32 a34 a35 hr h0 h1 h2 g1 g2 g3 g4 g5 cf callers nb ub out j i n ib d P [] d6 acc c hk hP hib hd6 (by simp) hR hX hB hdl hn hrow
  simp only [List.append_nil] at HL
  minirust_open hb hp
  subst hk
  clear hP hrow hI hB
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst hib
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI'
  try dsimp only [mapV] at *
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_steps_to_block 1 0
  refine HL _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ _ ?_
  all_goals first | (minirust_call_side; done) | simp

theorem extended_append {P : List Allocation} {kx kb : Nat} (hx : kx < P.length) (hb : kb < P.length) (ax ab : Int) (cap n j : Nat) (d es : Bytes)
    (L : List Allocation) : extended (P ++ L) kx ax kb ab cap n j d es = extended P kx ax kb ab cap n j d es ++ L := by
  unfold extended
  rw [List.set_append_left _ _ hb, List.set_append_left _ _ (by simpa using hx)]

/-- `Vec::spec_extend` with such an iterator: `extend_desugared`. -/
theorem specExtendNext (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : FromIterNext.Names) (isz : Nat) (mf : List (Nat × Ty)) (hb : FromIterNext.Body prog ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) (hp : FromIterNext.Ptrs fp ns)
    (his : 0 < isz) (his2 : isz ≤ 9223372036854775807) (his8 : isz % 8 = 0) (g : Nat → Int) (pre : List Allocation)
    (j i : Nat) (ib : Bytes) (hib : ib.length = isz) (vI : Val BasicMemory) (hI : TypedAt pre (mapV mf isz).ty vI ib)
    (hrow : NextRow o prog gp fp vp ns.ExtendNext.StepBy_next isz 8 (mapV mf isz).ty g pre j i ib) :
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kb : Nat) (ab : Int) (cap n : Nat) (d : Bytes),
      (pre ++ L).length = k → RetSlot (pre ++ L) r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 isz →
      pre.length ≤ kx → pre.length ≤ kb → kb ≠ kx → r ≠ kx → r ≠ kb →
      (pre ++ L)[kx]? = some ⟨(vecHdr cap (vecPtr 8 (some (kb, ab))) n).toArray, ax, 8, .Stack, true, ()⟩ → LocalAddr ax 8 24 →
      (pre ++ L)[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ → LocalAddr ab 8 (8 * cap) → d.length = 8 * cap → n + j ≤ cap → 8 * cap ≤ 9223372036854775807 →
      Reaches o (CallExit prog gp fp vp (extended (pre ++ L) kx ax kb ab cap n j d (elemsI64 g i j)) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨ib.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (FromIterNext.Vec_spec_extend ns isz mf 1152921504606846975 8 (.Int ⟨.Signed, 8⟩)) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro L k r raddr x0 x1 x2 acc cf callers nb ub c out kx ax kb ab cap n d hk hslot hr h0 h1 h2 hkx hkb hbx hrx hrb hX hax hB hab hdl hn hcap
  minirust_open hb hp
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hkl : kx < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hX).1
  have hbl : kb < (pre ++ L).length := (List.getElem?_eq_some_iff.mp hB).1
  have hI' := hI.append L
  have H := fun (L2 : List Allocation) (k r : Nat) (raddr y0 y1 y2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 h7 h8 =>
    extendNext_summary o prog gp fp vp ns.ExtendNext isz mf h_ExtendNext p_ExtendNext his his2 his8 g pre j i ib hib vI hI hrow (pre ++ L ++ L2) k r raddr y0 y1 y2 acc
      cf callers nb ub c out kx ax kb ab cap n d h1 (by rw [List.append_assoc]; exact List.take_left' rfl) (by simp) h2 h3 h4 h5 h6 hkx hkb hbx h7 h8
      (by rw [List.getElem?_append_left hkl]; exact hX) hax (by rw [List.getElem?_append_left hbl]; exact hB) hab hdl hn hcap
  simp only [extended_append hkl hbl] at H
  have hRl := extended_length (pre ++ L) kx ax kb ab cap n j d (elemsI64 g i j)
  have hR2 := (extended_ne (P := pre ++ L) hrx hrb ax ab cap n j d (elemsI64 g i j)).trans hR
  generalize extended (pre ++ L) kx ax kb ab cap n j d (elemsI64 g i j) = P2 at *
  have hpl : pre.length ≤ (pre ++ L).length := by simp
  generalize pre ++ L = P at *
  subst hk
  clear hrow hI hB
  have hne : ib ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst hib
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hI'
  try dsimp only [mapV] at *
  simp only [vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX
  minirust_facts
  simp only [callFrame2, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
  minirust_steps_to [ExtendNext.Vec_extend_desugared]
  minirust_call2 H entering 3
  simp only [soloMachine, ← hRl] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit_junk hR2 ?_
  minirust_junk_parts

end MiniRust.Library
