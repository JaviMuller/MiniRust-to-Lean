import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.Vec
import MiniRustLean.Library.IntArith
import MiniRustLean.Library.VecFromBox
import MiniRustLean.Library.BoxNewUninitAl
import MiniRustLean.Library.VecInsert
import MiniRustLean.Proof.Room
import MiniRustLean.Library.PtrCopyMem
import MiniRustLean.Library.VecPush
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Recursive
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.SliceRef
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.Elab
import MiniRustLean.Library.PtrCopyMem1
import MiniRustLean.Library.MutPtrAddAt
import MiniRustLean.Library.VecToVec
import MiniRustLean.Library.ScalarFns
import MiniRustLean.Library.VecReserveGrow
import MiniRustLean.Library.VecInsertGrow1
import MiniRustLean.Proof.CallHeapSplit

/-! VE-0045, first part: `add_aux` on lists, slices of digits and the returned `Vec` in memory (`SliceOf`, `BufIn`), the statement of
`add_aux`'s summary (`AddSpec`), `insert(0, x)`, and what the cases of `add_aux` have in common. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The function on lists -/

/-- `add_aux`: the digits of the sum, with a carry. -/
def addAux : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c = 0 then [] else [c]
  | a :: xs, [], c => (a + c) % 10 :: addAux xs [] ((a + c) / 10)
  | [], b :: bs, c => (b + c) % 10 :: addAux [] bs ((b + c) / 10)
  | a :: xs, b :: bs, c => (a + b + c) % 10 :: addAux xs bs ((a + b + c) / 10)

/-- A digit in memory. -/
def dig (n : Nat) : AbstractByte BasicProvenance := byteOf (n : Int)

/-- **The slice `l` behind the pointer `q`**: its digits lie in one live allocation; an empty slice may point anywhere. -/
def SliceOf (A : List Allocation) (l : List Nat) (q : Nat × Int) : Prop :=
  0 < q.2 ∧ q.2 + l.length < 18446744073709551616 ∧ l.length ≤ 9223372036854775807 ∧
    (l ≠ [] → ∃ (sa : Int) (als : Align) (kd : AllocationKind) (dl dr : Bytes),
      A[q.1]? = some ⟨(dl ++ l.map dig ++ dr).toArray, sa, als, kd, true, ()⟩ ∧ q.2 = sa + dl.length ∧ LocalAddr sa 1 (dl.length + l.length + dr.length))

/-- The rest of a slice is the slice behind the next address. -/
theorem SliceOf.tail {A : List Allocation} {a : Nat} {l : List Nat} {j : Nat} {q : Int} (h : SliceOf A (a :: l) (j, q)) : SliceOf A l (j, q + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [List.length_cons] at h2 h3
  refine ⟨by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega, by omega, fun _ => ?_⟩
  obtain ⟨sa, als, kd, dl, dr, e1, e2, e3, e4, e5⟩ := h4 (by simp)
  refine ⟨sa, als, kd, dl ++ [dig a], dr, by rw [e1]; simp, by simp only [List.length_append, List.length_singleton] at e2 ⊢; omega, e3, e4, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at e5 ⊢; omega

theorem SliceOf.append {A : List Allocation} {l : List Nat} {q : Nat × Int} (h : SliceOf A l q) (L : List Allocation) : SliceOf (A ++ L) l q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun hl => ?_⟩
  obtain ⟨sa, als, kd, dl, dr, e1, e2⟩ := h4 hl
  exact ⟨sa, als, kd, dl, dr, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e1).1]; exact e1, e2⟩

/-- **The buffer `p` of a `Vec` of `u8`s is the only live allocation of `junk`**, allocations that a call left behind the caller's `n`. -/
def BufIn (n : Nat) (junk : List Allocation) (cap : Nat) : Option (Nat × Int) → Bytes → Prop
  | none, d => cap = 0 ∧ d = [] ∧ ∀ a ∈ junk, a.live = false
  | some (k, a), d => 0 < cap ∧ cap ≤ 9223372036854775807 ∧ d.length = cap ∧ LocalAddr a 1 cap ∧
      ∃ j, k = n + j ∧ junk[j]? = some ⟨d.toArray, a, 1, .Heap, true, ()⟩ ∧ ∀ i x, junk[i]? = some x → i ≠ j → x.live = false

theorem BufIn.dead {n cap : Nat} {junk : List Allocation} : ∀ {p : Option (Nat × Int)} {d : Bytes}, BufIn n junk cap p d →
    ∀ (j : Nat) (x : Allocation), junk[j]? = some x → x.live = false ∨ n + j ∈ (p.map (·.1)).toList
  | none, _, ⟨_, _, h⟩, j, x, hj => .inl (h x (List.mem_of_getElem? hj))
  | some (k, a), _, ⟨_, _, _, _, j', e, _, h⟩, j, x, hj => by
    by_cases hij : j = j'
    · subst hij; exact .inr (by simp [e])
    · exact .inl (h j x hj hij)

theorem BufIn.ge {n cap : Nat} {junk : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (h : BufIn n junk cap p d) :
    ∀ k a, p = some (k, a) → n ≤ k ∧ k < n + junk.length := by
  rintro k a rfl
  obtain ⟨-, -, -, -, j, rfl, h, -⟩ := h
  exact ⟨by omega, by have := (List.getElem?_eq_some_iff.mp h).1; omega⟩

theorem BufIn.vecBuf {cap : Nat} {A junk : List Allocation} : ∀ {p : Option (Nat × Int)} {d : Bytes}, BufIn A.length junk cap p d →
    VecBuf 1 1 (A ++ junk) cap p d
  | none, _, ⟨h1, h2, _⟩ => ⟨h1, h2⟩
  | some (k, a), _, ⟨h1, h2, h3, h4, j, e, h5, _⟩ =>
    ⟨h1, by omega, by rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h5, by rw [h3]; exact h4, by omega⟩

/-- The pointer to a global without bytes. -/
def GlobOk (gp : Map GlobalName (ThinPointer BasicProvenance)) (g : GlobalName) : Prop :=
  ∃ (a : Int) (k : Nat), List.lookup g gp = some ⟨a, some (⟨k⟩, ())⟩ ∧ 0 < a ∧ a < 18446744073709551616

minirust_generic_library AddAux from "program.json" fn 5 uses U8RefAdd, U8RefAddRef, VecNew, BoxNewUninitT, BoxIntoVec, VecInsert1 leaving 4

minirust_generic_library AddTwo from "program.json" fn 3 uses AddAux
section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- What `add_aux` leaves: a `Vec` of the digits `R` in a buffer `p` of its own, all else as before (the buffers it grew out of are freed); and
the length of `R`, at 32 bytes of the stack a digit, fits what the address space has left beside the caller's `s` bytes. -/
def AddExit (pre : List Allocation) (r : Nat) (raddr : Int) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String)
    (R : List Nat) (s : Nat) (m : Machine BasicMemory) : Prop :=
  32 * R.length + s ≤ 18446744073709551616 ∧ ∃ (p : Option (Nat × Int)) (cap : Nat) (d : Bytes) (junk : List Allocation) (accs : List Access) (chs : Nat),
    R.length ≤ cap ∧ d.take R.length = R.map dig ∧ BufIn pre.length junk cap p d ∧
    m = soloMachine prog gp fp vp (pre.set r ⟨(vecHdr cap (vecPtr 1 p) R.length).toArray, raddr, 8, .Stack, true, ()⟩ ++ junk) accs
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) out chs

/-- **`add_aux(l1, l2, c)`** on the slices `l1` and `l2` and any carry. -/
def AddSpec (ns : AddAux.Names) (l1 l2 : List Nat) : Prop :=
  ∀ (cy : Nat) (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (j1 : Nat) (q1 : Int) (j2 : Nat) (q2 : Int) (s : Nat),
    pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 → LocalAddr x2 8 16 → LocalAddr x3 1 1 →
    cy ≤ 1 → (∀ a ∈ l1, a < 10) → (∀ a ∈ l2, a < 10) →
    SliceOf pre l1 (j1, q1) → SliceOf pre l2 (j2, q2) → (l1 ≠ [] → j1 ≠ r) → (l2 ≠ [] → j2 ≠ r) → Room pre s →
    Reaches o (AddExit prog gp fp vp pre r raddr cf callers nb out (addAux l1 l2 cy) s)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes j1 q1 ++ (u64Bytes l1.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
          ⟨(ptrBytes j2 q2 ++ (u64Bytes l2.length).toList).toArray, x2, 8, .Stack, true, ()⟩, ⟨#[dig cy], x3, 1, .Stack, true, ()⟩])
        acc ({ func := AddAux.translation_add_aux ns
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨38⟩, next_stmt := 0, extra := () } :: cf :: callers) out ch)

/-! ## `insert(0, x)` -/

/-- The allocations `A` with the buffer `p` replaced by `X`. -/
def setB (A : List Allocation) (p : Option (Nat × Int)) (X : Allocation) : List Allocation :=
  match p with
  | none => A
  | some (k, _) => A.set k X

/-- What `insert(0, x)` leaves: the longer `Vec` in its old buffer, or in a new one (then the old one is freed). -/
def InsExit (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (d : Bytes) (n x : Nat)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (out : String) (m : Machine BasicMemory) : Prop :=
  ∃ (X : Allocation) (junk : List Allocation) (kb : Nat) (ab : Int) (cap : Nat) (d' : Bytes) (accs : List Access) (chs : Nat),
    n + 1 ≤ cap ∧ cap ≤ 9223372036854775807 ∧ d'.length = cap ∧ LocalAddr ab 1 cap ∧ d'.take (n + 1) = dig x :: d.take n ∧
    ((p = some (kb, ab) ∧ X = ⟨d'.toArray, ab, 1, .Heap, true, ()⟩ ∧ ∀ a ∈ junk, a.live = false) ∨
      (X.live = false ∧ BufIn pre.length junk cap (some (kb, ab)) d')) ∧
    m = soloMachine prog gp fp vp ((setB pre p X).set kx ⟨(vecHdr cap (ptrBytes kb ab) (n + 1 : Nat)).toArray, ax, 8, kd, true, ()⟩ ++ junk) accs
      ({ cf with next_block := nb, next_stmt := 0 } :: callers) out chs

/-- The bytes of the longer `Vec`. -/
theorem insert0_take {d : Bytes} {n x : Nat} (h : n + 1 ≤ d.length) : (insertBytes d 0 n [dig x]).take (n + 1) = dig x :: d.take n := by
  have hl : ([dig x] : Bytes).length = 1 := rfl
  unfold insertBytes moveBytes
  simp only [hl, List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add]
  rw [show (List.take 1 d ++ (List.take n d ++ List.drop (1 + n) d)).drop 1 = List.take n d ++ List.drop (1 + n) d from
    List.drop_left' (by rw [List.length_take]; omega)]
  show (dig x :: (List.take n d ++ List.drop (1 + n) d)).take (n + 1) = _
  rw [List.take_succ_cons, List.take_left' (by rw [List.length_take]; omega)]

theorem dig_typed (x : Nat) (h : x < 10) : TypedBytes (.Int ⟨.Unsigned, 1⟩) (.Int (x : Int)) [dig x] := by
  refine TypedBytes.int ?_ (by decide)
  have : ∀ n : Fin 10, encodeInt (P := BasicProvenance) ⟨.Unsigned, 1⟩ (n.val : Int) = .ok [.Init (UInt8.ofNat n.val) none] := by decide +kernel
  have h1 := this ⟨x, h⟩
  rw [h1]; simp [dig, byteOf]

theorem set_slot {A : List Allocation} {r : Nat} {raddr : Int} (h : RetSlot A r raddr 0 1) : A.set r ⟨#[], raddr, 1, .Stack, true, ()⟩ = A := by
  obtain ⟨data, h0, -, hR⟩ := h.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero h0
  exact List.set_eq_self_of_getElem? hR

/-- **`Vec::<u8>::insert(&mut v, 0, x)`** of a digit, with spare capacity or into a full buffer. -/
theorem insert0_summary (ns : VecInsert1.Names) (M M2 : Int) (hb : VecInsert1.Body prog ns (.Int ⟨.Unsigned, 1⟩) 1 1 1 M M2) (hp : VecInsert1.Ptrs fp ns)
    (hM : 576460752303423488 ≤ M) (hM2 : 576460752303423488 ≤ M2) (x : Nat) (hx : x < 10) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (p : Option (Nat × Int)) (cap n : Nat) (d : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 1 1 →
      pre[kx]? = some ⟨(vecHdr cap (vecPtr 1 p) n).toArray, ax, 8, kd, true, ()⟩ → BoxAddr ax 24 → kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) → VecBuf 1 1 pre cap p d → n ≤ cap → n ≤ 576460752303423488 →
      Reaches o (InsExit prog gp fp vp pre kx ax kd p d n x cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes 0, x2, 8, .Stack, true, ()⟩,
                   ⟨#[dig x], x3, 1, .Stack, true, ()⟩])
          acc ({ func := VecInsert1.Vec_insert ns (.Int ⟨.Unsigned, 1⟩) 1 1 1 M M2
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨3⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd p cap n d hk hslot hr h0 h1 h2 h3 hX hax hrk hxb hB hn hn2
  have hT : TypedBeside pre kx p (.Int ⟨.Unsigned, 1⟩) (.Int (x : Int)) [dig x] := .of_all fun A => (dig_typed x hx).at A
  have hdl := hB.length
  have hX' : pre[kx]? = some ⟨([] ++ vecHdr cap (vecPtr 1 p) n ++ []).toArray, ax, 8, kd, true, ()⟩ := by simpa using hX
  have hax' : BoxAddr ax (([] : Bytes).length + 24 + ([] : Bytes).length) := by simpa using hax
  rcases Nat.lt_or_ge n cap with hlt | hge
  · rcases p with _ | ⟨kb, ab⟩
    · have := hB.1; omega
    have h := vecInsert1_summary o prog gp fp vp ns (.Int ⟨.Unsigned, 1⟩) 1 M M2 hb hp rfl (by decide) (by decide) (.Int (x : Int)) [dig x] rfl rfl
      pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd [] [] kb ab cap n 0 0 d hk hslot hr h0 h1 h2 h3 rfl hT hX' rfl hax' hrk
      (hxb kb ab rfl) hB hlt (Nat.zero_le _) (by omega) (by omega)
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero, Nat.mul_zero, Nat.sub_zero, Nat.one_mul] at h
    refine Reaches.mono h ?_ (fun _ _ h => h)
    rintro m ⟨junk, acc', ch', hj, rfl⟩
    have hil : (insertBytes d 0 n [dig x]).length = d.length := insertBytes_length (by simp; omega)
    refine ⟨⟨(insertBytes d 0 n [dig x]).toArray, ab, 1, .Heap, true, ()⟩, junk, kb, ab, cap, insertBytes d 0 n [dig x], acc', ch', hlt, by have := hB.2.1; omega,
      by omega, by have := hB.2.2.2.1; rwa [hdl, Nat.one_mul] at this, insert0_take (by omega), .inl ⟨rfl, rfl, fun a ha => (hj a ha).1⟩, ?_⟩
    congr 1
    have hrb : r ≠ kb := hB.ne_slot hslot kb ab rfl
    rw [set_slot (by unfold RetSlot at hslot ⊢; rwa [List.getElem?_set_ne hrk, List.getElem?_set_ne hrb.symm])]
    simp [setB, vecPtr]
  · obtain rfl : n = cap := by omega
    have hg : (1 : Int) * growCap 1 n (n + 1) < 4611686018427387904 ∧ growCap 1 n (n + 1) ≤ 9223372036854775807 ∧ (n : Int) + 1 ≤ growCap 1 n (n + 1) := by
      unfold growCap minCap; simp only [ite_true]; omega
    have h := vecInsert1_grow_summary o prog gp fp vp ns (.Int ⟨.Unsigned, 1⟩) 1 M M2 hb hp rfl (by decide) (by decide) (.Int (x : Int)) [dig x] rfl rfl
      pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd [] [] p n d 0 0 hk hslot hr h0 h1 h2 h3 rfl hT hX' rfl hax' hrk
      hxb hB (by omega) (Nat.zero_le _) (by omega) (by omega)
    obtain ⟨G, hG⟩ : ∃ G : Nat, (G : Int) = growCap 1 n (n + 1) := ⟨(growCap 1 n (n + 1)).toNat, by omega⟩
    simp only [List.length_nil, Nat.cast_zero, Int.add_zero, Nat.mul_zero, Nat.sub_zero, Nat.one_mul, Nat.cast_one, Int.one_mul, ← hG, Int.toNat_natCast] at h hg
    refine Reaches.mono h ?_ (fun _ _ h => h)
    rintro m ⟨kn, an, hkn, ⟨-, ha1, ha2, -⟩, junk, acc', ch', hj, hpost, rfl⟩
    generalize hD : d ++ List.replicate (G - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance) = D at hpost
    have hDl : D.length = G := by rw [← hD]; simp; omega
    have hDt : D.take n = d.take n := by rw [← hD, List.take_append_of_le_length (by omega)]
    have hil : (insertBytes D 0 n [dig x]).length = D.length := insertBytes_length (by simp; omega)
    have hlen : ∀ Y Z : Allocation, (((vecFree pre 1 p d).set kx Y).set r Z).length = k := fun Y Z => by simp [hk]
    subst hk
    have hsl : ((vecFree pre 1 p d).set kx ⟨([] ++ vecHdr (G : Int) (ptrBytes kn an) ((n : Int) + 1) ++ []).toArray, ax, 8, kd, true, ()⟩).set r
        ⟨#[], raddr, 1, .Stack, true, ()⟩ = (vecFree pre 1 p d).set kx ⟨([] ++ vecHdr (G : Int) (ptrBytes kn an) ((n : Int) + 1) ++ []).toArray, ax, 8, kd, true, ()⟩ := by
      refine set_slot ?_
      unfold RetSlot at hslot ⊢
      rwa [List.getElem?_set_ne hrk, vecFree_get fun kb ab h => hB.ne_slot hslot kb ab h]
    simp only [List.length_set, vecFree_length] at hj
    rw [List.getElem?_append_right (by rw [hlen]; exact hkn), hlen] at hpost
    rw [hsl]
    refine ⟨⟨d.toArray, vecAddr 1 p, 1, .Heap, false, ()⟩, junk, kn, an, G, insertBytes D 0 n [dig x], acc', ch', by omega, by omega, by omega,
      ⟨by omega, ha1, ha2⟩, ?_, .inr ⟨rfl, by omega, by omega, by omega, ⟨by omega, ha1, ha2⟩, kn - pre.length, by omega, hpost, fun i a hi hne => ?_⟩, ?_⟩
    · rw [insert0_take (by omega), hDt]
    · rcases hj i a hi with h | ⟨-, h⟩
      · exact h.1
      · simp only [List.mem_singleton] at h; omega
    · congr 1
      rcases p with _ | ⟨kb, ab⟩ <;> simp [setB, vecFree, vecAddr]
/-! ## The allocations of a call and of the calls it made -/

theorem BufIn.left {n cap : Nat} {L junk : List Allocation} (hL : ∀ a ∈ L, a.live = false) : ∀ {p : Option (Nat × Int)} {d : Bytes},
    BufIn (n + L.length) junk cap p d → BufIn n (L ++ junk) cap p d
  | none, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha => (List.mem_append.mp ha).elim (hL a) (h3 a)⟩
  | some (k, a), _, ⟨h1, h2, h3, h4, j, e, h5, h6⟩ => by
    refine ⟨h1, h2, h3, h4, L.length + j, by omega, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h5, fun i x hi hne => ?_⟩
    rcases Nat.lt_or_ge i L.length with h | h
    · rw [List.getElem?_append_left h] at hi; exact hL x (List.mem_of_getElem? hi)
    · rw [List.getElem?_append_right h] at hi; exact h6 _ x hi (by omega)

theorem BufIn.right {n cap : Nat} {L junk : List Allocation} (hL : ∀ a ∈ L, a.live = false) : ∀ {p : Option (Nat × Int)} {d : Bytes},
    BufIn n junk cap p d → BufIn n (junk ++ L) cap p d
  | none, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha => (List.mem_append.mp ha).elim (h3 a) (hL a)⟩
  | some (k, a), _, ⟨h1, h2, h3, h4, j, e, h5, h6⟩ => by
    refine ⟨h1, h2, h3, h4, j, e, getElem?_append_of_some h5, fun i x hi hne => ?_⟩
    rcases Nat.lt_or_ge i junk.length with h | h
    · rw [List.getElem?_append_left h] at hi; exact h6 i x hi hne
    · rw [List.getElem?_append_right h] at hi; exact hL x (List.mem_of_getElem? hi)

/-- The buffer behind the caller's allocations `A` and before any others. -/
theorem BufIn.vecBuf' {n cap : Nat} {A junk L : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (h : BufIn n junk cap p d) (hA : A.length = n) :
    VecBuf 1 1 (A ++ (junk ++ L)) cap p d := by
  subst hA
  rcases p with _ | ⟨k, a⟩
  · exact ⟨h.1, h.2.1⟩
  · obtain ⟨h1, h2, h3, h4, j, e, h5, -⟩ := h
    exact ⟨h1, by omega, by rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact getElem?_append_of_some h5, by rw [h3]; exact h4, by omega⟩

/-- **What `insert(0, x)` leaves of the allocations that the call before it made**: `junk` with the buffer replaced, `K`; the buffer of the longer
`Vec` is the only live one of `K`, or of the allocations `J` of `insert` itself. -/
theorem ins_junk {n cap cap' kb : Nat} {ab : Int} {A junk L J : List Allocation} {X : Allocation} {p : Option (Nat × Int)} {d d' : Bytes}
    (h : BufIn n junk cap p d) (hA : A.length = n) (hc : 0 < cap') (hc' : cap' ≤ 9223372036854775807) (hd' : d'.length = cap') (hab : LocalAddr ab 1 cap')
    (hX : (p = some (kb, ab) ∧ X = ⟨d'.toArray, ab, 1, .Heap, true, ()⟩ ∧ ∀ a ∈ J, a.live = false) ∨
      (X.live = false ∧ BufIn (A ++ (junk ++ L)).length J cap' (some (kb, ab)) d')) :
    ∃ K : List Allocation, K.length = junk.length ∧ setB (A ++ (junk ++ L)) p X = A ++ (K ++ L) ∧
      ((BufIn n K cap' (some (kb, ab)) d' ∧ ∀ a ∈ J, a.live = false) ∨
        ((∀ a ∈ K, a.live = false) ∧ BufIn (n + junk.length + L.length) J cap' (some (kb, ab)) d')) := by
  subst hA
  rcases p with _ | ⟨k, a⟩
  · refine ⟨junk, rfl, rfl, .inr ⟨h.2.2, ?_⟩⟩
    rcases hX with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 (by simp)
    · simpa [Nat.add_assoc] using h1
  · obtain ⟨-, -, -, -, j, rfl, h5, h6⟩ := h
    have hj := (List.getElem?_eq_some_iff.mp h5).1
    refine ⟨junk.set j X, by simp, ?_, ?_⟩
    · show (A ++ (junk ++ L)).set (A.length + j) X = _
      rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, List.set_append_left _ _ hj]
    rcases hX with ⟨h1, rfl, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ : A.length + j = kb ∧ a = ab := by simpa using h1
      refine .inl ⟨⟨hc, hc', hd', hab, j, rfl, List.getElem?_set_self hj, fun i x hi hne => ?_⟩, h2⟩
      rw [List.getElem?_set_ne (Ne.symm hne)] at hi; exact h6 i x hi hne
    · refine .inr ⟨fun x hx => ?_, by simpa [Nat.add_assoc] using h2⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      by_cases hij : i = j
      · subst hij; rw [List.getElem?_set_self hj] at hi; cases hi; exact h1
      · rw [List.getElem?_set_ne (Ne.symm hij)] at hi; exact h6 i x hi hij

/-- At the return: the locals `L`, `M` of the call itself are dead. -/
theorem BufIn.ret {n cap c m : Nat} {L K M J : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (hL : ∀ a ∈ L, a.live = false)
    (hM : ∀ a ∈ M, a.live = false) (hc : L.length = c) (hm : M.length = m)
    (h : (BufIn (n + c) K cap p d ∧ ∀ a ∈ J, a.live = false) ∨ ((∀ a ∈ K, a.live = false) ∧ BufIn (n + c + K.length + m) J cap p d)) :
    BufIn n (L ++ (K ++ (M ++ J))) cap p d := by
  subst hc hm
  refine BufIn.left hL ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1.right fun a ha => (List.mem_append.mp ha).elim (hM a) (h2 a)
  · exact BufIn.left h1 (BufIn.left hM h2)

/-- One more digit in front. -/
theorem addExit_cons {R : List Nat} {x : Nat} {d d' : Bytes} (h : d.take R.length = R.map dig) (h' : d'.take (R.length + 1) = dig x :: d.take R.length) :
    d'.take (x :: R).length = (x :: R).map dig := by rw [List.length_cons, h', h, List.map_cons]

theorem addAux_cons_cons (a b cy : Nat) (l1 l2 : List Nat) :
    addAux (a :: l1) (b :: l2) cy = ((a + b + cy) % 10) :: addAux l1 l2 ((a + b + cy) / 10) := by simp [addAux]
theorem addAux_cons_nil (a cy : Nat) (l1 : List Nat) : addAux (a :: l1) [] cy = ((a + cy) % 10) :: addAux l1 [] ((a + cy) / 10) := by simp [addAux]
theorem addAux_nil_cons (b cy : Nat) (l2 : List Nat) : addAux [] (b :: l2) cy = ((b + cy) % 10) :: addAux [] l2 ((b + cy) / 10) := by simp [addAux]

theorem dig_zero : dig 0 = .Init 0 none := rfl

theorem BufIn.cap_le {n cap : Nat} {junk : List Allocation} : ∀ {p : Option (Nat × Int)} {d : Bytes}, BufIn n junk cap p d → cap ≤ 9223372036854775807
  | none, _, ⟨h, _⟩ => by omega
  | some _, _, ⟨_, h, _⟩ => h

theorem SliceOf.lt {A : List Allocation} {l : List Nat} {q : Nat × Int} (h : SliceOf A l q) (hl : l ≠ []) : q.1 < A.length := by
  obtain ⟨-, -, -, h4⟩ := h
  obtain ⟨sa, als, kd, dl, dr, e1, -⟩ := h4 hl
  exact (List.getElem?_eq_some_iff.mp e1).1

theorem BufIn.cast {n m cap : Nat} {junk : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (h : BufIn n junk cap p d) (e : n = m) :
    BufIn m junk cap p d := e ▸ h

theorem BufIn.cons {n cap : Nat} {x : Allocation} {junk : List Allocation} {p : Option (Nat × Int)} {d : Bytes} (hx : x.live = false)
    (h : BufIn (n + 1) junk cap p d) : BufIn n (x :: junk) cap p d :=
  BufIn.left (L := [x]) (fun a ha => by rw [List.mem_singleton.mp ha]; exact hx) h

/-- The buffer at the head, only dead allocations behind it. -/
theorem BufIn.here {n cap k : Nat} {a : Int} {d : Bytes} {junk : List Allocation} (hk : k = n) (h0 : 0 < cap) (h1 : cap ≤ 9223372036854775807)
    (h2 : d.length = cap) (h3 : LocalAddr a 1 cap) (h4 : ∀ x ∈ junk, x.live = false) : BufIn n (⟨d.toArray, a, 1, .Heap, true, ()⟩ :: junk) cap (some (k, a)) d := by
  refine ⟨h0, h1, h2, h3, 0, hk, rfl, fun i x hi hne => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact h4 x (List.mem_of_getElem? hi)

theorem addAux_nil_nil (cy : Nat) : addAux [] [] cy = if cy = 0 then [] else [cy] := by simp [addAux]

/-- `buf_strip`: the dead allocations before the buffer of a `BufIn` goal: single ones, and the ones that calls left. -/
macro "buf_strip" : tactic => `(tactic| repeat first
  | refine BufIn.cons rfl ?_
  | refine BufIn.left (by assumption) ?_
  | refine BufIn.left (fun a ha => ((by assumption : ∀ a ∈ _, a.live = false ∧ a.kind = AllocationKind.Stack) a ha).1) ?_)

/-- The buffer of a `Vec` among a caller's allocations, as `VecBuf`. -/
theorem vecBuf_of {P : List Allocation} {cap kb : Nat} {ab : Int} {d : Bytes} (h0 : 0 < cap) (h1 : cap ≤ 9223372036854775807) (h2 : d.length = cap)
    (h3 : LocalAddr ab 1 cap) (h4 : P[kb]? = some ⟨d.toArray, ab, 1, .Heap, true, ()⟩) : VecBuf 1 1 P cap (some (kb, ab)) d :=
  ⟨h0, by omega, h4, by rw [h2]; exact h3, by omega⟩

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      apply vecBuf_of
      · assumption
      · assumption
      · assumption
      · assumption
      · minirust_lookup
        refine getElem?_of_index_eq (by assumption) ?_
        omega))

/-- What `insert(0, x)` leaves of the allocations `J` of the call before it, which held the buffer at `j` (`InsExit`). -/
theorem ins_some {N M cap' kb kb' j : Nat} {ab ab' : Int} {J J2 : List Allocation} {X x : Allocation} {d' : Bytes}
    (hj : J[j]? = some x) (hoth : ∀ i y, J[i]? = some y → i ≠ j → y.live = false) (hkb : kb = N + j)
    (hc : 0 < cap') (hc' : cap' ≤ 9223372036854775807) (hd' : d'.length = cap') (hab : LocalAddr ab' 1 cap')
    (hX : (some (kb, ab) = some (kb', ab') ∧ X = ⟨d'.toArray, ab', 1, .Heap, true, ()⟩ ∧ ∀ a ∈ J2, a.live = false) ∨
      (X.live = false ∧ BufIn M J2 cap' (some (kb', ab')) d')) :
    (BufIn N (J.set j X) cap' (some (kb', ab')) d' ∧ ∀ a ∈ J2, a.live = false) ∨
      ((∀ a ∈ J.set j X, a.live = false) ∧ BufIn M J2 cap' (some (kb', ab')) d') := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  rcases hX with ⟨h1, rfl, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ : kb = kb' ∧ ab = ab' := by simpa using h1
    refine .inl ⟨⟨hc, hc', hd', hab, j, hkb, List.getElem?_set_self hjl, fun i y hi hne => ?_⟩, h2⟩
    rw [List.getElem?_set_ne (Ne.symm hne)] at hi; exact hoth i y hi hne
  · refine .inr ⟨fun y hy => ?_, h2⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    by_cases hij : i = j
    · subst hij; rw [List.getElem?_set_self hjl] at hi; cases hi; exact h1
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hi; exact hoth i y hi hij

theorem dead_nil : ∀ a ∈ ([] : List Allocation), a.live = false := fun _ h => nomatch h
theorem dead_cons {x : Allocation} {l : List Allocation} (hx : x.live = false) (h : ∀ a ∈ l, a.live = false) : ∀ a ∈ x :: l, a.live = false :=
  fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (h a)
theorem dead_append {l m : List Allocation} (h : ∀ a ∈ l, a.live = false) (h' : ∀ a ∈ m, a.live = false) : ∀ a ∈ l ++ m, a.live = false :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

/-- All of these allocations are dead: single ones, and the ones that calls left. -/
macro "all_dead" : tactic => `(tactic| repeat' first
  | exact dead_nil
  | assumption
  | exact fun a ha => ((by assumption : ∀ a ∈ _, a.live = false ∧ a.kind = AllocationKind.Stack) a ha).1
  | refine dead_cons rfl ?_
  | refine dead_append ?_ ?_)

/-- The allocations behind a slice that is not empty, with its first digit and the bytes of the others named: `omega` and the executor read
lengths, not the digits. -/
theorem SliceOf.cons {A : List Allocation} {a : Nat} {l : List Nat} {j : Nat} {q : Int} (h : SliceOf A (a :: l) (j, q)) :
    ∃ (sa : Int) (als : Align) (kd : AllocationKind) (dl D dr : Bytes), q = sa + dl.length ∧ D.length = l.length ∧ l.length < 9223372036854775807 ∧
      LocalAddr sa 1 (dl.length + 1 + (D ++ dr).length) ∧ A[j]? = some ⟨(dl ++ [byteOf a] ++ (D ++ dr)).toArray, sa, als, kd, true, ()⟩ := by
  obtain ⟨-, -, h3, h4⟩ := h
  obtain ⟨sa, als, kd, dl, dr, e1, e2, e3⟩ := h4 (by simp)
  refine ⟨sa, als, kd, dl, l.map dig, dr, e2, by simp, by simp only [List.length_cons] at h3; omega, ?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := e3
    refine ⟨f1, f2, ?_⟩
    simp only [List.length_append, List.length_map, List.length_cons] at f3 ⊢; omega
  · rw [e1]; simp [dig]

/-- `AddExit` from the bytes of the returned header. -/
theorem AddExit.of_bytes {pre : List Allocation} {r : Nat} {raddr : Int} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)} {nb : BbName}
    {out : String} {R : List Nat} {s : Nat} {m : Machine BasicMemory} {p : Option (Nat × Int)} {cap : Nat} {d : Bytes} {junk : List Allocation}
    {accs : List Access} {chs : Nat} {bs : Array (AbstractByte BasicProvenance)} (hs : 32 * R.length + s ≤ 18446744073709551616)
    (h1 : R.length ≤ cap) (h2 : d.take R.length = R.map dig) (h3 : BufIn pre.length junk cap p d)
    (hm : m = soloMachine prog gp fp vp (pre.set r ⟨bs, raddr, 8, .Stack, true, ()⟩ ++ junk) accs ({ cf with next_block := nb, next_stmt := 0 } :: callers) out chs)
    (hbs : bs = (vecHdr cap (vecPtr 1 p) R.length).toArray) : AddExit prog gp fp vp pre r raddr cf callers nb out R s m :=
  ⟨hs, p, cap, d, junk, accs, chs, h1, h2, h3, by rw [hm, hbs]⟩

end

end MiniRust.VGTest.VE0045
