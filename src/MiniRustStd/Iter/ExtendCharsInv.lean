import MiniRustStd.Bundles.Chars
import MiniRustStd.Common
import MiniRustTools.Closures.RefClone

/-!
# `Vec::<char>::extend_desugared(chars)`: the loop invariant

The machine at the loop head (`ExtHead`), before the write of a character (`ExtMid`) and after the return (`ExtExit`). The proof is in
`Iter/ExtendCharsNext.lean`, `Iter/ExtendCharsGrow.lean`, `Iter/ExtendCharsWrite.lean`, `Iter/ExtendCharsEnter.lean` and `Iter/ExtendChars.lean`.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign MiniRust.Simps.Prefix MiniRust.Simps.Payload

theorem typedBytes_ascii {v : Int} (h0 : 0 ≤ v) (h1 : v < 128) :
    TypedBytes (.Int ⟨.Unsigned, 4⟩) (.Int v) [.Init (UInt8.ofNat v.toNat) none, .Init 0 none, .Init 0 none, .Init 0 none] := by
  minirust_typed_bytes

/-- A slot whose bytes the postcondition does not name, only their number. -/
theorem slot_size {A : List Allocation} {i n al : Nat} {a : Int} {w : Array (AbstractByte BasicProvenance)}
    (h : A[i]? = some ⟨w, a, al, .Stack, true, ()⟩) (hw : w.size = n) :
    ∃ w : Array (AbstractByte BasicProvenance), w.size = n ∧ A[i]? = some ⟨w, a, al, .Stack, true, ()⟩ := ⟨w, hw, h⟩

/-- The bytes of a string of ASCII characters. -/
def asciiBytes (cs : List Int) : Bytes := cs.map fun v => .Init (UInt8.ofNat (v.toNat % 256)) none

/-- The bytes of a buffer of `char`s. -/
def charsBytes (cs : List Int) : Bytes := cs.flatMap u32Bytes

/-- `extend_desugared`'s frame at its loop head (block 1). -/
def extFrame (ns : ExtendChars.Names) (k : Nat) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := ExtendChars.Vec_extend_desugared ns
    locals := [(⟨0⟩, ⟨a0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨a1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨32⟩, ⟨a32, some (⟨k + 5⟩, ())⟩), (⟨34⟩, ⟨a34, some (⟨k + 6⟩, ())⟩), (⟨35⟩, ⟨a35, some (⟨k + 7⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩, next_stmt := 0, extra := () }

/-- `extend_desugared`'s frame before it writes the character (block 11). -/
def extFrameMid (ns : ExtendChars.Names) (k i4 i7 i8 i10 i11 : Nat) (a0 a1 a2 a3 a6 a32 a34 a35 a4 a7 a8 a10 a11 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) :
    StackFrame BasicMemory :=
  { func := ExtendChars.Vec_extend_desugared ns
    locals := [(⟨0⟩, ⟨a0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨a1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨a2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨a3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨32⟩, ⟨a32, some (⟨k + 5⟩, ())⟩), (⟨34⟩, ⟨a34, some (⟨k + 6⟩, ())⟩), (⟨35⟩, ⟨a35, some (⟨k + 7⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨i4⟩, ())⟩), (⟨7⟩, ⟨a7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨a8, some (⟨i8⟩, ())⟩), (⟨10⟩, ⟨a10, some (⟨i10⟩, ())⟩), (⟨11⟩, ⟨a11, some (⟨i11⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨11⟩, next_stmt := 0, extra := () }

/-- The addresses of the locals at the loop head. -/
structure ExtAddrs (a0 a1 a2 a3 a6 a32 a34 a35 : Int) : Prop where
  ha0 : LocalAddr a0 1 0
  ha1 : LocalAddr a1 8 8
  ha2 : LocalAddr a2 8 16
  ha3 : LocalAddr a3 1 0
  ha6 : LocalAddr a6 8 8
  ha32 : LocalAddr a32 1 0
  ha34 : LocalAddr a34 1 0
  ha35 : LocalAddr a35 1 1

/-- The addresses of the locals of one round. -/
structure ExtAddrs2 (a4 a7 a8 a10 a11 : Int) : Prop where
  ha4 : LocalAddr a4 4 4
  ha7 : LocalAddr a7 4 4
  ha8 : LocalAddr a8 8 8
  ha10 : LocalAddr a10 1 0
  ha11 : LocalAddr a11 1 1

/-- The `Vec` that the loop fills: its header in allocation `kv`, its buffer `d` in allocation `kb`, which is the first buffer `kb0` or a
new one (then `kb0` is freed). `ids`: the heap allocations that the function made. All other allocations below `k` are the caller's. -/
structure ExtVec (pre A : List Allocation) (k kv kb0 : Nat) (av : Int) (kd : AllocationKind) (cap len kb : Nat) (ab : Int) (d : Bytes)
    (ids : List Nat) : Prop where
  hpre : ∀ i < k, i ≠ kv → i ≠ kb0 → A[i]? = pre[i]?
  hv : A[kv]? = some ⟨(vecHdr cap (ptrBytes kb ab) len).toArray, av, 8, kd, true, ()⟩
  hB : A[kb]? = some ⟨d.toArray, ab, 4, .Heap, true, ()⟩
  hdl : d.length = 4 * cap
  hab : LocalAddr ab 4 (4 * cap)
  hkb : kb = kb0 ∨ (k ≤ kb ∧ kb ∈ ids ∧ ∃ b, A[kb0]? = some b ∧ b.live = false ∧ b.kind = .Heap)
  hkbl : kb < A.length
  hidk : ∀ i ∈ ids, k ≤ i
  hids : ∀ i ∈ ids, i ≠ kb → ∃ b, A[i]? = some b ∧ b.live = false ∧ b.kind = .Heap

/-- The locals that every round leaves, with the iterator: the string's bytes from `sp` to `se`. -/
structure ExtSlots (A : List Allocation) (k kv ks : Nat) (av sp se : Int) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) : Prop where
  h0 : A[k]? = some ⟨#[], a0, 1, .Stack, true, ()⟩
  h1 : A[k + 1]? = some ⟨(ptrBytes kv av).toArray, a1, 8, .Stack, true, ()⟩
  h2 : A[k + 2]? = some ⟨(ptrBytes ks sp ++ ptrBytes ks se).toArray, a2, 8, .Stack, true, ()⟩
  h3 : A[k + 3]? = some ⟨#[], a3, 1, .Stack, true, ()⟩
  h6 : RetSlot A (k + 4) a6 8 8
  h32 : A[k + 5]? = some ⟨#[], a32, 1, .Stack, true, ()⟩
  h34 : A[k + 6]? = some ⟨#[], a34, 1, .Stack, true, ()⟩

def extSlots (k : Nat) : List Nat := [k, k + 1, k + 2, k + 3, k + 4, k + 5, k + 6, k + 7]

/-- The machine at the loop head. -/
def ExtHead (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendChars.Names) (pre : List Allocation) (k kv kb0 ks : Nat) (av : Int)
    (kd : AllocationKind) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (sp se : Int) (cap len : Nat) (D : Bytes)
    (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c kb : Nat) (ab : Int) (d : Bytes) (ids : List Nat),
    m = soloMachine prog gp fp vp A acc (extFrame ns k a0 a1 a2 a3 a6 a32 a34 a35 nb ub r raddr :: cf :: callers) out c ∧
    k + 7 < A.length ∧ (kb = kb0 ∨ k + 7 < kb) ∧ d.take (4 * len) = D ∧
    ExtVec pre A k kv kb0 av kd cap len kb ab d ids ∧ ExtSlots A k kv ks av sp se a0 a1 a2 a3 a6 a32 a34 a35 ∧
    A[k + 7]? = some ⟨#[.Init 0 none], a35, 1, .Stack, true, ()⟩ ∧
    NewBut k (extSlots k) ids A

/-- The machine before the character `v` is written: the capacity suffices. -/
def ExtMid (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : ExtendChars.Names) (pre : List Allocation) (k kv kb0 ks : Nat) (av : Int)
    (kd : AllocationKind) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) (out : String) (a0 a1 a2 a3 a6 a32 a34 a35 : Int) (sp se : Int) (cap len : Nat) (D : Bytes) (v : Int)
    (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c kb : Nat) (ab : Int) (d : Bytes) (ids : List Nat) (i4 i7 i8 i10 i11 : Nat) (a4 a7 a8 a10 a11 : Int),
    m = soloMachine prog gp fp vp A acc (extFrameMid ns k i4 i7 i8 i10 i11 a0 a1 a2 a3 a6 a32 a34 a35 a4 a7 a8 a10 a11 nb ub r raddr :: cf :: callers) out c ∧
    ExtAddrs2 a4 a7 a8 a10 a11 ∧ (k + 7 < i4 ∧ i4 < i7 ∧ i7 < i8 ∧ i8 < i10 ∧ i10 < i11 ∧ i11 < A.length) ∧
    (kb = kb0 ∨ (k + 7 < kb ∧ kb < i4) ∨ i11 < kb) ∧
    len < cap ∧ d.take (4 * len) = D ∧
    ExtVec pre A k kv kb0 av kd cap len kb ab d ids ∧ ExtSlots A k kv ks av sp se a0 a1 a2 a3 a6 a32 a34 a35 ∧
    A[k + 7]? = some ⟨#[.Init 1 none], a35, 1, .Stack, true, ()⟩ ∧
    (∃ w, w.size = 4 ∧ A[i4]? = some ⟨w, a4, 4, .Stack, true, ()⟩) ∧
    A[i7]? = some ⟨(u32Bytes v).toArray, a7, 4, .Stack, true, ()⟩ ∧
    A[i8]? = some ⟨u64Bytes len, a8, 8, .Stack, true, ()⟩ ∧
    A[i10]? = some ⟨#[], a10, 1, .Stack, true, ()⟩ ∧
    (∃ w, w.size = 1 ∧ A[i11]? = some ⟨w, a11, 1, .Stack, true, ()⟩) ∧
    NewBut k (extSlots k ++ [i4, i7, i8, i10, i11]) ids A

/-- The machine after the return: the `Vec` holds `len` characters. -/
def ExtExit (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (pre : List Allocation) (k kv kb0 : Nat) (av : Int)
    (kd : AllocationKind) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName)
    (out : String) (len N : Nat) (D : Bytes) (m : Machine BasicMemory) : Prop :=
  ∃ (A : List Allocation) (acc : List Access) (c cap kb : Nat) (ab : Int) (d : Bytes) (ids : List Nat),
    m = soloMachine prog gp fp vp A acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c ∧
    k ≤ A.length ∧ len ≤ cap ∧ cap ≤ 2 * N + 4 ∧ d.take (4 * len) = D ∧ ExtVec pre A k kv kb0 av kd cap len kb ab d ids ∧ NewBut k [] ids A

/-- A dead heap allocation is none of the allocations written since: they were live, or of a local. -/
theorem ne_of_dead {A : List Allocation} {i j : Nat} {a b : Allocation} (h : A[i]? = some a) (h1 : a.live = false ∧ a.kind = .Heap)
    (hj : A[j]? = some b) (hb : b.live = true) : j ≠ i := by
  rintro rfl
  rw [h] at hj
  cases hj
  rw [h1.1] at hb
  cases hb

set_option hygiene false in
/-- What the function kept of the `Vec`'s memory. -/
macro "ext_vec" : tactic => `(tactic| (
      constructor
      case hpre =>
        intro i hi hiv hib
        have hib' : i ≠ kb := by rcases hkbs () with h | h <;> omega
        minirust_lookup
        exact hpre i hi hiv hib
      case hdl => first | assumption | (simp; omega)
      case hab => assumption
      case hkbl => simp; omega
      case hidk => assumption))

set_option hygiene false in
/-- A freed allocation `i` that the function made earlier is none of its locals, so it is unchanged. -/
macro "ext_old" : tactic => `(tactic| (
      have n0 := ne_of_dead h3' h4' h0 rfl
      have n1 := ne_of_dead h3' h4' h1 rfl
      have n2 := ne_of_dead h3' h4' h2 rfl
      have n3 := ne_of_dead h3' h4' h3 rfl
      have n4 := ne_of_dead h3' h4' K6 rfl
      have n5 := ne_of_dead h3' h4' h32 rfl
      have n6 := ne_of_dead h3' h4' h34 rfl
      have n7 := ne_of_dead h3' h4' h35 rfl
      minirust_lookup
      exact h3'))

end MiniRust.Library
