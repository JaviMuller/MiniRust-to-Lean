import MiniRustLean.Library.StrContains
import MiniRustLean.Library.MemSwap
import MiniRustLean.Library.BundlesSlice
import MiniRustLean.Library.VecDropAny
import MiniRustLean.Library.VecToVec
import MiniRustLean.Proof.SliceRef

/-!
# `compare_bytes(a, b, n)`

What `==` of two slices calls (`Library/SliceEq.lean`): a loop that stops at the first difference. For any two byte buffers.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `core::intrinsics::compare_bytes(a, b, n)`.
minirust_library CompareBytes from "rust/slice2.json" fn 208

/-- `minirust_return_eq` at the exit of a loop: the exit's dead allocations taken apart. -/
local macro "minirust_return_junk" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    all_goals minirust_bytes_eq))

/-- What `compare_bytes` returns: 0 if the first `n` bytes agree, else -1 or 1 by the first difference. -/
def cmpBytes : List UInt8 → List UInt8 → Int
  | x :: xs, y :: ys => if x = y then cmpBytes xs ys else if x.toNat < y.toNat then -1 else 1
  | _, _ => 0

theorem cmpBytes_range : ∀ (xs ys : List UInt8), cmpBytes xs ys = 0 ∨ cmpBytes xs ys = -1 ∨ cmpBytes xs ys = 1
  | [], _ => .inl rfl
  | _ :: _, [] => .inl rfl
  | x :: xs, y :: ys => by
    rw [cmpBytes]; split
    · exact cmpBytes_range xs ys
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem cmpBytes_eq_zero : ∀ {xs ys : List UInt8}, xs.length = ys.length → (cmpBytes xs ys = 0 ↔ xs = ys)
  | [], [], _ => by simp [cmpBytes]
  | x :: xs, y :: ys, h => by
    have ih := cmpBytes_eq_zero (xs := xs) (ys := ys) (by simpa using h)
    rw [cmpBytes]; split
    · next e => subst e; rw [ih]; simp
    · next e => split <;> simp [e]

/-- `compare_bytes`'s frame at the head of its loop (block 1): the arguments at `x1`, `x2`, `x3`, the index at `a4`, the last bytes at `a5`, `a6`. -/
def cmpFrame (ns : CompareBytes.Names) (k r : Nat) (raddr x0 x1 x2 x3 a4 a5 a6 : Int) (nb : BbName) (ub : Option BbName) : StackFrame BasicMemory :=
  { func := CompareBytes.shim_CompareBytes ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 5⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 6⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its allocations there. -/
def cmpLocals (k1 : Nat) (p1 : Int) (k2 : Nat) (p2 : Int) (n : Int) (x0 x1 x2 x3 a4 a5 a6 : Int) (d4 d5 d6 : Array (AbstractByte BasicProvenance)) :
    List Allocation :=
  [⟨i32Bytes 0, x0, 4, .Stack, true, ()⟩, ⟨(ptrBytes k1 p1).toArray, x1, 8, .Stack, true, ()⟩, ⟨(ptrBytes k2 p2).toArray, x2, 8, .Stack, true, ()⟩,
   ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩, ⟨d4, a4, 8, .Stack, true, ()⟩, ⟨d5, a5, 1, .Stack, true, ()⟩, ⟨d6, a6, 1, .Stack, true, ()⟩]

-- The byte read is the first one behind a prefix of known length.
section
theorem natCast_lt_natCast (m n : Nat) : ((m : Int) < n) = (m < n) := by simp
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero
/-- **The loop**, by induction on the bytes left: `xl`, `yl` the bytes already compared. -/
theorem compareBytes_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CompareBytes.Names) (hb : CompareBytes.Body prog ns) (hp : CompareBytes.Ptrs fp ns)
    (r : Nat) (raddr x0 x1 x2 x3 a4 a5 a6 : Int)
    (hr : LocalAddr raddr 4 4) (h0 : LocalAddr x0 4 4) (h1 : LocalAddr x1 8 8) (h2 : LocalAddr x2 8 8) (h3 : LocalAddr x3 8 8)
    (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 1 1) (h6 : LocalAddr a6 1 1)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (pre : List Allocation) (hslot : RetSlot pre r raddr 4 4)
    (k1 : Nat) (h1a : Int) (al1 : Align) (kd1 : AllocationKind) (dl1 dr1 : List (AbstractByte BasicProvenance))
      (k2 : Nat) (h2a : Int) (al2 : Align) (kd2 : AllocationKind) (dl2 dr2 : List (AbstractByte BasicProvenance)) (n : Nat)
    (hah1 : LocalAddr h1a 1 (dl1.length + n + dr1.length)) (hah2 : LocalAddr h2a 1 (dl2.length + n + dr2.length))
    (hn : n < 9223372036854775808) (hr1 : k1 ≠ r) (hr2 : k2 ≠ r) :
    ∀ (xt yt xl yl : List UInt8) (d4 d5 d6 : Array (AbstractByte BasicProvenance)) (accs : List Access) (c : Nat),
      xl.length + xt.length = n → yl.length = xl.length → yt.length = xt.length →
      pre[k1]? = some ⟨(dl1 ++ strBytes (xl ++ xt) ++ dr1).toArray, h1a, al1, kd1, true, ()⟩ →
      pre[k2]? = some ⟨(dl2 ++ strBytes (yl ++ yt) ++ dr2).toArray, h2a, al2, kd2, true, ()⟩ →
      d4 = u64Bytes xl.length → d5.size = 1 → d6.size = 1 →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp pre r raddr 4 (i32Bytes (cmpBytes xt yt)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ cmpLocals k1 (h1a + dl1.length) k2 (h2a + dl2.length) n x0 x1 x2 x3 a4 a5 a6 d4 d5 d6) accs
          (cmpFrame ns pre.length r raddr x0 x1 x2 x3 a4 a5 a6 nb ub :: cf :: callers) out c) := by
  intro xt
  induction xt with
  | nil =>
    intro yt xl yl d4 d5 d6 accs c hlen hl2 ht2 hX hY hd4 hd5 hd6
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, hrl, hS, hS'⟩ := hslot.elim4
    subst hd4
    obtain ⟨l5⟩ := d5
    obtain ⟨z5, rfl⟩ := List.length_eq_one_iff.mp hd5
    obtain ⟨l6⟩ := d6
    obtain ⟨z6, rfl⟩ := List.length_eq_one_iff.mp hd6
    obtain rfl : yt = [] := List.length_eq_zero_iff.mp ht2
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at *
    subst hlen
    clear hX hY
    simp only [cmpBytes]
    minirust_facts
    simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24
    all_goals minirust_return_junk
  | cons x xt ih =>
    intro yt xl yl d4 d5 d6 accs c hlen hl2 ht2 hX hY hd4 hd5 hd6
    rcases yt with _ | ⟨y, yt⟩
    · simp at ht2
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, hrl, hS, hS'⟩ := hslot.elim4
    subst hd4
    obtain ⟨l5⟩ := d5
    obtain ⟨z5, rfl⟩ := List.length_eq_one_iff.mp hd5
    obtain ⟨l6⟩ := d6
    obtain ⟨z6, rfl⟩ := List.length_eq_one_iff.mp hd6
    obtain ⟨L1, hL1⟩ : ∃ L, L = dl1 ++ strBytes xl := ⟨_, rfl⟩
    obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = strBytes xt ++ dr1 := ⟨_, rfl⟩
    have hD1 : dl1 ++ strBytes (xl ++ x :: xt) ++ dr1 = L1 ++ [.Init x none] ++ Q1 := by simp [hL1, hQ1, strBytes]
    have hLl1 : L1.length = dl1.length + xl.length := by simp [hL1, strBytes]
    have hQl1 : Q1.length = xt.length + dr1.length := by simp [hQ1, strBytes]
    obtain ⟨L2, hL2⟩ : ∃ L, L = dl2 ++ strBytes yl := ⟨_, rfl⟩
    obtain ⟨Q2, hQ2⟩ : ∃ Q, Q = strBytes yt ++ dr2 := ⟨_, rfl⟩
    have hD2 : dl2 ++ strBytes (yl ++ y :: yt) ++ dr2 = L2 ++ [.Init y none] ++ Q2 := by simp [hL2, hQ2, strBytes]
    have hLl2 : L2.length = dl2.length + xl.length := by simp [hL2, strBytes, hl2]
    simp only [List.length_cons] at hlen ht2
    have hQl2 : Q2.length = xt.length + dr2.length := by simp [hQ2, strBytes]; omega
    have hX0 := hX
    have hY0 := hY
    rw [hD1] at hX
    rw [hD2] at hY
    have hk1 := List.lt_length_of_getElem?_some hX
    have hk2 := List.lt_length_of_getElem?_some hY
    have hX1 : Unit → _ := fun _ => hX0
    have hY1 : Unit → _ := fun _ => hY0
    clear hX0 hY0 hL1 hQ1 hD1 hL2 hQ2 hD2
    have hx1 : (x.toNat : Int) < 256 := by have := x.toNat_lt; omega
    have hy1 : (y.toNat : Int) < 256 := by have := y.toNat_lt; omega
    by_cases hxy : x = y
    · subst hxy
      rw [cmpBytes, if_pos rfl]
      have ih := ih yt (xl ++ [x]) (yl ++ [x])
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at ih
      have ih1 : Unit → _ := fun _ => ih
      clear ih
      minirust_facts
      simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
      minirust_steps_to_block 1 0
      try simp only [List.append_assoc, List.cons_append] at ⊢
      have ih := ih1 ()
      refine ih _ _ _ _ _ (by omega) (by omega) (by omega) (by simpa only [List.append_assoc] using hX1 ()) (by simpa only [List.append_assoc] using hY1 ()) ?h4 rfl rfl
      minirust_bytes_eq
    · rw [cmpBytes, if_neg hxy]
      clear ih hX1 hY1
      have hbn : x.toNat ≠ y.toNat := fun e => hxy (UInt8.toNat_inj.mp e)
      have hbi : (x.toNat : Int) ≠ y.toNat := by omega
      by_cases hlt : x.toNat < y.toNat
      · rw [if_pos hlt]
        have hlt' : (x.toNat : Int) < y.toNat := by omega
        minirust_facts
        simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
        minirust_run 24
        all_goals minirust_return_junk
      · rw [if_neg hlt]
        have hlt' : ¬ (x.toNat : Int) < y.toNat := by omega
        minirust_facts
        simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
        minirust_run 24
        all_goals minirust_return_junk
end

/-- **`compare_bytes(a, b, n)`** of `n` initialized bytes at any place of any allocations. -/
theorem compareBytes_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : CompareBytes.Names) (hb : CompareBytes.Body prog ns) (hp : CompareBytes.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (k1 : Nat) (h1a : Int) (al1 : Align) (kd1 : AllocationKind) (dl1 dr1 : List (AbstractByte BasicProvenance))
      (k2 : Nat) (h2a : Int) (al2 : Align) (kd2 : AllocationKind) (dl2 dr2 : List (AbstractByte BasicProvenance))
      (xs ys : List UInt8) (n : Int),
      pre.length = k →
      RetSlot pre r raddr 4 4 →
      LocalAddr raddr 4 4 →
      LocalAddr x0 4 4 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      pre[k1]? = some ⟨(dl1 ++ strBytes xs ++ dr1).toArray, h1a, al1, kd1, true, ()⟩ →
      LocalAddr h1a 1 (dl1.length + xs.length + dr1.length) →
      k1 ≠ r →
      pre[k2]? = some ⟨(dl2 ++ strBytes ys ++ dr2).toArray, h2a, al2, kd2, true, ()⟩ →
      LocalAddr h2a 1 (dl2.length + ys.length + dr2.length) →
      k2 ≠ r →
      n = xs.length →
      ys.length = xs.length →
      xs.length < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 4 (i32Bytes (cmpBytes xs ys)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 4 .Uninit, x0, 4, .Stack, true, ()⟩, ⟨(ptrBytes k1 (h1a + dl1.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes k2 (h2a + dl2.length)).toArray, x2, 8, .Stack, true, ()⟩, ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩])
          acc ({ func := CompareBytes.shim_CompareBytes ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨0⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out k1 h1a al1 kd1 dl1 dr1 k2 h2a al2 kd2 dl2 dr2 xs ys n hk hslot hr h0 h1 h2 h3 g1 g2 g3 g4 g5 g6 g7 g8 g9
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, hrl, hR, hR'⟩ := hslot.elim4
  have hn0 : 0 ≤ n := by omega
  have hn1 : n < 9223372036854775808 := by omega
  minirust_facts
  simp only [cmpFrame, cmpLocals, callFrame0, callFrame1, callFrame2, soloMachine, vecPtr, vecPtrAt, vecAddr, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, layoutBytes, alignBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
  minirust_steps_to_block 1 0
  skip
  subst g7
  refine compareBytes_loop o prog gp fp vp ns hb0 hp0 r raddr _ _ _ _ _ _ _ hr h0 h1 h2 h3 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    cf callers nb ub out pre hslot k1 h1a al1 kd1 dl1 dr1 k2 h2a al2 kd2 dl2 dr2 xs.length g2 (g8 ▸ g5) g9 g3 g6 xs ys [] [] _ _ _ _ _
    (by simp) rfl g8 g1 g4 ?_ (by rfl) (by rfl)
  minirust_bytes_eq

end MiniRust.Library
