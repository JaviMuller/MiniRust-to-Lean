import MiniRustLean.Library.BundlesInt

/-!
# `str::contains::<char>`, for an ASCII character and a short string

`"AEIOU".contains(c)`: `<char as Pattern>::is_contained_in` takes the bytes of the string and, for a character below 128,
searches them with `memchr`, which for fewer than 16 bytes is a loop over them (`memchr_naive`, a summary of its own). The other
paths (`encode_utf8` and the search of a substring for a larger character, `memchr_aligned` for a longer string) are in the
program but not executed; the bundle leaves their functions out. Bundles from `rust/str.rs`.

**Lake does not track the `.json` files:** after regenerating one, `touch` this file.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist

-- `core::slice::memchr::memchr_naive`: the loop over a short slice.
minirust_library MemchrNaive from "rust/str.json" fn 41
-- `str::contains::<char>` and what it calls, without the paths of a character above ASCII (`encode_utf8`, `<&str as
-- Pattern>::is_contained_in`) and of 16 bytes or more (`memchr_aligned`).
minirust_generic_library StrContains from "rust/str.json" fn 2 uses MemchrNaive leaving 7, 8, 42

/-- An array of 8 bytes, its bytes variables. -/
theorem bytes_size8 {d : Array (AbstractByte BasicProvenance)} (h : d.size = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, d = #[b0, b1, b2, b3, b4, b5, b6, b7] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- `minirust_return_eq` at the exit of a loop: the exit's dead allocations taken apart (`minirust_junk_parts`), with those of
the earlier iterations by assumption. -/
local macro "minirust_return_junk" : tactic => `(tactic| (
    first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
    try minirust_exec
    apply CallExit.of_bytes
    on_goal 1 =>
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
    all_goals minirust_bytes_eq))

/-- The bytes of a `str` (or `[u8]`) in memory. -/
def strBytes (hs : List UInt8) : List (AbstractByte BasicProvenance) := hs.map fun b => .Init b none

/-- `memchr_naive`'s frame at the head of its loop (block 1): the arguments at `x1`, `x2`, the index at `a3`. -/
def memchrFrame (ns : MemchrNaive.Names) (k r : Nat) (raddr x0 x1 x2 a5 a14 a15 a17 a19 a21 a3 a4 : Int) (nb : BbName)
    (ub : Option BbName) : StackFrame BasicMemory :=
  { func := MemchrNaive.memchr_memchr_naive ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨5⟩, ⟨a5, some (⟨k + 3⟩, ())⟩), (⟨14⟩, ⟨a14, some (⟨k + 4⟩, ())⟩), (⟨15⟩, ⟨a15, some (⟨k + 5⟩, ())⟩),
      (⟨17⟩, ⟨a17, some (⟨k + 6⟩, ())⟩), (⟨19⟩, ⟨a19, some (⟨k + 7⟩, ())⟩), (⟨21⟩, ⟨a21, some (⟨k + 8⟩, ())⟩),
      (⟨3⟩, ⟨a3, some (⟨k + 9⟩, ())⟩), (⟨4⟩, ⟨a4, some (⟨k + 10⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its allocations there: `d3` the index, `d14` and `d15` hold the last iteration's length and comparison. -/
def memchrLocals (x : UInt8) (kh : Nat) (p : Int) (n : Int) (x0 x1 x2 a5 a14 a15 a17 a19 a21 a3 a4 : Int)
    (d3 d14 d15 : Array (AbstractByte BasicProvenance)) : List Allocation :=
  [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨#[.Init x none], x1, 1, .Stack, true, ()⟩,
   ⟨(ptrBytes kh p ++ (u64Bytes n).toList).toArray, x2, 8, .Stack, true, ()⟩, ⟨#[], a5, 1, .Stack, true, ()⟩,
   ⟨d14, a14, 8, .Stack, true, ()⟩, ⟨d15, a15, 1, .Stack, true, ()⟩, ⟨#[], a17, 1, .Stack, true, ()⟩,
   ⟨#[], a19, 1, .Stack, true, ()⟩, ⟨#[], a21, 1, .Stack, true, ()⟩, ⟨d3, a3, 8, .Stack, true, ()⟩,
   ⟨#[], a4, 1, .Stack, true, ()⟩]

/-- The index `memchr` returns. -/
def memchrIdx (x : UInt8) (hs : List UInt8) : Option Int := (hs.findIdx? (· == x)).map fun i => (i : Int)

theorem memchrIdx_hit {x : UInt8} {hl hr : List UInt8} (h : ∀ b ∈ hl, b ≠ x) :
    memchrIdx x (hl ++ x :: hr) = some (hl.length : Int) := by
  have : (hl ++ x :: hr).findIdx? (· == x) = some hl.length := by
    rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr (by simpa using h)]
    simp [List.findIdx?_cons]
  rw [memchrIdx, this]; rfl

theorem memchrIdx_mem {x : UInt8} {hs : List UInt8} (h : x ∈ hs) :
    ∃ i, memchrIdx x hs = some i ∧ 0 ≤ i ∧ i < hs.length := by
  obtain ⟨n, hn⟩ : ∃ n, hs.findIdx? (· == x) = some n := by
    rcases he : hs.findIdx? (· == x) with _ | n
    · rw [List.findIdx?_eq_none_iff] at he; simpa using he x h
    · exact ⟨n, rfl⟩
  have := (List.findIdx?_eq_some_iff_getElem.mp hn).1
  exact ⟨n, by rw [memchrIdx, hn]; rfl, by omega, by omega⟩

theorem memchrIdx_miss {x : UInt8} {hl : List UInt8} (h : ∀ b ∈ hl, b ≠ x) : memchrIdx x hl = none := by
  rw [memchrIdx, List.findIdx?_eq_none_iff.mpr (by simpa using h)]; rfl

-- The byte read is the first one after a prefix `L` of known length, and its value is not negative.
section
theorem natCast_lt_zero (n : Nat) : ((n : Int) < 0) = False := by simp
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero
/-- **The loop**, by induction on the bytes left: `hl` the bytes already compared. -/
theorem memchrNaive_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MemchrNaive.Names) (hb : MemchrNaive.Body prog ns) (hp : MemchrNaive.Ptrs fp ns) (x : UInt8)
    (r : Nat) (raddr x0 x1 x2 a5 a14 a15 a17 a19 a21 a3 a4 : Int)
    (hr : LocalAddr raddr 8 16) (h0 : LocalAddr x0 8 16) (h1 : LocalAddr x1 1 1) (h2 : LocalAddr x2 8 16) (h5 : LocalAddr a5 1 0)
    (h14 : LocalAddr a14 8 8) (h15 : LocalAddr a15 1 1) (h17 : LocalAddr a17 1 0) (h19 : LocalAddr a19 1 0)
    (h21 : LocalAddr a21 1 0) (h3 : LocalAddr a3 8 8) (h4 : LocalAddr a4 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName)
    (out : String) (pre : List Allocation) (hslot : RetSlot pre r raddr 16 8)
    (kh : Nat) (ah : Int) (alh : Align) (kdh : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (n : Nat)
    (hah : LocalAddr ah 1 (dl.length + n + dr.length)) (hn : n < 9223372036854775808) (hrh : kh ≠ r) :
    ∀ (ht hl : List UInt8) (d3 d14 d15 : Array (AbstractByte BasicProvenance)) (junk : List Allocation) (accs : List Access) (c : Nat),
      hl.length + ht.length = n → (∀ b ∈ hl, b ≠ x) →
      pre[kh]? = some ⟨(dl ++ strBytes (hl ++ ht) ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      d3 = u64Bytes hl.length → d14.size = 8 → d15.size = 1 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp pre r raddr 8 (optU64Bytes (memchrIdx x (hl ++ ht))) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (memchrLocals x kh (ah + dl.length) n x0 x1 x2 a5 a14 a15 a17 a19 a21 a3 a4 d3 d14 d15 ++ junk)) accs
          (memchrFrame ns pre.length r raddr x0 x1 x2 a5 a14 a15 a17 a19 a21 a3 a4 nb ub :: cf :: callers) out c) := by
  intro ht
  induction ht with
  | nil =>
    intro hl
    intro d3 d14 d15 junk accs c hlen hne hX hd3 hd14 hd15 hj
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hS, hS'⟩ := hslot.elim16
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := bytes_size8 hd14
    subst hd3
    obtain ⟨l15⟩ := d15
    obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp hd15
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at *
    subst hlen
    rw [memchrIdx_miss hne]
    have hsl : (strBytes hl).length = hl.length := by simp [strBytes]
    generalize strBytes hl = S at *
    minirust_facts
    simp only [memchrFrame, memchrLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
      List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.toList_toArray, List.append_assoc] at ⊢
    minirust_run 24
    all_goals minirust_return_junk
  | cons b ht ih =>
    intro hl
    intro d3 d14 d15 junk accs c hlen hne hX hd3 hd14 hd15 hj
    minirust_open hb hp
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hS, hS'⟩ := hslot.elim16
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := bytes_size8 hd14
    subst hd3
    obtain ⟨l15⟩ := d15
    obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp hd15
    obtain ⟨L, hL⟩ : ∃ L, L = dl ++ strBytes hl := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = strBytes ht ++ dr := ⟨_, rfl⟩
    have hD : dl ++ strBytes (hl ++ b :: ht) ++ dr = L ++ [.Init b none] ++ Q := by simp [hL, hQ, strBytes]
    have hLl : L.length = dl.length + hl.length := by simp [hL, strBytes]
    have hQl : Q.length = ht.length + dr.length := by simp [hQ, strBytes]
    have hX0 := hX
    rw [hD] at hX
    have hkh := List.lt_length_of_getElem?_some hX
    have hX1 : Unit → _ := fun _ => hX0
    clear hX0 hL hQ hD
    simp only [List.length_cons] at hlen
    by_cases hbx : b = x
    · subst hbx
      rw [memchrIdx_hit hne]
      clear ih hX1
      minirust_facts
      simp only [memchrFrame, memchrLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_run 24
      all_goals minirust_return_junk
    · have ih := ih (hl ++ [b])
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at ih
      have ih1 : Unit → _ := fun _ => ih
      clear ih
      have hbn : b.toNat ≠ x.toNat := fun e => hbx (UInt8.toNat_inj.mp e)
      have hbi : (b.toNat : Int) ≠ x.toNat := by omega
      have hb1 : (b.toNat : Int) < 256 := by have := b.toNat_lt; omega
      have hx1 : (x.toNat : Int) < 256 := by have := x.toNat_lt; omega
      minirust_facts
      simp only [memchrFrame, memchrLocals, callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
          List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.toList_toArray, List.append_assoc] at ⊢
      minirust_steps_to_block 1 0
      try simp only [List.append_assoc, List.cons_append] at ⊢
      have ih := ih1 ()
      refine ih _ _ _ (junk ++ _) _ _ (by omega) ?hne (by simpa only [List.append_assoc] using hX1 ()) ?h3 rfl rfl ?hj
      case hne =>
        intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact hne y h
        · rwa [List.mem_singleton.mp h]
      case h3 => minirust_bytes_eq
      case hj => minirust_junk_parts
end

/-- **`memchr_naive(x, text)`**, `text` any slice: the index of the first `x`. -/
theorem memchrNaive_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : MemchrNaive.Names) (hb : MemchrNaive.Body prog ns) (hp : MemchrNaive.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kh : Nat) (ah : Int) (alh : Align) (kdh : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (hs : List UInt8) (x : UInt8),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 1 1 →
      LocalAddr x2 8 16 →
      pre[kh]? = some ⟨(dl ++ strBytes hs ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      LocalAddr ah 1 (dl.length + hs.length + dr.length) →
      kh ≠ r →
      hs.length < 9223372036854775808 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (optU64Bytes (memchrIdx x hs)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨#[.Init x none], x1, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh (ah + dl.length) ++ (u64Bytes hs.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (MemchrNaive.memchr_memchr_naive ns) 9 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kh ah alh kdh dl dr hs x hk hslot hr h0 h1 h2 g0 g1 g2 g3
  subst hk
  have hb0 := hb
  have hp0 := hp
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hsl : (strBytes hs).length = hs.length := by simp [strBytes]
  by_cases hz : hs = []
  · subst hz
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    skip
    refine memchrNaive_loop o prog gp fp vp ns hb0 hp0 x r raddr _ _ _ _ _ _ _ _ _ _ _
      hr h0 h1 h2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      cf callers nb ub out pre hslot kh ah alh kdh dl dr ([] : List UInt8).length g1 g3 g2 [] [] _ _ _ [] _ _ (by simp) (by simp) g0 ?_ (by rfl) (by rfl) (by simp)
    minirust_bytes_eq
  · have hpos : 0 < hs.length := List.length_pos_iff.mpr hz
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_steps_to_block 1 0
    skip
    refine memchrNaive_loop o prog gp fp vp ns hb0 hp0 x r raddr _ _ _ _ _ _ _ _ _ _ _
      hr h0 h1 h2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      cf callers nb ub out pre hslot kh ah alh kdh dl dr hs.length g1 g3 g2 hs [] _ _ _ [] _ _ (by simp) (by simp) g0 ?_ (by rfl) (by rfl) (by simp)
    minirust_bytes_eq

/-- **`str::contains(c)`** for a character `c` below 128 and a string of fewer than 16 bytes, at any place of any allocation (a string
literal is a global): whether its bytes have `c`. -/
theorem strContains_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StrContains.Names) (hb : StrContains.Body prog ns) (hp : StrContains.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kh : Nat) (ah : Int) (alh : Align) (kdh : AllocationKind) (dl dr : List (AbstractByte BasicProvenance)) (hs : List UInt8) (ch : Nat),
      pre.length = k →
      RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 →
      LocalAddr x0 1 1 →
      LocalAddr x1 8 16 →
      LocalAddr x2 4 4 →
      pre[kh]? = some ⟨(dl ++ strBytes hs ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      LocalAddr ah 1 (dl.length + hs.length + dr.length) →
      kh ≠ r →
      hs.length < 16 →
      ch < 128 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if UInt8.ofNat ch ∈ hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh (ah + dl.length) ++ (u64Bytes hs.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes ch, x2, 4, .Stack, true, ()⟩])
          acc (callFrame2 (StrContains.str_contains ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kh ah alh kdh dl dr hs ch hk hslot hr h0 h1 h2 g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  have hsl : (strBytes hs).length = hs.length := by simp [strBytes]
  by_cases hz : hs = []
  · subst hz
    have hi : memchrIdx (UInt8.ofNat ch) [] = none := rfl
    rw [if_neg (by simp)]
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => memchrNaive_summary o prog gp fp vp ns.MemchrNaive h_MemchrNaive p_MemchrNaive
      pre k r raddr x0 x1 x2 acc cf callers nb ub c out kh ah alh kdh dl dr [] (UInt8.ofNat ch)
    have hb8 : u64Bytes (([] : List UInt8).length : Int) = #[.Init (UInt8.ofNat ([] : List UInt8).length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    simp only [hb8] at hC
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_call_at [MemchrNaive.memchr_memchr_naive] hC entering 3
    rw [hi]
    simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_run 24
    all_goals minirust_return_junk
  · have hpos : 0 < hs.length := List.length_pos_iff.mpr hz
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => memchrNaive_summary o prog gp fp vp ns.MemchrNaive h_MemchrNaive p_MemchrNaive
      pre k r raddr x0 x1 x2 acc cf callers nb ub c out kh ah alh kdh dl dr hs (UInt8.ofNat ch)
    have hb8 : u64Bytes ((hs : List UInt8).length : Int) = #[.Init (UInt8.ofNat (hs : List UInt8).length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    simp only [hb8] at hC
    minirust_facts
    simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.toList_toArray, List.append_assoc] at ⊢
    minirust_call_at [MemchrNaive.memchr_memchr_naive] hC entering 3
    by_cases hm : UInt8.ofNat ch ∈ hs
    · obtain ⟨i, hi, hi0, hi1⟩ := memchrIdx_mem hm
      rw [if_pos hm]
      rw [hi]
      simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
      minirust_run 24
      all_goals minirust_return_junk
    · have hi := memchrIdx_miss (x := UInt8.ofNat ch) (hl := hs) (fun b hb e => hm (e ▸ hb))
      rw [if_neg hm]
      rw [hi]
      simp only [optU64Bytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append] at ⊢
      minirust_run 24
      all_goals minirust_return_junk

end MiniRust.Library
