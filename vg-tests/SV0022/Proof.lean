import Problems.SV0022.Problem
import Problems.SV0022.rust.Impl
import VGRustAdapterEntry
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Frontend.TypesElab
import MiniRustLean.Library.IntOps2
import MiniRustLean.Proof.Compose
import MiniRustLean.Proof.Recursive
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Frontend.Elab

/-! SV-0022's `Impl.Correct` for `rust/order_compute.rs` (a test of the proof tools, as `vg-tests/CL0159/Proof.lean`, which says how to
check it): the multiplicative order of `n` modulo `m` in `u64` arithmetic, eight functions of which five are recursive. One theorem per
path of each function (`gcd_l0` … `order_y`), with what its inner calls return as hypotheses; inductions put them together
(`gcd_all` … `order_all`). That no product overflows is the binding's restriction (`orderOk`). -/

namespace MiniRust.VGTest.SV0022
open MiniRust MiniRust.Entry MiniRust.Library Problems.SV0022 Problems.SV0022.rust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

minirust_generic_library Order from "program.json" fn 3 leaving 11, 12, 13

/-- `v` is a `u64`. -/
def U (v : Int) : Prop := 0 ≤ v ∧ v < 18446744073709551616

/-- What a step that computes `x % y` on `u64`s asks. -/
theorem rem_facts (x y : Int) (h0 : 0 ≤ x) (h1 : x < 18446744073709551616) (hy : 0 < y) :
    x.tmod y = x % y ∧ 0 ≤ x.tdiv y ∧ x.tdiv y < 18446744073709551616 ∧ 0 ≤ x % y ∧ x % y < y := by
  refine ⟨Int.tmod_eq_emod_of_nonneg h0, Int.tdiv_nonneg h0 (by omega), ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hy⟩
  rw [Int.tdiv_eq_ediv_of_nonneg h0]; have := Int.ediv_le_self y h0; omega

/-- A call of `f` (entry block `b`) with the `u64` arguments `a1` returns the `u64` `v` (`Proof/Call.lean`'s call form). -/
def Ret1 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (b : Nat) (a1 v : Int) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 →
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes v) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a1, x1, 8, .Stack, true, ()⟩])
        acc ({ func := f
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨b⟩, next_stmt := 0, extra := () } :: cf :: callers) out c)

/-- A call of `f` (entry block `b`) with the `u64` arguments `a1`, `a2` returns the `u64` `v` (`Proof/Call.lean`'s call form). -/
def Ret2 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (b : Nat) (a1 a2 v : Int) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes v) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a1, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a2, x2, 8, .Stack, true, ()⟩])
        acc ({ func := f
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨b⟩, next_stmt := 0, extra := () } :: cf :: callers) out c)

/-- A call of `f` (entry block `b`) with the `u64` arguments `a1`, `a2`, `a3` returns the `u64` `v` (`Proof/Call.lean`'s call form). -/
def Ret3 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (b : Nat) (a1 a2 a3 v : Int) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 →
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes v) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a1, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a2, x2, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a3, x3, 8, .Stack, true, ()⟩])
        acc ({ func := f
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨b⟩, next_stmt := 0, extra := () } :: cf :: callers) out c)

/-- A call of `f` (entry block `b`) with the `u64` arguments `a1`, `a2`, `a3`, `a4` returns the `u64` `v` (`Proof/Call.lean`'s call form). -/
def Ret4 (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (b : Nat) (a1 a2 a3 a4 v : Int) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access) (cf : StackFrame BasicMemory)
    (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 → LocalAddr x4 8 8 →
    Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes v) cf callers nb out) (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a1, x1, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a2, x2, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a3, x3, 8, .Stack, true, ()⟩,
            ⟨u64Bytes a4, x4, 8, .Stack, true, ()⟩])
        acc ({ func := f
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨b⟩, next_stmt := 0, extra := () } :: cf :: callers) out c)

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Order.Names) (hb : Order.Body prog ns) (hp : Order.Ptrs fp ns)
include hb hp

/-- `gcd_compute(0, m)` -/
theorem gcd_l0 (m : Int) (u_m : U m) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 0 m m := by
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, 0)` -/
theorem gcd_r0 (n : Int) (u_n : U n) (h : 0 < n) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n 0 n := by
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, n)` -/
theorem gcd_eq (n : Int) (u_n : U n) (h : 0 < n) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n n n := by
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, m)`, both even -/
theorem gcd_ee (n m g : Int) (u_n : U n) (u_m : U m) (u_g : U g) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (en : n % 2 = 0) (em : m % 2 = 0) (hg : 2 * g < 18446744073709551616) (ih : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 (n / 2) (m / 2) g) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m (2 * g) := by
  unfold Ret2 at ih
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_gcd_compute] ih entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, m)`, `m` odd -/
theorem gcd_eo (n m g : Int) (u_n : U n) (u_m : U m) (u_g : U g) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (en : n % 2 = 0) (em : m % 2 = 1) (ih : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 (n / 2) m g) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m g := by
  unfold Ret2 at ih
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_gcd_compute] ih entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, m)`, `n` odd -/
theorem gcd_oe (n m g : Int) (u_n : U n) (u_m : U m) (u_g : U g) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (en : n % 2 = 1) (em : m % 2 = 0) (ih : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n (m / 2) g) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m g := by
  unfold Ret2 at ih
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_gcd_compute] ih entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, m)`, both odd, `n < m` -/
theorem gcd_lt (n m g : Int) (u_n : U n) (u_m : U m) (u_g : U g) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (en : n % 2 = 1) (em : m % 2 = 1) (hlt : n < m) (ih : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n (m - n) g) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m g := by
  unfold Ret2 at ih
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_gcd_compute] ih entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `gcd_compute(n, m)`, both odd, `m < n` -/
theorem gcd_gt (n m g : Int) (u_n : U n) (u_m : U m) (u_g : U g) (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) (en : n % 2 = 1) (em : m % 2 = 1) (hlt : m < n) (ih : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 (n - m) m g) :
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m g := by
  unfold Ret2 at ih
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_gcd_compute] ih entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `ordz_0(1)` -/
theorem ordz_1 (m : Int) (u_m : U m) (h : m = 1) :
    Ret1 o prog gp fp vp (Order.translation_ordz_0 ns) 4 m 1 := by
  unfold Ret1
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `ordz_0(m)`, `m ≠ 1` -/
theorem ordz_n (m : Int) (u_m : U m) (h : m ≠ 1) :
    Ret1 o prog gp fp vp (Order.translation_ordz_0 ns) 4 m 0 := by
  unfold Ret1
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `count_coprime(n, 0)` -/
theorem count_0 (n : Int) (u_n : U n) :
    Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n 0 0 := by
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `count_coprime(n, 1)` -/
theorem count_1 (n : Int) (u_n : U n) :
    Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n 1 1 := by
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `count_coprime(n, j)`, the last one coprime -/
theorem count_y (n j a g : Int) (u_n : U n) (u_j : U j) (u_a : U a) (u_g : U g) (hj : 1 < j) (ha : a + 1 < 18446744073709551616) (hg : g = 1) (ih : Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n (j - 1) a) (hgcd : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 j n g) :
    Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n j (a + 1) := by
  unfold Ret2 at ih
  unfold Ret2 at hgcd
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_j, u1_j⟩ := u_j
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_count_coprime] ih entering 3
  simp only [u64Bytes] at ⊢
  minirust_call_at [Order.translation_gcd_compute] hgcd entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `count_coprime(n, j)`, the last one not coprime -/
theorem count_n (n j a g : Int) (u_n : U n) (u_j : U j) (u_a : U a) (u_g : U g) (hj : 1 < j) (ha : a + 1 < 18446744073709551616) (hg : g ≠ 1) (ih : Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n (j - 1) a) (hgcd : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 j n g) :
    Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n j a := by
  unfold Ret2 at ih
  unfold Ret2 at hgcd
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_j, u1_j⟩ := u_j
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_count_coprime] ih entering 3
  simp only [u64Bytes] at ⊢
  minirust_call_at [Order.translation_gcd_compute] hgcd entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `phi_compute(n)` -/
theorem phi_1 (n v : Int) (u_n : U n) (u_v : U v) (h : Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n n v) :
    Ret1 o prog gp fp vp (Order.translation_phi_compute ns) 2 n v := by
  unfold Ret2 at h
  unfold Ret1
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr h0 h1
  subst hk
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_v, u1_v⟩ := u_v
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_count_coprime] h entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `exp_mod_step(b, 0, k, acc)` -/
theorem step_0 (b kk a : Int) (u_b : U b) (u_kk : U kk) (u_a : U a) (hk0 : 0 < kk) :
    Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 b 0 kk a (a % kk) := by
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_b, u1_b⟩ := u_b
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨t0, d0, e0, m0, l0⟩ := rem_facts a kk (by omega) (by omega) (by omega)
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `exp_mod_step(b, n, k, acc)`, `n` even -/
theorem step_e (b n kk a v : Int) (u_b : U b) (u_n : U n) (u_kk : U kk) (u_a : U a) (u_v : U v) (hk0 : 0 < kk) (hn : 0 < n) (en : n % 2 = 0) (hbb0 : 0 ≤ b * b) (hbb : b * b < 18446744073709551616) (ih : Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 (b * b % kk) (n / 2) kk a v) :
    Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 b n kk a v := by
  unfold Ret4 at ih
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_b, u1_b⟩ := u_b
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨u0_v, u1_v⟩ := u_v
  obtain ⟨t0, d0, e0, m0, l0⟩ := rem_facts (b * b) kk (by omega) (by omega) (by omega)
  rw [← t0] at ih
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_exp_mod_step] ih entering 5
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `exp_mod_step(b, n, k, acc)`, `n` odd -/
theorem step_o (b n kk a v : Int) (u_b : U b) (u_n : U n) (u_kk : U kk) (u_a : U a) (u_v : U v) (hk0 : 0 < kk) (hn : 0 < n) (en : n % 2 = 1) (hbb0 : 0 ≤ b * b) (hbb : b * b < 18446744073709551616) (hab0 : 0 ≤ a * b) (hab : a * b < 18446744073709551616) (ih : Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 (b * b % kk) (n / 2) kk (a * b % kk) v) :
    Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 b n kk a v := by
  unfold Ret4 at ih
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_b, u1_b⟩ := u_b
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨u0_v, u1_v⟩ := u_v
  obtain ⟨t0, d0, e0, m0, l0⟩ := rem_facts (b * b) kk (by omega) (by omega) (by omega)
  obtain ⟨t1, d1, e1, m1, l1⟩ := rem_facts (a * b) kk (by omega) (by omega) (by omega)
  rw [← t0, ← t1] at ih
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_rec [Order.translation_exp_mod_step] ih entering 5
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `exp_mod_binary(a, n, m)` -/
theorem mod_1 (a n m v : Int) (u_a : U a) (u_n : U n) (u_m : U m) (u_v : U v) (h : Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 a n m 1 v) :
    Ret3 o prog gp fp vp (Order.translation_exp_mod_binary ns) 2 a n m v := by
  unfold Ret4 at h
  unfold Ret3
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3
  subst hk
  obtain ⟨u0_a, u1_a⟩ := u_a
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_v, u1_v⟩ := u_v
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_exp_mod_step] h entering 5
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_search(m, n, c, k)`, `c ≤ k` -/
theorem search_c (m n cc kk : Int) (u_m : U m) (u_n : U n) (u_cc : U cc) (u_kk : U kk) (hck : cc ≤ kk) :
    Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m n cc kk kk := by
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_cc, u1_cc⟩ := u_cc
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  simp only [soloMachine] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_search(m, n, c, k)`, found -/
theorem search_y (m n cc kk e : Int) (u_m : U m) (u_n : U n) (u_cc : U cc) (u_kk : U kk) (u_e : U e) (hck : kk < cc) (he : e = 1) (hm : Ret3 o prog gp fp vp (Order.translation_exp_mod_binary ns) 2 n kk m e) :
    Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m n cc kk kk := by
  unfold Ret3 at hm
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_cc, u1_cc⟩ := u_cc
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  obtain ⟨u0_e, u1_e⟩ := u_e
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_exp_mod_binary] hm entering 4
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_search(m, n, c, k)`, not `k` -/
theorem search_n (m n cc kk e v : Int) (u_m : U m) (u_n : U n) (u_cc : U cc) (u_kk : U kk) (u_e : U e) (u_v : U v) (hck : kk < cc) (he : e ≠ 1) (hm : Ret3 o prog gp fp vp (Order.translation_exp_mod_binary ns) 2 n kk m e) (ih : Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m n cc (kk + 1) v) :
    Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m n cc kk v := by
  unfold Ret3 at hm
  unfold Ret4 at ih
  unfold Ret4
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out hk hslot hr h0 h1 h2 h3 h4
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_cc, u1_cc⟩ := u_cc
  obtain ⟨u0_kk, u1_kk⟩ := u_kk
  obtain ⟨u0_e, u1_e⟩ := u_e
  obtain ⟨u0_v, u1_v⟩ := u_v
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_exp_mod_binary] hm entering 4
  simp only [u64Bytes] at ⊢
  minirust_call_rec [Order.translation_order_search] ih entering 5
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_compute(m, 0)` -/
theorem order_z (m v : Int) (u_m : U m) (u_v : U v) (h : Ret1 o prog gp fp vp (Order.translation_ordz_0 ns) 4 m v) :
    Ret2 o prog gp fp vp (Order.translation_order_compute ns) 14 m 0 v := by
  unfold Ret1 at h
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_v, u1_v⟩ := u_v
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_ordz_0] h entering 2
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_compute(m, n)`, not coprime -/
theorem order_n (m n g : Int) (u_m : U m) (u_n : U n) (u_g : U g) (hm : 0 < m) (hn : 0 < n) (hg : g ≠ 1) (h : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 m n g) :
    Ret2 o prog gp fp vp (Order.translation_order_compute ns) 14 m n 0 := by
  unfold Ret2 at h
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_g, u1_g⟩ := u_g
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_gcd_compute] h entering 3
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

/-- `order_compute(m, n)`, coprime -/
theorem order_y (m n p v : Int) (u_m : U m) (u_n : U n) (u_p : U p) (u_v : U v) (hm : 0 < m) (hn : 0 < n) (h : Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 m n 1) (hphi : Ret1 o prog gp fp vp (Order.translation_phi_compute ns) 2 m p) (hs : Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m (n % m) p 1 v) :
    Ret2 o prog gp fp vp (Order.translation_order_compute ns) 14 m n v := by
  unfold Ret2 at h
  unfold Ret1 at hphi
  unfold Ret4 at hs
  unfold Ret2
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  obtain ⟨u0_m, u1_m⟩ := u_m
  obtain ⟨u0_n, u1_n⟩ := u_n
  obtain ⟨u0_p, u1_p⟩ := u_p
  obtain ⟨u0_v, u1_v⟩ := u_v
  obtain ⟨t0, d0, e0, m0, l0⟩ := rem_facts n m (by omega) (by omega) (by omega)
  rw [← t0] at hs
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := hslot.elim8
  clear hslot
  minirust_facts
  simp only [u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
  minirust_call_at [Order.translation_gcd_compute] h entering 3
  simp only [u64Bytes] at ⊢
  minirust_call_at [Order.translation_phi_compute] hphi entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [Order.translation_order_search] hs entering 5
  simp only [u64Bytes] at ⊢
  repeat minirust_step
  minirust_return_any

end

/-! ## The arithmetic: what the functions compute is `ordz m n` -/

/-- The number of `1 ≤ i ≤ j` coprime to `n`. -/
def cop (n j : Nat) : Nat := ((List.range j).filter fun i => Nat.gcd (i + 1) n = 1).length

theorem cop_succ (n j : Nat) : cop n (j + 1) = cop n j + if Nat.gcd (j + 1) n = 1 then 1 else 0 := by
  unfold cop; rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases h : Nat.gcd (j + 1) n = 1 <;> simp [h]

theorem cop_le (n j : Nat) : cop n j ≤ j := by
  unfold cop; exact (List.length_filter_le _ _).trans (by simp)

theorem cop_one (n : Nat) : cop n 1 = 1 := by simp [cop]

theorem phi_eq (m : Nat) : phi m = cop m m := rfl

/-- `phi` is Euler's totient. -/
theorem phi_totient (m : Nat) (hm : 0 < m) : phi m = Nat.totient m := by
  rw [Nat.totient_eq_card_coprime, phi]
  have h1 : ((List.range m).filter fun j => Nat.gcd (j + 1) m = 1).length = ((Finset.range m).filter fun j => Nat.gcd (j + 1) m = 1).card := by
    rfl
  rw [h1]
  -- shift by one, `m` in place of `0`
  have h2 : ∀ j, Nat.gcd j m = Nat.gcd (j % m) m := fun j => ((Nat.mod_modEq j m).gcd_eq).symm
  refine Finset.card_bij (fun j _ => (j + 1) % m) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨Nat.mod_lt _ hm, by rw [Nat.Coprime, Nat.gcd_comm, ← h2]; exact hj.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have : (a + 1) ≡ (b + 1) [MOD m] := hab
    have := Nat.ModEq.add_right_cancel' 1 this
    exact Nat.ModEq.eq_of_lt_of_lt this ha.1 hb.1
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨(b + m - 1) % m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hm, ?_⟩
      have e : ((b + m - 1) % m + 1) % m = b := by
        rw [Nat.mod_add_mod, show b + m - 1 + 1 = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]
      rw [h2, e, Nat.gcd_comm]; exact hb.2
    · rw [Nat.mod_add_mod, show b + m - 1 + 1 = b + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb.1]

/-- What `exp_mod_step` computes, when it does not overflow. -/
theorem expModStep?_eq : ∀ (fuel b n k acc v : Nat), expModStep? fuel b n k acc = some v → v = acc * b ^ n % k := by
  intro fuel
  induction fuel with
  | zero => intro b n k acc v h; simp [expModStep?] at h
  | succ fuel ih =>
    intro b n k acc v h
    rw [expModStep?] at h
    split at h
    · cases h
    split at h
    · next hn => cases h; rw [hn]; simp
    · have e1 : ∀ x : Nat, x * (b * b % k) ^ (n / 2) % k = x * b ^ (2 * (n / 2)) % k := fun x => by
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, pow_mul, sq]
      have hok : ∀ {x y : Nat}, ok x = some y → y = x := fun {x y} h => by
        unfold ok at h; split at h
        · exact (Option.some.inj h).symm
        · cases h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨bb, h1, h⟩ := h
      obtain rfl := hok h1
      split at h
      · next he =>
        simp only [Option.pure_def, Option.bind_some] at h
        rw [ih _ _ _ _ _ h, e1, show 2 * (n / 2) = n by omega]
      · next he =>
        simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨p, h4, h5⟩ := h
        obtain rfl := hok h4
        rw [ih _ _ _ _ _ h5, e1, Nat.mod_mul_mod, Nat.mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega]

/-- `order_search` returns the least `k' ≥ k` with `n ^ k' % m = 1`, or `c`. -/
theorem orderSearch?_spec : ∀ (fuel m n c k v : Nat), 0 < m → orderSearch? fuel m n c k = some v →
    k ≤ v ∧ (∀ j, k ≤ j → j < v → j < c ∧ n ^ j % m ≠ 1) ∧ (c ≤ v ∨ n ^ v % m = 1) := by
  intro fuel
  induction fuel with
  | zero => intro m n c k v _ h; simp [orderSearch?] at h
  | succ fuel ih =>
    intro m n c k v hm h
    rw [orderSearch?] at h
    split at h
    · next hc => cases h; exact ⟨Nat.le_refl _, fun j h1 h2 => absurd h1 (by omega), .inl hc⟩
    · next hc =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e, h1, h2⟩ := h
      have he := expModStep?_eq _ _ _ _ _ _ h1
      rw [Nat.one_mul] at he
      split at h2
      · next h3 => cases h2; exact ⟨Nat.le_refl _, fun j h1 h2 => absurd h1 (by omega), .inr (by rw [← he, h3])⟩
      · next h3 =>
        obtain ⟨g1, g2, g3⟩ := ih _ _ _ _ _ hm h2
        refine ⟨by omega, fun j h4 h5 => ?_, g3⟩
        rcases Nat.eq_or_lt_of_le h4 with rfl | h4
        · exact ⟨by omega, by rw [← he]; exact h3⟩
        · exact g2 j h4 h5

/-- **The order, for coprime arguments.** -/
theorem order_ok {m n v : Nat} (hm : 0 < m) (hg : Nat.gcd m n = 1) (h : orderSearch? (phi m + 1) m (n % m) (phi m) 1 = some v) : ordz_spec m n v := by
  obtain ⟨h1, h2, h3⟩ := orderSearch?_spec _ _ _ _ _ _ hm h
  have hp : phi m = Nat.totient m := phi_totient m hm
  have htp : 0 < Nat.totient m := Nat.totient_pos.mpr hm
  have pm : ∀ j, (n % m) ^ j % m = n ^ j % m := fun j => (Nat.pow_mod n j m).symm
  have euler : n ^ phi m % m = 1 % m := by
    rw [hp]; exact Nat.ModEq.pow_totient (Nat.Coprime.symm hg)
  left
  by_cases h1m : m = 1
  · subst h1m
    have hv : v = 1 := by
      by_contra hne
      have := (h2 1 (Nat.le_refl _) (by omega)).1
      have h' : phi 1 = 1 := by decide
      omega
    subst hv
    exact ⟨by omega, by simp [Nat.mod_one], fun k a b => by omega⟩
  · have e1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, ?_, fun k a b => ?_⟩
    · rcases h3 with h3 | h3
      · -- `v` is `phi m`
        have : v = phi m := by
          by_contra hne
          have := (h2 (phi m) (by omega) (by omega)).1
          omega
        rw [this]; exact euler
      · rw [e1, ← pm]; exact h3
    · rw [e1, ← pm]; exact (h2 k (by omega) b).2

/-- Not coprime: no power is 1. -/
theorem order_none {m n : Nat} (hm : 0 < m) (hg : Nat.gcd m n ≠ 1) : ordz_spec m n 0 := by
  refine .inr ⟨rfl, fun k hk h => hg ?_⟩
  have h1 : Nat.gcd m (n ^ k) = Nat.gcd m 1 := by
    rw [Nat.gcd_comm m, Nat.gcd_comm m]; exact Nat.ModEq.gcd_eq h
  have h2 : Nat.gcd m n ∣ Nat.gcd m (n ^ k) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self n (by omega)))
  rw [h1, Nat.gcd_one_right] at h2
  exact Nat.dvd_one.mp h2

/-- `n = 0`. -/
theorem order_zero {m : Nat} (hm : 0 < m) : ordz_spec m 0 (if m = 1 then 1 else 0) := by
  split
  · next h => subst h; exact .inl ⟨by omega, by simp [Nat.mod_one], fun k a b => by omega⟩
  · next h =>
    refine .inr ⟨rfl, fun k hk h' => ?_⟩
    rw [Nat.zero_pow hk, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < m)] at h'
    omega

theorem gcd_half_both {n m : Nat} (hn : n % 2 = 0) (hm : m % 2 = 0) : Nat.gcd n m = 2 * Nat.gcd (n / 2) (m / 2) := by
  rw [← Nat.gcd_mul_left]; congr 1 <;> omega

theorem gcd_half_left {n m : Nat} (hn : n % 2 = 0) (hm : m % 2 = 1) : Nat.gcd n m = Nat.gcd (n / 2) m := by
  conv => lhs; rw [show n = 2 * (n / 2) by omega]
  exact Nat.Coprime.gcd_mul_left_cancel _ (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hm)


/-! ## The functions on all their arguments -/

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
  {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Order.Names} (hb : Order.Body prog ns) (hp : Order.Ptrs fp ns)
include hb hp

theorem gcd_all : ∀ (N n m : Nat), n + m ≤ N → n < 18446744073709551616 → m < 18446744073709551616 →
    Ret2 o prog gp fp vp (Order.translation_gcd_compute ns) 37 n m (Nat.gcd n m : Nat) := by
  have hU : ∀ x : Nat, x < 18446744073709551616 → U x := fun x h => ⟨by omega, by omega⟩
  intro N
  induction N with
  | zero =>
    intro n m h hn hm
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    exact gcd_l0 o prog gp fp vp ns hb hp 0 (hU 0 (by omega))
  | succ N ih =>
    intro n m h hn hm
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [Nat.gcd_zero_left]; exact gcd_l0 o prog gp fp vp ns hb hp m (hU m hm)
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · rw [Nat.gcd_zero_right]; exact gcd_r0 o prog gp fp vp ns hb hp n (hU n hn) (by omega)
    by_cases hne : n = m
    · subst hne; rw [Nat.gcd_self]; exact gcd_eq o prog gp fp vp ns hb hp n (hU n hn) (by omega)
    have hle : ∀ x y : Nat, 0 < x → Nat.gcd x y ≤ x := fun x y h => Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)
    have hle' : ∀ x y : Nat, 0 < y → Nat.gcd x y ≤ y := fun x y h => Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)
    rcases Nat.mod_two_eq_zero_or_one n with en | en <;> rcases Nat.mod_two_eq_zero_or_one m with em | em
    · have h2 := ih (n / 2) (m / 2) (by omega) (by omega) (by omega)
      have hg := hle (n / 2) (m / 2) (by omega)
      rw [show ((n / 2 : Nat) : Int) = (n : Int) / 2 by omega, show ((m / 2 : Nat) : Int) = (m : Int) / 2 by omega] at h2
      rw [gcd_half_both en em, Nat.cast_mul]
      exact gcd_ee o prog gp fp vp ns hb hp n m _ (hU n hn) (hU m hm) (hU _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
    · have h2 := ih (n / 2) m (by omega) (by omega) (by omega)
      have hg := hle' (n / 2) m (by omega)
      rw [show ((n / 2 : Nat) : Int) = (n : Int) / 2 by omega] at h2
      rw [gcd_half_left en em]
      exact gcd_eo o prog gp fp vp ns hb hp n m _ (hU n hn) (hU m hm) (hU _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) h2
    · have h2 := ih n (m / 2) (by omega) (by omega) (by omega)
      have hg := hle n (m / 2) (by omega)
      rw [show ((m / 2 : Nat) : Int) = (m : Int) / 2 by omega] at h2
      rw [Nat.gcd_comm n m, gcd_half_left em en, Nat.gcd_comm]
      exact gcd_oe o prog gp fp vp ns hb hp n m _ (hU n hn) (hU m hm) (hU _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) h2
    · rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have h2 := ih n (m - n) (by omega) (by omega) (by omega)
        have hg := hle n (m - n) (by omega)
        rw [show ((m - n : Nat) : Int) = (m : Int) - n by omega] at h2
        rw [show Nat.gcd n m = Nat.gcd n (m - n) by rw [Nat.gcd_sub_self_right (by omega)]]
        exact gcd_lt o prog gp fp vp ns hb hp n m _ (hU n hn) (hU m hm) (hU _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
      · have h2 := ih (n - m) m (by omega) (by omega) (by omega)
        have hg := hle' (n - m) m (by omega)
        rw [show ((n - m : Nat) : Int) = (n : Int) - m by omega] at h2
        rw [show Nat.gcd n m = Nat.gcd (n - m) m by rw [Nat.gcd_sub_self_left (by omega)]]
        exact gcd_gt o prog gp fp vp ns hb hp n m _ (hU n hn) (hU m hm) (hU _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2

theorem count_all (n : Nat) (hn : n < 18446744073709551616) : ∀ j : Nat, j < 18446744073709551616 →
    Ret2 o prog gp fp vp (Order.translation_count_coprime ns) 14 n j (cop n j : Nat) := by
  have hU : ∀ x : Nat, x < 18446744073709551616 → U x := fun x h => ⟨by omega, by omega⟩
  intro j
  induction j with
  | zero => intro _; exact count_0 o prog gp fp vp ns hb hp n (hU n hn)
  | succ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [cop_one]; exact count_1 o prog gp fp vp ns hb hp n (hU n hn)
    have h1 := ih (by omega)
    have hc := cop_le n j
    have hg := gcd_all (o := o) (gp := gp) (vp := vp) hb hp _ (j + 1) n (Nat.le_refl _) hj hn
    have hgl : Nat.gcd (j + 1) n ≤ j + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    rw [show (j : Int) = ((j + 1 : Nat) : Int) - 1 by omega] at h1
    rw [cop_succ]
    split
    · next h =>
      rw [Nat.cast_add]
      exact count_y o prog gp fp vp ns hb hp n _ _ _ (hU n hn) (hU _ hj) (hU _ (by omega)) (hU _ (by omega)) (by omega) (by omega) (by omega) h1 hg
    · next h =>
      exact count_n o prog gp fp vp ns hb hp n _ _ _ (hU n hn) (hU _ hj) (hU _ (by omega)) (hU _ (by omega)) (by omega) (by omega) (by omega) h1 hg

theorem step_all : ∀ (fuel b n k acc v : Nat), expModStep? fuel b n k acc = some v → b < 18446744073709551616 → n < 18446744073709551616 →
    k < 18446744073709551616 → acc < 18446744073709551616 →
    Ret4 o prog gp fp vp (Order.translation_exp_mod_step ns) 23 b n k acc v := by
  have hU : ∀ x : Nat, x < 18446744073709551616 → U x := fun x h => ⟨by omega, by omega⟩
  intro fuel
  induction fuel with
  | zero => intro b n k acc v h; simp [expModStep?] at h
  | succ fuel ih =>
    intro b n k acc v h hb1 hn hk hacc
    have hv := expModStep?_eq _ _ _ _ _ _ h
    rw [expModStep?] at h
    split at h
    · cases h
    next hk0 =>
    have hvl : v < k := by rw [hv]; exact Nat.mod_lt _ (by omega)
    split at h
    · next hn0 =>
      cases h; subst hn0
      rw [Int.natCast_emod]
      exact step_0 o prog gp fp vp ns hb hp b k acc (hU b hb1) (hU k hk) (hU acc hacc) (by omega)
    · next hn0 =>
      have hok : ∀ {x y : Nat}, ok x = some y → y = x ∧ x < 18446744073709551616 := fun {x y} h => by
        unfold ok at h; split at h
        · exact ⟨(Option.some.inj h).symm, by omega⟩
        · cases h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨bb, h1, h⟩ := h
      obtain ⟨rfl, hbb⟩ := hok h1
      have hbk : b * b % k < k := Nat.mod_lt _ (by omega)
      have hbb' : (b : Int) * b < 18446744073709551616 := by exact_mod_cast hbb
      split at h
      · next he =>
        simp only [Option.pure_def, Option.bind_some] at h
        have h2 := ih _ _ _ _ _ h (by omega) (by omega) hk hacc
        rw [Int.natCast_emod, Int.natCast_mul, show ((n / 2 : Nat) : Int) = (n : Int) / 2 by omega] at h2
        exact step_e o prog gp fp vp ns hb hp b n k acc v (hU b hb1) (hU n hn) (hU k hk) (hU acc hacc) (hU v (by omega)) (by omega) (by omega) (by omega)
          (by positivity) hbb' h2
      · next he =>
        simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨p, h4, h5⟩ := h
        obtain ⟨rfl, hab⟩ := hok h4
        have hak : acc * b % k < k := Nat.mod_lt _ (by omega)
        have hab' : (acc : Int) * b < 18446744073709551616 := by exact_mod_cast hab
        have h2 := ih _ _ _ _ _ h5 (by omega) (by omega) hk (by omega)
        rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_emod, Int.natCast_mul, show ((n / 2 : Nat) : Int) = (n : Int) / 2 by omega] at h2
        exact step_o o prog gp fp vp ns hb hp b n k acc v (hU b hb1) (hU n hn) (hU k hk) (hU acc hacc) (hU v (by omega)) (by omega) (by omega) (by omega)
          (by positivity) hbb' (by positivity) hab' h2

theorem search_all : ∀ (fuel m n c k v : Nat), orderSearch? fuel m n c k = some v → 0 < m → m < 18446744073709551616 → n < 18446744073709551616 →
    c < 18446744073709551616 → k < 18446744073709551616 → v < 18446744073709551616 ∧
      Ret4 o prog gp fp vp (Order.translation_order_search ns) 10 m n c k v := by
  have hU : ∀ x : Nat, x < 18446744073709551616 → U x := fun x h => ⟨by omega, by omega⟩
  intro fuel
  induction fuel with
  | zero => intro m n c k v h; simp [orderSearch?] at h
  | succ fuel ih =>
    intro m n c k v h hm0 hm hn hc hk
    rw [orderSearch?] at h
    split at h
    · next hck => cases h; exact ⟨hk, search_c o prog gp fp vp ns hb hp m n c k (hU m hm) (hU n hn) (hU c hc) (hU k hk) (by omega)⟩
    · next hck =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨e, h1, h2⟩ := h
      have he := expModStep?_eq _ _ _ _ _ _ h1
      have hel : e < m := by rw [he]; exact Nat.mod_lt _ hm0
      have s1 := step_all (o := o) (gp := gp) (vp := vp) hb hp _ _ _ _ _ _ h1 hn hk hm (by omega)
      have s2 := mod_1 o prog gp fp vp ns hb hp n k m e (hU n hn) (hU k hk) (hU m hm) (hU e (by omega)) s1
      split at h2
      · next h3 =>
        cases h2
        exact ⟨hk, search_y o prog gp fp vp ns hb hp m n c k e (hU m hm) (hU n hn) (hU c hc) (hU k hk) (hU e (by omega)) (by omega) (by omega) s2⟩
      · next h3 =>
        obtain ⟨g1, g2⟩ := ih _ _ _ _ _ h2 hm0 hm hn hc (by omega)
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at g2
        exact ⟨g1, search_n o prog gp fp vp ns hb hp m n c k e v (hU m hm) (hU n hn) (hU c hc) (hU k hk) (hU e (by omega)) (hU v g1) (by omega) (by omega) s2 g2⟩
end

/-- **What `order_compute(m, n)` returns**, for arguments on which it does not overflow: `ordz m n`. -/
theorem order_all {m n : Nat} (hm0 : 0 < m) (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) (hok : orderOk m n = true) :
    ∃ v : Nat, v < 18446744073709551616 ∧ ordz_spec m n v ∧ ∀ (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
      (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Order.Names), Order.Body prog ns → Order.Ptrs fp ns →
      Ret2 o prog gp fp vp (Order.translation_order_compute ns) 14 m n v := by
  have hU : ∀ x : Nat, x < 18446744073709551616 → U x := fun x h => ⟨by omega, by omega⟩
  unfold orderOk at hok
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨if m = 1 then 1 else 0, by split <;> omega, order_zero hm0, fun o prog gp fp vp ns hb hp => ?_⟩
    split
    · next h => exact order_z o prog gp fp vp ns hb hp m 1 (hU m hm) (hU 1 (by omega)) (ordz_1 o prog gp fp vp ns hb hp m (hU m hm) (by omega))
    · next h => exact order_z o prog gp fp vp ns hb hp m 0 (hU m hm) (hU 0 (by omega)) (ordz_n o prog gp fp vp ns hb hp m (hU m hm) (by omega))
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hok
  by_cases hg : Nat.gcd m n = 1
  · rw [ite_eq_left hg] at hok
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hok
    have hnm : n % m < m := Nat.mod_lt _ hm0
    have hphi : phi m ≤ m := cop_le m m
    have hv1 : v < 18446744073709551616 := by
      obtain ⟨-, h2, -⟩ := orderSearch?_spec _ _ _ _ _ _ hm0 hv
      by_contra hlt
      have := (h2 m (by omega) (by omega)).1
      omega
    refine ⟨v, hv1, order_ok hm0 hg hv, fun o prog gp fp vp ns hb hp => ?_⟩
    have g1 := gcd_all (o := o) (gp := gp) (vp := vp) hb hp _ m n (Nat.le_refl _) hm hn
    rw [hg] at g1
    have g2 := phi_1 o prog gp fp vp ns hb hp m (phi m : Nat) (hU m hm) (hU _ (by omega)) (count_all (o := o) (gp := gp) (vp := vp) hb hp m hm m hm)
    have g3 := (search_all (o := o) (gp := gp) (vp := vp) hb hp _ _ _ _ _ _ hv hm0 hm (by omega) (by omega) (by omega)).2
    rw [Int.natCast_emod] at g3
    exact order_y o prog gp fp vp ns hb hp m n (phi m : Nat) v (hU m hm) (hU n hn) (hU _ (by omega)) (hU v hv1) (by omega) (by omega) g1 g2 g3
  · refine ⟨0, by omega, order_none hm0 hg, fun o prog gp fp vp ns hb hp => ?_⟩
    have g1 := gcd_all (o := o) (gp := gp) (vp := vp) hb hp _ m n (Nat.le_refl _) hm hn
    have : Nat.gcd m n ≤ m := Nat.le_of_dvd hm0 (Nat.gcd_dvd_left _ _)
    exact order_n o prog gp fp vp ns hb hp m n _ (hU m hm) (hU n hn) (hU _ (by omega)) (by omega) (by omega) (by omega) g1

/-! ## The entry function -/

minirust_program program from "program.json"
minirust_types types from "types.json"
minirust_generic_library_in program from "program.json" fn 3 is Order

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩
  restrictions := restrictions

abbrev u64T : Ty := .Int ⟨.Unsigned, 8⟩
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, u64T), (⟨2⟩, u64T)]

theorem order_entry {m n v : Nat} (hm : m < 18446744073709551616) (hn : n < 18446744073709551616) (hv : v < 18446744073709551616)
    (h : ∀ (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
      (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Order.Names), Order.Body prog ns → Order.Ptrs fp ns →
      Ret2 o prog gp fp vp (Order.translation_order_compute ns) 14 m n v) :
    ArgsSummary program (Order.translation_order_compute program.Order_names) u64T lts [.Int m, .Int n] (fun w => w = .Int v) := by
  refine ArgsSummary.of_call ?_
  intro o gp fp vp pre r raddr acc cf callers out c x0 xs nb ub hfn _ hslot hret h0 hxs
  obtain ⟨x1, x2, rfl, f1, f2⟩ : ∃ x1 x2, xs = [x1, x2] ∧ Init.AddrFit 8 8 x1 ∧ Init.AddrFit 8 8 x2 := by
    rcases hxs with _ | ⟨h1, _ | ⟨h2, h⟩⟩
    cases h
    exact ⟨_, _, rfl, h1, h2⟩
  have e : ∀ x : Nat, x < 18446744073709551616 → (u64T).encode (P := BasicProvenance) (.Int x) = .ok (u64Bytes x).toList :=
    fun x h' => by simpa only [Ty.encode] using encodeInt_u64 (x := x) (by omega) (by omega)
  have hm' : argLocals lts [x1, x2] [.Int m, .Int n] =
      [⟨u64Bytes m, x1, 8, .Stack, true, ()⟩, ⟨u64Bytes n, x2, 8, .Stack, true, ()⟩] := by
    simp only [argLocals, encBytes, e m hm, e n hn]; rfl
  rw [hm']
  have hB := program.Order_body
  exact Reaches.mono (h o program gp fp vp _ hB (Order.ptrs_of_fns hB hfn) pre _ r raddr x0 x1 x2 acc cf callers nb ub c out rfl
    hslot (AddrFit.of_cell (ty := u64T) hret rfl rfl) (AddrFit.of_cell (ty := u64T) h0 rfl rfl) (AddrFit.bounds f1) (AddrFit.bounds f2))
    (fun _ h => ⟨_, _, rfl, e _ hv, h⟩) (fun _ _ h => h)

/-- The program's facts the entry lemma needs (computations). -/
theorem facts : EntryFacts program impl.prog.types.entry (Order.translation_order_compute program.Order_names) u64T lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel

/-- **SV-0022**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  rintro ⟨m, n⟩ hpre hadm
  have hm0 : 0 < m := hpre
  have fm : VG.Rust.IntTy.u64.Fits m := VG.Rust.fits_of_admits impl (m, n) hadm (k := 0) rfl rfl rfl rfl
  have fn' : VG.Rust.IntTy.u64.Fits n := VG.Rust.fits_of_admits impl (m, n) hadm (k := 1) rfl rfl rfl rfl
  have hm : m < 18446744073709551616 := by simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] at fm; omega
  have hn : n < 18446744073709551616 := by simp only [VG.Rust.IntTy.Fits, VG.Rust.IntTy.range] at fn'; omega
  have hok : orderOk m n = true := hadm.2 _ (List.mem_singleton_self _)
  obtain ⟨v, hv, hspec, hrun⟩ := order_all hm0 hm hn hok
  refine VG.Rust.total_of_summary_int impl (m, n) _ facts
    (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ (.cons ⟨rfl, Or.inl ⟨_, _, rfl, rfl⟩⟩ .nil)) rfl
    (.cons (Or.inl ⟨_, (m : Int), rfl, rfl, VG.Rust.IntTy.fits_mr .u64 m fm⟩)
      (.cons (Or.inl ⟨_, (n : Int), rfl, rfl, VG.Rust.IntTy.fits_mr .u64 n fn'⟩) .nil))
    .u64 _ rfl rfl rfl rfl (by simp [impl, types]) (by decide) ?_
  refine EntrySummary.mono (ArgsSummary.entry (order_entry hm hn hv hrun)) ?_
  rintro - w - rfl
  refine ⟨_, rfl, ?_, _, (m, n), rfl, rfl, ?_, hspec⟩
  · exact VG.Abstract.toVal_hasTy (α := Nat) v
  intro k p hk _ hobs _
  match k with
  | 0 => exact absurd hobs (by decide)
  | 1 => exact absurd hobs (by decide)
  | k + 2 => simp [problem] at hk

end MiniRust.VGTest.SV0022
#print axioms MiniRust.VGTest.SV0022.correct
