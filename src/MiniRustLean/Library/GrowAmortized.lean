import MiniRustLean.Library.FinishGrow

/-!
# `RawVecInner::grow_amortized` and `set_ptr_and_cap`, for any element layout

The growth of a `Vec` to the capacity `growCap` (`Proof/VecGrowth.lean`), from any capacity, 0 included.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

-- `RawVecInner::set_ptr_and_cap(&mut self, ptr, cap)`.
minirust_library SetPtrAndCap from "rust/lib.json" fn 162

/-- `set_ptr_and_cap`'s frame right after the `Call` (locals 0–3: return slot, `self`, `ptr`,
`cap`; block 4 is its start block). -/
def setPtrAndCapFrame (ns : SetPtrAndCap.Names) (k : Nat) (x0 x1 x2 x3 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := SetPtrAndCap.RawVecInner_set_ptr_and_cap ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩),
      (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨4⟩
    next_stmt := 0
    extra := () }

/-- **`self.set_ptr_and_cap(ptr, n)`** of a `RawVecInner` (at `ax + dl.length` in allocation
`kx`; its capacity and pointer fields hold any bytes `cb`, `pb`: the call does not read them)
with `ptr` a `NonNull<[u8]>` to `(kn, an)`: the capacity becomes `n` and the buffer pointer
`(kn, an)`. -/
theorem setPtrAndCap_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : SetPtrAndCap.Names) (hb : SetPtrAndCap.Body prog ns) (hp : SetPtrAndCap.Ptrs fp ns)
    (n l : Int) (hn : 0 ≤ n) (hn' : n < 9223372036854775808)
    (cb pb : List (AbstractByte BasicProvenance)) (hcb : cb.length = 8) (hpb : pb.length = 8) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (kn : Nat) (an : Int),
      pre.length = k → RetSlot pre r raddr 0 1 →
      0 < raddr → raddr < 18446744073709551616 →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      x2 % 8 = 0 → 0 < x2 → x2 + 16 < 18446744073709551616 →
      x3 % 8 = 0 → 0 < x3 → x3 + 8 < 18446744073709551616 →
      pre[kx]? = some
        ⟨(dl ++ cb ++ pb ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 16 + dr.length) → kx ≠ r →
      0 < an → an < 18446744073709551616 →
      Reaches o (CallExit prog gp fp vp
          (pre.set kx
            ⟨(dl ++ (u64Bytes n).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kn an ++ (u64Bytes l).toList).toArray, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩])
          acc (setPtrAndCapFrame ns k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr kn an hk hslot
    hr' hr'' h0' h0'' h1 h1' h1'' h2 h2' h2'' h3 h3' h3'' hX hdl hax hrk han han'
  subst hk
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  obtain ⟨data, hsz, hrl, hR⟩ := hslot.elim
  obtain rfl : data = #[] := Array.eq_empty_of_size_eq_zero hsz
  have hR' : ∀ hh : r < pre.length, pre[r] = ⟨#[], raddr, 1, .Stack, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hR)
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  simp only [List.append_assoc] at hX
  have hX' : ∀ hh : kx < pre.length, pre[kx] = _ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  obtain ⟨hx0, hx1, hx2⟩ := id hax
  simp only [setPtrAndCapFrame, soloMachine, ptrBytes, u64Bytes, List.toList_toArray,
    List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  unfold CallExit
  simp only [hcb, Nat.reduceSub]
  rw [List.set8_of_length cb hcb, List.set8_of_length pb hpb]
  simp only [List.cons_append, List.nil_append]
  rw [List.set_set_of_getElem? _ _ _ _ _ hrk.symm hR]
  refine ⟨_, _, _, ?_, rfl⟩
  simp

-- `RawVecInner::grow_amortized(&mut self, len, additional, elem_layout)`.
minirust_library GrowAmortized from "rust/lib.json" fn 128 uses CheckedAdd, CmpMax, MinNonZeroCap, FinishGrow, SetPtrAndCap

/-- **`RawVecInner::grow_amortized(&mut self, len, additional, elem_layout)`** with `len + additional` above the
capacity: the capacity becomes `growCap` and the buffer a new heap allocation `kn` holding the old bytes `d`, then
uninitialised ones; the old buffer (if there is one) is freed. -/
theorem growAmortized_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : GrowAmortized.Names) (hb : GrowAmortized.Body prog ns) (hp : GrowAmortized.Ptrs fp ns) (sz al : Nat) (hsz : 0 < sz) (hsz2 : sz ≤ 9223372036854775807)
    (hal : ElemAlign al) (len add : Int) (hl : 0 ≤ len) (ha : 0 < add) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (p : Option (Nat × Int)) (cap : Nat) (d : Bytes),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      LocalAddr x2 8 8 →
      LocalAddr x3 8 8 →
      LocalAddr x4 8 16 →
      pre[kx]? = some ⟨(dl ++ (u64Bytes cap).toList ++ vecPtr al p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 →
      BoxAddr ax (dl.length + 16 + dr.length) →
      kx ≠ r →
      (∀ kb ab, p = some (kb, ab) → kx ≠ kb) →
      VecBuf sz al pre cap p d →
      cap < len + add →
      len + add < 9223372036854775808 →
      sz * growCap sz cap (len + add) < 4611686018427387904 →
      Reaches o (fun m => ∃ (kn : Nat) (an : Int), k ≤ kn ∧
          (an % al = 0 ∧ 0 < an ∧ an + sz * growCap sz cap (len + add) < 18446744073709551616 ∧ Fresh pre an (sz * growCap sz cap (len + add))) ∧
          CallExitH prog gp fp vp ((vecFree pre al p d).set kx ⟨(dl ++ (u64Bytes (growCap sz cap (len + add))).toList ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩) r raddr 8 ((u64Bytes 18446744073709551615).toList ++ List.replicate 8 (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray [kn]
            (fun allocs => allocs[kn]? = some ⟨(d ++ List.replicate ((sz * growCap sz cap (len + add)).toNat - d.length) (AbstractByte.Uninit : AbstractByte BasicProvenance)).toArray,
              an, al, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes len, x2, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes add, x3, 8, .Stack, true, ()⟩,
                   ⟨(layoutBytes al sz).toArray, x4, 8, .Stack, true, ()⟩])
          acc ({ func := GrowAmortized.RawVecInner_grow_amortized ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨30⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 acc cf callers nb ub c out kx ax kd dl dr p cap d hk hslot hr h0 h1 h2 h3 h4 hX hdl hax hrk hxb hB hcn hna hsg
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have e0 : (0 : Int) < al := by exact_mod_cast hal.pos
  have e1 : (al : Int) ≤ 8 := by exact_mod_cast hal.le
  have ep := hal.pow2
  have hz1 := minCap_pos sz
  have hz2 : Unit → minCap sz ≤ 8 := fun _ => minCap_le sz
  have hz3 : minCap sz < 18446744073709551616 := by have := hz2 (); omega
  have hcap : sz * cap ≤ 9223372036854775807 := hB.le
  have hc2 : (cap : Int) ≤ 9223372036854775807 := by exact_mod_cast Nat.le_trans (Nat.le_mul_of_pos_left cap hsz) hcap
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CheckedAdd.num_checked_add]
  minirust_call2 (checkedAdd_summary o prog gp fp vp ns.CheckedAdd h_CheckedAdd p_CheckedAdd len add (by omega) (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call2 (cmpMax_summary o prog gp fp vp ns.CmpMax h_CmpMax p_CmpMax (cap * 2) (len + add) (by omega) (by omega) (by omega) (by omega)) entering 3
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [MinNonZeroCap.raw_vec_min_non_zero_cap]
  minirust_call2 (minNonZeroCap_summary o prog gp fp vp ns.MinNonZeroCap h_MinNonZeroCap p_MinNonZeroCap sz (by omega)) entering 2
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [CmpMax.cmp_max]
  minirust_call2 (cmpMax_summary o prog gp fp vp ns.CmpMax h_CmpMax p_CmpMax (minCap sz) (max (cap * 2) (len + add)) (by omega) (by omega) (by omega) (by omega)) entering 3
  have hn1 : len + add ≤ growCap sz cap (len + add) := le_growCap ..
  have hn2 : growCap sz cap (len + add) ≤ 18446744073709551615 := by have := hz2 (); unfold growCap; omega
  rw [show max (minCap sz) (max ((cap : Int) * 2) (len + add)) = growCap sz cap (len + add) from rfl]
  generalize growCap sz cap (len + add) = n at *
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [FinishGrow.RawVecInner_finish_grow]
  have hC := fun pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out => finishGrow_summary o prog gp fp vp ns.FinishGrow h_FinishGrow p_FinishGrow sz al hsz hsz2 hal n hsg pre k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kx ax kd dl dr p cap d
  minirust_call_h hC entering 4
  obtain ⟨kn, an, hkn, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  have hszn : (0 : Int) ≤ sz * n := Int.mul_nonneg (by omega) (by omega)
  have han64 : an < 18446744073709551616 := by omega
  have hn3 : n < 9223372036854775808 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ sz by omega) (show (0 : Int) ≤ n by omega)
    omega
  simp only [vecFree_append hB.lt_length] at hpost ⊢
  have hX1 : (vecFree pre al p d)[kx]? = pre[kx]? := vecFree_get hxb
  have hR1 : (vecFree pre al p d)[r]? = pre[r]? := vecFree_get (hB.ne_slot hslot)
  have hlen1 : (vecFree pre al p d).length = pre.length := vecFree_length ..
  rw [hX] at hX1
  rw [hR] at hR1
  generalize vecFree pre al p d = m1 at *
  simp only [← hlen1] at *
  minirust_facts
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_steps_to [SetPtrAndCap.RawVecInner_set_ptr_and_cap]
  minirust_call2 (setPtrAndCap_summary o prog gp fp vp ns.SetPtrAndCap h_SetPtrAndCap p_SetPtrAndCap n (sz * n) (by omega) (by omega) (u64Bytes cap).toList (vecPtr al p) (by simp [u64Bytes]) (by simp [vecPtr_length])) entering 4
  simp only [soloMachine, ptrBytes, u64Bytes, List.append_toArray, layoutBytes, alignBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
  minirust_run 24
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨kn, an, ?hk, ⟨ha0, ha1, ha2, hfr⟩, ?hx⟩
  case hk => (try simp only [List.length_append, List.length_cons, List.length_nil] at hkn ⊢); omega
  unfold CallExitH
  refine ⟨?junk, ?accs, ?chs, ?cj, ?post, ?eq⟩
  case eq => rfl
  case cj => (try simp only [vecFree_length, List.length_append, List.length_cons, List.length_nil, List.length_set] at hcj ⊢); minirust_call_junk hcj
  case post => minirust_lookup_close hpost

end MiniRust.Library
