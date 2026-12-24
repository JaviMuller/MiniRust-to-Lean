import VE0045.Nil
import VE0045.ConsCons
import VE0045.ConsNil
import VE0045.NilCons

/-! VE-0045: `add_aux` on any two slices, and `add_two_numbers`. -/

namespace MiniRust.VGTest.VE0045
open MiniRust MiniRust.Entry MiniRust.Library
open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
set_option maxHeartbeats 0
set_option maxRecDepth 100000

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
  (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **`add_aux`** on any two slices of digits. -/
theorem addAux_summary (ns : AddAux.Names) (hb : AddAux.Body prog ns) (hp : AddAux.Ptrs fp ns)
    (hg0 : GlobOk gp ns.g0) (hg1 : GlobOk gp ns.g1) (hgB : GlobOk gp ns.BoxNewUninitT.BoxNewUninit.g0) (l1 l2 : List Nat) : AddSpec o prog gp fp vp ns l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    induction l2 with
    | nil => exact add_nil_nil o prog gp fp vp ns hb hp hgB
    | cons b l2 ih => exact add_nil_cons o prog gp fp vp ns hb hp hg1 b l2 ih
  | cons a l1 ih =>
    cases l2 with
    | nil => exact add_cons_nil o prog gp fp vp ns hb hp hg0 a l1 (ih [])
    | cons b l2 => exact add_cons_cons o prog gp fp vp ns hb hp a b l1 l2 (ih l2)

/-- **`add_two_numbers(l1, l2)`**. -/
theorem addTwo_summary (ns : AddTwo.Names) (hb : AddTwo.Body prog ns) (hp : AddTwo.Ptrs fp ns) (l1 l2 : List Nat)
    (hg0 : GlobOk gp ns.AddAux.g0) (hg1 : GlobOk gp ns.AddAux.g1) (hgB : GlobOk gp ns.AddAux.BoxNewUninitT.BoxNewUninit.g0) :
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (ch : Nat) (out : String) (j1 : Nat) (q1 : Int) (j2 : Nat) (q2 : Int),
    pre.length = k → RetSlot pre r raddr 24 8 → LocalAddr raddr 8 24 → LocalAddr x0 8 24 → LocalAddr x1 8 16 → LocalAddr x2 8 16 →
    (∀ a ∈ l1, a < 10) → (∀ a ∈ l2, a < 10) →
    SliceOf pre l1 (j1, q1) → SliceOf pre l2 (j2, q2) → (l1 ≠ [] → j1 ≠ r) → (l2 ≠ [] → j2 ≠ r) →
    Reaches o (AddExit prog gp fp vp pre r raddr cf callers nb out (addAux l1 l2 0) 0)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 24 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes j1 q1 ++ (u64Bytes l1.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
          ⟨(ptrBytes j2 q2 ++ (u64Bytes l2.length).toList).toArray, x2, 8, .Stack, true, ()⟩])
        acc (callFrame2 (AddTwo.translation_add_two_numbers ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out ch) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub ch out j1 q1 j2 q2 hk hslot hr h0 h1 h2 hd1 hd2 hs1 hs2 hr1 hr2
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, hrl, hR, hR'⟩ := RetSlot.elim24 hslot
  have hA := fun L k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out' i1 i2 i3 i4 i5 i6 i7 (i8 : r' = pre.length) =>
    addAux_summary o prog gp fp vp ns.AddAux h_AddAux p_AddAux hg0 hg1 hgB l1 l2 0 (pre ++ L) k' r' ra' x0' x1' x2' x3' acc' cf' cs' nb' ub' c' out'
      j1 q1 j2 q2 0 i1 i2 i3 i4 i5 i6 i7 (by decide) hd1 hd2 (hs1.append L) (hs2.append L)
      (fun h => by have := hs1.lt h; simp only at this; omega) (fun h => by have := hs2.lt h; simp only at this; omega) (Room.zero _)
  obtain ⟨R, hR0⟩ : ∃ R, R = addAux l1 l2 0 := ⟨_, rfl⟩
  simp only [← hR0] at hA ⊢
  clear hr1 hr2 hslot hR0
  rcases l1 with _ | ⟨a, l1⟩ <;> rcases l2 with _ | ⟨b, l2⟩
  case' cons.nil => obtain ⟨sa1, als1, kd1, dl1, D1, dr1, rfl, hD1, hl1, e13, e11⟩ := hs1.cons
  case' cons.cons => obtain ⟨sa1, als1, kd1, dl1, D1, dr1, rfl, hD1, hl1, e13, e11⟩ := hs1.cons
  case' cons.cons => obtain ⟨sa2, als2, kd2, dl2, D2, dr2, rfl, hD2, hl2, e23, e21⟩ := hs2.cons
  case' nil.cons => obtain ⟨sa2, als2, kd2, dl2, D2, dr2, rfl, hD2, hl2, e23, e21⟩ := hs2.cons
  all_goals (
    obtain ⟨e1, e2, e5, -⟩ := id hs1
    obtain ⟨e3, e4, e6, -⟩ := id hs2
    simp only at e1 e2 e3 e4
    clear hs1 hs2 hd1 hd2
    try simp only [List.length_append] at e13
    try simp only [List.length_append] at e23
    try simp only [byteOf, List.append_assoc, List.cons_append, List.nil_append] at e11
    try simp only [byteOf, List.append_assoc, List.cons_append, List.nil_append] at e21
    simp only [List.length_cons, List.length_nil, Nat.cast_zero, Int.add_zero] at e2 e4 e5 e6
    minirust_facts
    simp only [soloMachine, callFrame2, List.length_cons, List.length_nil, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_to [AddAux.translation_add_aux]
    simp only [dig_zero, List.length_cons, List.length_nil] at hA
    minirust_call_h hA entering 4
    obtain ⟨hsz, p, cap, d, junk, accs, chs, hcap, hd, hbuf, rfl⟩ := hexit
    have hcl : cap ≤ 9223372036854775807 := hbuf.cap_le
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_set] at hbuf
    generalize hn : R.length = n at hsz hcap hd hbuf ⊢
    rcases p with _ | ⟨kb, ab⟩
    · obtain ⟨rfl, -, -⟩ := id hbuf
      obtain rfl : n = 0 := by omega
      simp only [soloMachine, vecHdr, vecPtr, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_store
      minirust_walk_to []
      refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (cap := 0) (p := none) (d := d) prog gp fp vp (by omega) (by omega) (by rw [hn]; exact hd) ?_ rfl ?_)
      · buf_strip; exact hbuf.cast (by simp only [List.length_append, List.length_cons, List.length_nil]; try omega)
      · simp only [hn, vecHdr, vecPtr, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append]; try rfl
    · obtain ⟨hc0, -, -, ⟨-, ha1, ha2⟩, -⟩ := id hbuf
      simp only [soloMachine, vecHdr, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_store
      minirust_walk_to []
      refine Reaches.here (M := BasicMemory) (AddExit.of_bytes (cap := cap) (p := some (kb, ab)) (d := d) prog gp fp vp (by omega) (by omega) (by rw [hn]; exact hd) ?_ rfl ?_)
      · buf_strip; exact hbuf.cast (by simp only [List.length_append, List.length_cons, List.length_nil]; try omega)
      · simp only [hn, vecHdr, vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append]; try rfl)

end

end MiniRust.VGTest.VE0045
