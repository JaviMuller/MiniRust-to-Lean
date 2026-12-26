import MiniRustStd.Str.WindowsShort
import MiniRustTools.Speed.Seal
import MiniRustTools.Types.Literals

/-!
# The search for a needle: the loop

One window is compared with the needle in each round (`==` of slices).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas

/-- **The loop**, by induction on the bytes left: `hl` those before the first window. -/
theorem winLoop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : WinLoop.Names) (hb : WinLoop.Body prog ns) (hp : WinLoop.Ptrs fp ns)
    (r : Nat) (raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 : Int)
    (hr : LocalAddr raddr 1 1) (hx0 : LocalAddr x0 1 1) (hx1 : LocalAddr x1 8 8) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 8) (ha6 : LocalAddr a6 1 0)
    (ha9 : LocalAddr a9 8 8) (ha18 : LocalAddr a18 8 8) (ha20 : LocalAddr a20 1 0) (ha23 : LocalAddr a23 1 0) (ha25 : LocalAddr a25 1 0) (ha27 : LocalAddr a27 1 1)
    (ha4 : LocalAddr a4 1 0) (ha5 : LocalAddr a5 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (kx : Nat) (ax : Int) (hax : LocalAddr ax 8 24) (ke : Nat) (ae : Int) (hae : LocalAddr ae 8 16) (kn : Nat) (pn : Int) (nd : List UInt8) (hnd : 0 < nd.length)
    (kh : Nat) (ah : Int) (alh : Align) (kdh : AllocationKind) (dl dr : Bytes) (Hl : Nat) (hah : LocalAddr ah 1 (dl.length + Hl + dr.length)) (hHl : Hl < 9223372036854775808)
    (hxr : kx ≠ r) (hhr : kh ≠ r) (her : ke ≠ r) (hnr : kn ≠ r) (hxh : kx ≠ kh) (hxe : kx ≠ ke) (hxn : kx ≠ kn) :
    ∀ (ht hl : List UInt8) (pre : List Allocation) (p : Int) (d9 d18 : Array (AbstractByte BasicProvenance)) (J : List Allocation) (accs : List Access) (c : Nat),
      RetSlot pre r raddr 1 1 → hl.length + ht.length = Hl → p = ah + dl.length + hl.length →
      pre[kx]? = some ⟨(winBytes kh p ht.length nd.length).toArray, ax, 8, .Stack, true, ()⟩ →
      pre[ke]? = some ⟨(ptrBytes kn pn ++ (u64Bytes nd.length).toList).toArray, ae, 8, .Stack, true, ()⟩ →
      pre[kh]? = some ⟨(dl ++ strBytes (hl ++ ht) ++ dr).toArray, ah, alh, kdh, true, ()⟩ →
      SliceHas 1 1 pre nd.length nd (some (kn, pn)) →
      d9.size = 8 → d18.size = 8 → (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) →
      ReachesF o (callers.length + 2)
        (CallExit prog gp fp vp (pre.set kx ⟨(winBytes kh (p + winUsed nd ht) (ht.length - winUsed nd ht : Nat) nd.length).toArray, ax, 8, .Stack, true, ()⟩)
          r raddr 1 #[.Init (if hasSub nd ht then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ winLocals kx ax ke ae x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 d9 d18 J) accs
          (winFrame ns pre.length r raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 nb ub :: cf :: callers) out c) := by
  minirust_sealed
    intro ht
    have hb0 := hb
    have hp0 := hp
    induction ht with
    | nil =>
      intro hl pre p d9 d18 J accs c hslot hlen hpp hW hE hH hN s9 s18 hj
      exact winLoop_short o prog gp fp vp ns hb hp r raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hr hx0 hx1 hx2 hx3 ha6 ha9 ha18 ha20 ha23 ha25 ha27 ha4 ha5
        cf callers nb ub out kx ax hax ke ae hae kn pn nd hnd kh ah alh kdh dl dr Hl hah hHl hxr hhr her hnr hxh hxe hxn [] hl pre p d9 d18 J accs c hslot hlen hpp hW hE hH hN s9 s18 hj hnd
    | cons b t ih =>
      intro hl pre p d9 d18 J accs c hslot hlen hpp hW hE hH hN s9 s18 hj
      by_cases hs : (b :: t).length < nd.length
      · exact winLoop_short o prog gp fp vp ns hb hp r raddr x0 x1 x2 x3 a6 a9 a18 a20 a23 a25 a27 a4 a5 hr hx0 hx1 hx2 hx3 ha6 ha9 ha18 ha20 ha23 ha25 ha27 ha4 ha5
          cf callers nb ub out kx ax hax ke ae hae kn pn nd hnd kh ah alh kdh dl dr Hl hah hHl hxr hhr her hnr hxh hxe hxn (b :: t) hl pre p d9 d18 J accs c hslot hlen hpp hW hE hH hN s9 s18 hj hs
      -- what the loop's result is, by whether the first window is the needle
      have hU1 : (b :: t).take nd.length = nd → hasSub nd (b :: t) = true ∧ winUsed nd (b :: t) = 1 := fun h => by
        rw [hasSub, winUsed, ite_eq_right hs, ite_eq_left h, decide_eq_true h]; exact ⟨rfl, rfl⟩
      have hU2 : ¬ (b :: t).take nd.length = nd → hasSub nd (b :: t) = hasSub nd t ∧ winUsed nd (b :: t) = winUsed nd t + 1 := fun h => by
        rw [hasSub, winUsed, ite_eq_right hs, ite_eq_right h, decide_eq_false h]; exact ⟨Bool.false_or _, rfl⟩
      obtain ⟨PX, hPX⟩ : ∃ PX, PX = pre.set kx ⟨(winBytes kh (p + winUsed nd (b :: t)) ((b :: t).length - winUsed nd (b :: t) : Nat) nd.length).toArray, ax, 8, .Stack, true, ()⟩ := ⟨_, rfl⟩
      obtain ⟨V, hV⟩ : ∃ V : UInt8, V = if hasSub nd (b :: t) then 1 else 0 := ⟨_, rfl⟩
      rw [← hPX, ← hV]
      have hX1 : (b :: t).take nd.length = nd → PX = pre.set kx ⟨(winBytes kh (p + 1) t.length nd.length).toArray, ax, 8, .Stack, true, ()⟩ ∧ V = 1 := fun h => by
        rw [hPX, hV, (hU1 h).1, (hU1 h).2]; exact ⟨by simp, rfl⟩
      have hX2 : ¬ (b :: t).take nd.length = nd → PX = pre.set kx ⟨(winBytes kh (p + 1 + winUsed nd t) (t.length - winUsed nd t : Nat) nd.length).toArray, ax, 8, .Stack, true, ()⟩ ∧
          V = if hasSub nd t then 1 else 0 := fun h => by
        rw [hPX, hV, (hU2 h).1, (hU2 h).2]
        refine ⟨?_, rfl⟩
        rw [List.length_cons, Nat.add_sub_add_right, show p + ((winUsed nd t + 1 : Nat) : Int) = p + 1 + winUsed nd t by push_cast; omega]
      clear hPX hV hU1 hU2
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := Bytes.eightArray s9
      obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := Bytes.eightArray s18
      minirust_open hb hp
      obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
      have hkx := List.lt_length_of_getElem?_some hW
      have hm' : (nd.length : Int) < 9223372036854775808 := by have := hN.ref.count (by decide); omega
      -- the window
      have hwin : SliceHas 1 1 pre nd.length ((b :: t).take nd.length) (some (kh, p)) := by
        refine ⟨ah, alh, kdh, dl ++ strBytes hl, strBytes ((b :: t).drop nd.length) ++ dr, ?_, by rw [List.length_take]; omega, by simp only [List.length_append, strBytes, List.length_map]; omega,
          by simp, ⟨by simp, hah.2.1, ?_⟩, by omega⟩
        · rw [hH]; congr 3
          conv => lhs; rw [← List.take_append_drop nd.length (b :: t)]
          simp only [strBytes, List.map_append, List.append_assoc]
        · have := hah.2.2
          simp only [List.length_append, strBytes, List.length_map, List.length_take, List.length_drop]; omega
      simp only [List.length_cons] at hs hlen
      -- in the haystack's own length: `hlen` is hidden during the walk
      have hsb : (strBytes (hl ++ b :: t)).length = Hl := by simp [strBytes]; omega
      have hm : (t.length : Int) + 1 < 9223372036854775808 := by omega
      have hs' : (nd.length : Int) ≤ t.length + 1 := by omega
      have hn0 : (0 : Int) < nd.length := by omega
      -- `simp` writes `nd.length = 0` as `nd = []`, which `omega` cannot refute
      have hne : nd ≠ [] := List.ne_nil_of_length_pos hnd
      have hp0 : 0 < p := by have := hah.2.1; omega
      have hp1 : p + (t.length + 1) < 18446744073709551616 := by have := hah.2.2; omega
      have hpl : ah + dl.length ≤ p := by omega
      have hph : p + (t.length + 1) ≤ ah + dl.length + Hl := by omega
      -- the needle's allocation: without it the walk stops at the needle's reference, and its pointer's bytes stay undecided
      obtain ⟨na, nal, nkd, nl, nr, hNl, -, hNe, -, hNa, -⟩ := id hN
      obtain ⟨-, hna0, hna1⟩ := hNa
      -- the walk replaces `pn` by its value: before `hC`, so that both use the same
      subst hNe
      have hpn0 : 0 < na + nl.length := by omega
      have hpn1 : na + nl.length + nd.length < 18446744073709551616 := by omega
      have hsn : (strBytes nd).length = nd.length := by simp [strBytes]
      have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out => sliceEq_summary o prog gp fp vp ns.SliceEq .Unsigned 1 h_SliceEq p_SliceEq (.inl rfl)
        pre k r raddr x0 x1 x2 acc cf callers nb ub c out (some (kh, p)) nd.length ((b :: t).take nd.length) (some (kn, na + nl.length)) nd.length nd nd.length nd.length
      simp only [vecPtr, ptrBytes, u64Bytes, Int.toNat_natCast, List.toList_toArray, List.cons_append, List.nil_append] at hC
      have hE0 := hE
      rw [show (((b :: t).length : Nat) : Int) = (t.length : Int) + 1 by simp] at hW
      simp only [winBytes, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hW hE
      have keep : Unit → _ := fun _ => And.intro ih (And.intro hlen (And.intro hpp (And.intro hE0 (And.intro hH (And.intro hN (And.intro hslot (And.intro hX1 hX2)))))))
      clear ih hpp hlen hE0 hX1 hX2
      minirust_facts
      simp only [winFrame, winLocals, soloMachine, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
      minirust_walk_at [SliceEq.cmp_eq] hC entering 3
      by_cases hq : (b :: t).take nd.length = nd
      · rw [ite_eq_left hq]
        -- the comparison returns to a closure: first back to the loop's own function
        minirust_walk_to_top [WinLoop.Windows_try_fold]
        minirust_walk_to_block 12 0
        obtain ⟨ih, hlen, hpp, hE0, hH0, hN0, hslot0, hX1, hX2⟩ := keep ()
        rw [(hX1 hq).1, (hX1 hq).2]
        simp only [winBytes, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
        minirust_run 24
        minirust_return_junk
      · rw [ite_eq_right hq]
        minirust_walk_to_top [WinLoop.Windows_try_fold]
        minirust_walk_to_block 1 0
        obtain ⟨ih, hlen, hpp, hE0, hH0, hN0, hslot0, hX1, hX2⟩ := keep ()
        have h := fun d9 d18 J accs c h9 h18 hJ => ih (hl ++ [b]) (pre.set kx ⟨(winBytes kh (p + 1) t.length nd.length).toArray, ax, 8, .Stack, true, ()⟩) (p + 1) d9 d18 J accs c
          (by unfold RetSlot at hslot0 ⊢; rwa [List.getElem?_set_ne hxr]) (by simp; omega) (by simp; omega) (List.getElem?_set_self hkx)
          (by rw [List.getElem?_set_ne hxe]; exact hE0) (by rw [List.getElem?_set_ne hxh, hH0]; simp) (hN0.set hxn _) h9 h18 hJ
        rw [List.set_set, ← (hX2 hq).1, ← (hX2 hq).2] at h
        simp only [List.length_set] at h
        simp only [winFrame, winLocals, winBytes, soloMachine, u64Bytes, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.toList_toArray, Int.toNat_natCast] at h
        exact h _ _ _ _ _ (by rfl) (by rfl) (by minirust_junk_parts)

end MiniRust.Library
