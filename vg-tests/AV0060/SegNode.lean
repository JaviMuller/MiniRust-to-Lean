import AV0060.SegBasic
import MiniRustStd.Memory.BoxNew

/-! Summary of `node`. -/

namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload
attribute [-minirust_unfold] Ty.decode_tuple_cons

attribute [local minirust_unfold] NodeF.c0 NodeF.c1 NodeF.c2

/-- The frame of a function of five arguments right after its `Call`. -/
def callFrame5 (f : Function) (b : Nat) (k : Nat) (x0 x1 x2 x3 x4 x5 : Int) (nb : BbName)
    (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := f
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨4⟩, ⟨x4, some (⟨k + 4⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨k + 5⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := 0
    extra := () }

macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| exact TypedAt.append (by assumption) _)

theorem callJunk_mono {n n' : Nat} {ids ids' : List Nat} {J : List Allocation} (h : CallJunk n ids J) (e : n = n')
    (hs : ∀ k ∈ ids, k ∈ ids') : CallJunk n' ids' J := by
  subst e
  intro j a hj
  rcases h j a hj with h | ⟨h, h'⟩
  · exact .inl h
  · exact .inr ⟨h, hs _ h'⟩

/-- `node(low, high, val, l, r)`. -/
theorem node_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : NodeF.Names) (hb : NodeF.Body prog ns) (hp : NodeF.Ptrs fp ns)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNew.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < U64_MOD) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 x4 x5 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (lo hi v : Int) (vl vr : Val BasicMemory) (bl br : Bytes),
      pre.length = k → RetSlot pre r raddr 40 8 → LocalAddr raddr 8 40 →
      LocalAddr x0 8 40 → LocalAddr x1 8 8 → LocalAddr x2 8 8 → LocalAddr x3 8 8 → LocalAddr x4 8 40 → LocalAddr x5 8 40 →
      I64_MIN ≤ lo → lo < TWO_POW_63 → I64_MIN ≤ hi → hi < TWO_POW_63 → I64_MIN ≤ v → v < TWO_POW_63 →
      TypedAt pre nTy vl bl → TypedAt pre nTy vr br → bl.length = 40 → br.length = 40 →
      Reaches o (fun m => ∃ (kl : Nat) (al : Int) (kr : Nat) (ar : Int), k ≤ kl ∧ kl < kr ∧ BoxAddr al 40 ∧ BoxAddr ar 40 ∧
          CallExitH prog gp fp vp pre r raddr 8 (nB v lo hi (some (kl, al)) (some (kr, ar))).toArray [kl, kr]
            (fun allocs => allocs[kl]? = some ⟨bl.toArray, al, 8, .Heap, true, ()⟩ ∧ allocs[kr]? = some ⟨br.toArray, ar, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 40 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(i64Bytes lo).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(i64Bytes hi).toArray, x2, 8, .Stack, true, ()⟩, ⟨(i64Bytes v).toArray, x3, 8, .Stack, true, ()⟩,
                   ⟨bl.toArray, x4, 8, .Stack, true, ()⟩, ⟨br.toArray, x5, 8, .Stack, true, ()⟩])
          acc (callFrame5 (NodeF.translation_node ns) 7 k x0 x1 x2 x3 x4 x5 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 x3 x4 x5 acc cf callers nb ub c out lo hi v vl vr bl br hk hslot hr h0 h1 h2 h3 h4 h5 g0 g1 g2 g3 g4 g5 tl tr hbl hbr
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, hrl, hR, hR'⟩ := elim40 hslot
  have tl' := tl
  have tr' := tr
  obtain ⟨hdecl, hencl, hchkl, habil, hretl⟩ := tl'
  obtain ⟨hdecr, hencr, hchkr, habir, hretr⟩ := tr'
  simp only [nTy, Entry.optPtrTy, Entry.boxPtrTy, Entry.headL] at hdecl hencl hchkl habil hretl hdecr hencr hchkr habir hretr
  have htl : bl.take 40 = bl := List.take_of_length_le (by omega)
  have htr : br.take 40 = br := List.take_of_length_le (by omega)
  have hnl : bl ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnr : br ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- as two inequalities: an equation would be a rewrite rule, and a store of `bl` would run byte by byte
  have hbl1 : bl.length ≤ 40 := by omega
  have hbl2 : 40 ≤ bl.length := by omega
  have hbr1 : br.length ≤ 40 := by omega
  have hbr2 : 40 ≤ br.length := by omega
  have hbl3 : @List.length (Byte BasicMemory) bl ≤ 40 := hbl1
  have hbl4 : 40 ≤ @List.length (Byte BasicMemory) bl := hbl2
  have hbr3 : @List.length (Byte BasicMemory) br ≤ 40 := hbr1
  have hbr4 : 40 ≤ @List.length (Byte BasicMemory) br := hbr2
  clear hbl hbr
  minirust_facts
  simp only [callFrame5, soloMachine, i64Bytes, i64LE, Array.replicate, List.replicate_succ,
        List.replicate_zero, List.map_cons, List.map_nil] at ⊢
  minirust_steps_to [BoxNew.Box_new]
  minirust_call_h (boxNew_summary o prog gp fp vp ns.BoxNew nTy 40 h_BoxNew p_BoxNew rfl (by decide) (by decide)
    ag kg hg hag hag' vl bl (by omega)) entering 2
  obtain ⟨kl, al, hkl, ⟨hal, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  obtain ⟨hal0, hal1, hal2⟩ := hal
  obtain ⟨j, rfl⟩ : ∃ j, kl = pre.length + (j + 13) := ⟨kl - (pre.length + 13), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  clear hdecl hencl hchkl habil hretl
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [BoxNew.Box_new]
  minirust_call_h (boxNew_summary o prog gp fp vp ns.BoxNew nTy 40 h_BoxNew p_BoxNew rfl (by decide) (by decide)
    ag kg hg hag hag' vr br (by omega)) entering 2
  obtain ⟨kr, ar, hkr, ⟨har, hfr2⟩, junk2, accs2, chs2, hcj2, hpost2, rfl⟩ := hexit
  minirust_fresh hfr2
  obtain ⟨har0, har1, har2⟩ := har
  obtain ⟨j2, rfl⟩ : ∃ j2, kr = pre.length + (junk.length + (j2 + 3) + 13) :=
    ⟨kr - (pre.length + junk.length + 16), by omega⟩
  minirust_lookup at hpost2
  replace hpost2 : junk2[j2]? = some _ := getElem?_of_index_eq hpost2 (by omega)
  have hjl2 : j2 < junk2.length := (List.getElem?_eq_some_iff.mp hpost2).1
  have hJ2' := fun hh : j2 < junk2.length => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost2)
  clear hdecr hencr hchkr habir hretr
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 300
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 13), al, pre.length + (junk.length + (j2 + 3) + 13), ar, by omega, by omega, ⟨hal0, hal1, by omega⟩, ⟨har0, har1, by omega⟩, ?_⟩
  unfold CallExitH
  simp only [nB, optPtrBytes, ptrBytes, i64Bytes, i64LE, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true, reduceCtorEq, false_and, or_false]
    refine ⟨callJunk_mono hcj (by simp only [List.length_append, List.length_cons, List.length_nil]) (by simp),
      callJunk_mono hcj2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by simp)⟩
  · refine ⟨?_, ?_⟩
    · minirust_lookup
      exact getElem?_of_index_eq hpost (by omega)
    · minirust_lookup
      exact getElem?_of_index_eq hpost2 (by omega)

end MiniRust.VGTest.AV0060
