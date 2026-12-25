import MiniRustStd.Bundles.Iter
import MiniRustStd.Iter.RangeNext
import MiniRustTools.Closures.RefCallIn
import MiniRustTools.Types.Literals

/-!
# `<Range<usize> as Iterator>::fold` with `map_fold`'s closure

The loop by induction on the numbers left, over a row of calls (`FoldRow`); then the closure is dropped.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `Range::fold`'s frame at the head of its loop (block 1). -/
def rangeFoldFrame (ns : RangeFoldUnit.Names) (tot : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral k : Nat)
    (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RangeFoldUnit.Range_fold ns tot fl fs fa xt rt rs ral rs
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 5⟩, ())⟩),
      (⟨16⟩, ⟨a16, some (⟨k + 6⟩, ())⟩), (⟨18⟩, ⟨a18, some (⟨k + 7⟩, ())⟩), (⟨19⟩, ⟨a19, some (⟨k + 8⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 9⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 10⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the range `i..e`, the closure's environment `eb`, the last discriminant. -/
def rangeFoldLocals (i e : Int) (eb : Bytes) (d9 : Array (AbstractByte BasicProvenance)) (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) :
    List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨u64Bytes i ++ u64Bytes e, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩,
   ⟨eb.toArray, x3, 8, .Stack, true, ()⟩, ⟨#[], a6, 1, .Stack, true, ()⟩, ⟨d9, a9, 8, .Stack, true, ()⟩, ⟨#[], a16, 1, .Stack, true, ()⟩,
   ⟨#[], a18, 1, .Stack, true, ()⟩, ⟨#[.Init 1 none], a19, 1, .Stack, true, ()⟩, ⟨#[], a4, 1, .Stack, true, ()⟩,
   ⟨#[], a5, 1, .Stack, true, ()⟩]

/-- **The loop of `Range::fold`**, by induction on the numbers left. -/
theorem rangeFoldUnit_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeFoldUnit.Names) (tot : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : RangeFoldUnit.Body prog ns tot fl fs fa xt rt rs ral rs) (hp : RangeFoldUnit.Ptrs fp ns) (htot8 : tot % 8 = 0) (htot : tot ≤ I64_MAX)
    (e : Nat) (he : e < U64_MOD) (eb' : Bytes) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb' mid post)
    (k r : Nat) (raddr x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 tot)
    (h6 : LocalAddr a6 1 0) (h9 : LocalAddr a9 8 8) (h16 : LocalAddr a16 1 0) (h18 : LocalAddr a18 1 0) (h19 : LocalAddr a19 1 1)
    (h4 : LocalAddr a4 1 0) (h5 : LocalAddr a5 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 0 1) :
    ∀ (j i : Nat) (eb : Bytes) (pre junk : List Allocation) (d9 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      j = e - i → i < U64_MOD → pre.length = k → eb.length = tot → d9.size = 8 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun _ => True) ns.MapFoldCallUnit.map_fold__closure_0_ tot 8 unitV usizeV (fun i => (u64Bytes i).toList) [] eb' mid j i [] eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (rangeFoldLocals i e eb d9 x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 ++ junk)) acc
          (rangeFoldFrame ns tot fl fs fa xt rt rs ral k x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  minirust_forget MapFoldCallUnit
  minirust_forget MapFoldDrop
  intro j
  induction j with
  | zero =>
    intro i eb pre junk d9 acc c hij hi64 hk heb hd9 hj hrow
    obtain ⟨-, rfl, rfl⟩ := hrow
    obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
    obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
    have hl1 := hdrop.1
    obtain ⟨⟨pd, hpd⟩, _, lsd, bld, std, rfl, hnd, hD⟩ := hdrop.call
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
    subst hk
    subst heb
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [rangeFoldLocals, rangeFoldFrame, soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [RangeNext.range_next]
    minirust_call' (rangeNext_none_summary o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext i e (by omega) (by omega) (by omega)) entering 2
    simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
      List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.glueFn]
    minirust_call' hD entering 2
    simp only [soloMachine, ← hl1] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts
  | succ j ih =>
    intro i eb pre junk d9 acc c hij hi64 hk heb hd9 hj hrow
    subst hk
    obtain ⟨-, -, a1, e1, m, hc, -, ha1, hrow⟩ := hrow
    obtain rfl : a1 = [] := List.eq_nil_of_length_eq_zero ha1
    have hl1 := hc.1
    have he1 := hc.2.1
    replace ih := ih (i + 1) e1 m
    replace ih := fun junk d9 acc c h2 h3 => ih junk d9 acc c (by omega) (by omega) hl1 (he1.trans heb) h2 h3 hrow
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
    subst heb
    dsimp only [unitV, usizeV] at hC hpc hnc
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [rangeFoldLocals, rangeFoldFrame, soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [RangeNext.range_next]
    minirust_call' (rangeNext_some_summary o prog gp fp vp ns.RangeNext h_RangeNext p_RangeNext i e (by omega) (by omega) (by omega)) entering 2
    simp only [soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 hC entering 4
    simp only [soloMachine, ptrBytes, ← hl1] at ⊢
    minirust_steps_to_block 1 0
    simp only [Int.natCast_add, Int.cast_ofNat_Int] at ih
    simp only [hl1] at ⊢
    refine ih (junk ++ _) _ _ _ ?h8 ?hj
    case h8 => rfl
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hj a h
    · clear ha
      revert a h
      minirust_junk_parts

/-- **`<Range<usize> as Iterator>::fold`** with the accumulator `()` and a closure that has a drop: the calls of the closure on
`s`, …, `e - 1`, then its drop. -/
theorem rangeFoldUnit (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeFoldUnit.Names) (tot : Nat) (fl : List (Nat × Ty)) (fs fa : Nat) (xt rt : Ty) (rs ral : Nat)
    (hb : RangeFoldUnit.Body prog ns tot fl fs fa xt rt rs ral rs) (hp : RangeFoldUnit.Ptrs fp ns) (htot8 : tot % 8 = 0) (htot : tot ≤ I64_MAX) (h24 : 24 ≤ tot)
    (s e : Nat) (hs : s < U64_MOD) (he : e < U64_MOD) (eb eb' : Bytes) (pre mid post : List Allocation) (heb : eb.length = tot)
    (vE : Val BasicMemory) (hE : TypedAt pre (mapFoldV tot fl fs fa).ty vE eb)
    (hrow : FoldRow o prog gp fp vp (fun _ => True) ns.MapFoldCallUnit.map_fold__closure_0_ tot 8 unitV usizeV (fun i => (u64Bytes i).toList) [] eb' mid (e - s) s [] eb pre)
    (hdrop : EnvDropsTo o prog gp fp vp ns.MapFoldDrop.ptr_drop_in_place 8 eb' mid post) :
    Fn3To o prog gp fp vp ns.Range_fold rangeV unitV (mapFoldV tot fl fs fa) unitV
      ((u64Bytes s).toList ++ (u64Bytes e).toList) [] eb pre [] post := by
  have hb0 := hb
  have hp0 := hp
  have hl := hrow.length_eq
  have hl' := hdrop.1
  minirust_open hb hp
  minirust_forget MapFoldCallUnit
  minirust_forget MapFoldDrop
  refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, RangeFoldUnit.Range_fold ns tot fl fs fa xt rt rs ral rs, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) (by omega) hrl
  replace hE := hE.append L
  replace hrow := hrow.append (fun _ _ h => h) L
  replace hdrop := hdrop.append L
  clear hrl hl hl'
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  generalize mid ++ L = mid at *
  subst hk
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  have hn : eb ≠ [] := List.ne_nil_of_length_pos (by omega)
  subst heb
  dsimp only [unitV, rangeV, mapFoldV, forEachV, writerV] at *
  minirust_facts
  simp only [callFrame3, soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_zero,
    List.toList_toArray] at ⊢
  minirust_steps_to_block 1 0
  refine rangeFoldUnit_loop o prog gp fp vp ns _ fl fs fa xt rt rs ral hb0 hp0 htot8 htot e he eb' mid post hdrop _ r raddr _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cf callers nb ub out hslot (e - s) s eb pre [] _ _ _ rfl hs rfl rfl rfl ?_ hrow
  all_goals first | (minirust_call_side; done) | simp

end MiniRust.Library
