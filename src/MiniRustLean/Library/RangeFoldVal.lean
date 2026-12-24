import MiniRustLean.Library.BundlesFold
import MiniRustLean.Library.ScalarFns
import MiniRustLean.Proof.RefCallIn
/-!
# `Range::fold` with an accumulator of 8 bytes

For any closure given by a row of its calls (`FoldRow`), and any integer type given by its `next` (`RangeNextIs`).
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- `Option<u64>` (and `Option<usize>`). -/
abbrev optU64V : VTy := ⟨optIntTy .Unsigned, 16, 8⟩

/-- The runs of `next` (the function `f`) on `&mut` of a range that holds the bytes `a`: it returns `res` and leaves the bytes `a'`. -/
def RangeNextRuns (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (f : Function) (st : Nat) (a a' res : Array (AbstractByte BasicProvenance)) : Prop :=
  ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (kd : AllocationKind),
    pre.length = k → RetSlot pre r raddr 16 8 → LocalAddr raddr 8 16 → LocalAddr x0 8 16 → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨a, ax, 8, kd, true, ()⟩ → LocalAddr ax 8 16 → kx ≠ r →
    Reaches o (CallExit prog gp fp vp (pre.set kx ⟨a', ax, 8, kd, true, ()⟩) r raddr 8 res cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)

/-- **`n` is `<Range<u64> as Iterator>::next`** (or `Range<usize>`'s): `Some(s)` and the range `s + 1..e` if `s < e`, else `None`. -/
def RangeNextIs (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (n : FnName) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn optU64V.ty (mutRefTy 16 8) ls bl st ∧ FnIn prog n f ∧
  (∀ s e : Nat, e < 18446744073709551616 → s < e →
    RangeNextRuns o prog gp fp vp f st (u64Bytes s ++ u64Bytes e) (u64Bytes (s + 1 : Int) ++ u64Bytes e) (u64Bytes 1 ++ u64Bytes s)) ∧
  ∀ s e : Nat, s < 18446744073709551616 → e ≤ s →
    RangeNextRuns o prog gp fp vp f st (u64Bytes s ++ u64Bytes e) (u64Bytes s ++ u64Bytes e) (u64Bytes 0 ++ Array.replicate 8 .Uninit)

/-- `Range::fold`'s frame at the head of its loop (block 1), for an accumulator of 8 bytes. -/
def rangeFoldValFrame (ns : RangeFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (k : Nat)
    (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := RangeFold.Range_fold ns es ea fl
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 5⟩, ())⟩),
      (⟨16⟩, ⟨a16, some (⟨k + 6⟩, ())⟩), (⟨18⟩, ⟨a18, some (⟨k + 7⟩, ())⟩), (⟨19⟩, ⟨a19, some (⟨k + 8⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 9⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 10⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the range `i..e`, the first accumulator `a0`, the present one `ab`, the closure's environment `eb`, the last discriminant. -/
def rangeFoldValLocals (i e : Int) (a0 ab eb : Bytes) (ea : Nat) (d9 : Array (AbstractByte BasicProvenance)) (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) :
    List Allocation :=
  [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩, ⟨u64Bytes i ++ u64Bytes e, x1, 8, .Stack, true, ()⟩, ⟨a0.toArray, x2, 8, .Stack, true, ()⟩,
   ⟨eb.toArray, x3, ea, .Stack, true, ()⟩, ⟨#[], a6, 1, .Stack, true, ()⟩, ⟨d9, a9, 8, .Stack, true, ()⟩, ⟨#[], a16, 1, .Stack, true, ()⟩,
   ⟨#[], a18, 1, .Stack, true, ()⟩, ⟨#[.Init 1 none], a19, 1, .Stack, true, ()⟩, ⟨ab.toArray, a4, 8, .Stack, true, ()⟩,
   ⟨#[], a5, 1, .Stack, true, ()⟩]

/-- **The loop of `Range::fold`** with an accumulator of 8 bytes, by induction on the numbers left. -/
theorem rangeFoldVal_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : RangeFold.Body prog ns es ea fl) (hp : RangeFold.Ptrs fp ns)
    (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807) (hnx : RangeNextIs o prog gp fp vp ns.range_next)
    (e : Nat) (he : e < 18446744073709551616) (res eb' a0 : Bytes) (ha0 : a0.length = 8) (post : List Allocation)
    (k r : Nat) (raddr x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int)
    (hr : LocalAddr raddr 8 8) (hx0 : LocalAddr x0 8 8) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 8 8) (hx3 : LocalAddr x3 ea es)
    (h6 : LocalAddr a6 1 0) (h9 : LocalAddr a9 8 8) (h16 : LocalAddr a16 1 0) (h18 : LocalAddr a18 1 0) (h19 : LocalAddr a19 1 1)
    (h4 : LocalAddr a4 8 8) (h5 : LocalAddr a5 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot post r raddr 8 8) :
    ∀ (j i : Nat) (ab eb : Bytes) (pre junk : List Allocation) (d9 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      j = e - i → i < 18446744073709551616 → pre.length = k → ab.length = 8 → (∃ v, TypedAt pre (.Int ⟨.Unsigned, 8⟩) v ab) → eb.length = es → d9.size = 8 →
      (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun _ => True) ns.sum__closure_0_ es ea ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ usizeV (fun i => (u64Bytes i).toList) res eb' post j i ab eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp post r raddr 8 res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ (rangeFoldValLocals i e a0 ab eb ea d9 x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 ++ junk)) acc
          (rangeFoldValFrame ns es ea fl k x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_open hb hp
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := Bytes.eight ha0
  intro j
  induction j with
  | zero =>
    intro i ab eb pre junk d9 acc c hij hi64 hk hab hva heb hd9 hj hrow
    obtain ⟨rfl, rfl, rfl⟩ := hrow
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hrl, hR, hR'⟩ := hslot.elim8
    obtain ⟨⟨pn, hpn⟩, _, lsn, bln, stn, rfl, hnn, HS, HZ⟩ := hnx
    have HN := HZ i e hi64 (by omega)
    clear HS HZ
    dsimp only [RangeNextRuns] at HN
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hab
    obtain ⟨va, hva⟩ := hva
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
    subst hk
    dsimp only [optU64V, usizeV] at *
    simp only [FnIn, FnAt, Map.get?] at *
    subst heb
    rcases (show eb = [] ∨ eb ≠ [] by exact Classical.em _) with rfl | hne
    all_goals
      (try simp only [List.length_nil] at *)
      minirust_facts
      simp only [rangeFoldValLocals, rangeFoldValFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, List.toList_toArray] at ⊢
      minirust_steps_to_top [MiniRust.refFn]
      minirust_call2 HN entering 2
      simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, List.toList_toArray] at ⊢
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      unfold CallExit
      refine ⟨_, _, _, ?_, rfl⟩
      minirust_junk_parts
  | succ j ih =>
    intro i ab eb pre junk d9 acc c hij hi64 hk hab hva heb hd9 hj hrow
    obtain ⟨-, -, a1, e1, m, hc, hva1, ha1, hrow⟩ := hrow
    have hl1 := hc.1
    have he1 := hc.2.1
    replace ih := ih (i + 1) a1 e1 m
    replace ih := fun junk d9 acc c h2 h3 => ih junk d9 acc c (by omega) (by omega) (hl1.trans hk) ha1 hva1 (he1.trans heb) h2 h3 hrow
    obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
    obtain ⟨⟨pn, hpn⟩, _, lsn, bln, stn, rfl, hnn, HS, HZ⟩ := hnx
    have HN := HS i e he (by omega)
    clear HS HZ
    dsimp only [RangeNextRuns] at HN
    clear hrow hc
    obtain ⟨va1, hva1⟩ := hva1
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := Bytes.eight ha1
    obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hva1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := Bytes.eight hab
    obtain ⟨va, hva⟩ := hva
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hva
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
    subst hk
    dsimp only [optU64V, usizeV] at *
    simp only [FnIn, FnAt, Map.get?] at *
    subst heb
    rcases (show eb = [] ∨ eb ≠ [] by exact Classical.em _) with rfl | hne
    all_goals
      (try simp only [List.length_nil] at hdec henc hchk habi hret hC hpc hnc hx3 hesa hes ih)
      minirust_facts
      simp only [rangeFoldValLocals, rangeFoldValFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, List.toList_toArray] at ⊢
      minirust_steps_to_top [MiniRust.refFn]
      minirust_call2 HN entering 2
      simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, List.toList_toArray] at ⊢
      minirust_steps_to_top [MiniRust.fn3]
      minirust_call2 hC entering 4
      simp only [soloMachine, ptrBytes, ← hl1] at ⊢
      minirust_steps_to_block 1 0
      simp only [rangeFoldValLocals, rangeFoldValFrame, soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, List.toList_toArray, Int.natCast_add, Int.cast_ofNat_Int] at ih
      simp only [hl1] at ⊢
      refine ih (junk ++ _) _ _ _ rfl ?_
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hj a h
      · clear ha
        revert a h
        minirust_junk_parts

/-- **`<Range<u64> as Iterator>::fold`** (and `Range<usize>`'s) with an accumulator of 8 bytes: the calls of the closure on `s`, …, `e - 1`; `res` is what the
last one returns. -/
theorem rangeFoldVal (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeFold.Names) (es ea : Nat) (fl : List (Nat × Ty)) (hb : RangeFold.Body prog ns es ea fl) (hp : RangeFold.Ptrs fp ns)
    (hea : ElemAlign ea) (hesa : es % ea = 0) (hes : es ≤ 9223372036854775807) (hnx : RangeNextIs o prog gp fp vp ns.range_next)
    (s e : Nat) (hs : s < 18446744073709551616) (he : e < 18446744073709551616) (a0 eb res eb' : Bytes) (pre post : List Allocation)
    (ha0 : a0.length = 8) (heb : eb.length = es) (vA vE : Val BasicMemory) (hA : TypedAt pre (.Int ⟨.Unsigned, 8⟩) vA a0)
    (hE : TypedAt pre (.Tuple fl ⟨es, ea, none⟩ none) vE eb)
    (hrow : FoldRow o prog gp fp vp (fun _ => True) ns.sum__closure_0_ es ea ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ usizeV (fun i => (u64Bytes i).toList) res eb' post (e - s) s a0 eb pre) :
    Fn3To o prog gp fp vp ns.Range_fold rangeV ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩ ⟨.Tuple fl ⟨es, ea, none⟩ none, es, ea⟩ ⟨.Int ⟨.Unsigned, 8⟩, 8, 8⟩
      ((u64Bytes s).toList ++ (u64Bytes e).toList) a0 eb pre res post := by
  have hb0 := hb
  have hp0 := hp
  have hl := hrow.length_eq
  minirust_open hb hp
  refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, RangeFold.Range_fold ns es ea fl, _, _, _, rfl, by assumption, ?_⟩
  intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
  replace hslot := hslot.swap (P' := post) (by omega) hrl
  replace hE := hE.append L
  replace hA := hA.append L
  replace hrow := hrow.append (fun _ _ h => h) L
  clear hrl hl
  generalize pre ++ L = pre at *
  generalize post ++ L = post at *
  subst hk
  have hA0 := hA
  have ha00 := ha0
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := Bytes.eight ha0
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
  obtain ⟨hdecA, hencA, hchkA, habiA, hretA⟩ := hA
  have f0 : (0 : Int) < ea := by exact_mod_cast hea.pos
  have f1 : (ea : Int) ≤ 8 := by exact_mod_cast hea.le
  have f2 := hea.pow2
  have H := rangeFoldVal_loop o prog gp fp vp ns es ea fl hb0 hp0 hea hesa hes hnx e he res eb' _ ha00 post pre.length r raddr
  have H := fun x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 h0 h1 h2 h3 h6 h9 h16 h18 h19 h4 h5 d9 acc c hd =>
    H x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 hr h0 h1 h2 h3 h6 h9 h16 h18 h19 h4 h5 cf callers nb ub out hslot (e - s) s _ eb pre [] d9 acc c rfl hs rfl ha00
      ⟨_, hA0⟩ heb hd (by simp) hrow
  clear hrow hA0
  subst heb
  dsimp only [rangeV] at *
  rcases (show eb = [] ∨ eb ≠ [] by exact Classical.em _) with rfl | hne
  all_goals
    (try simp only [List.length_nil] at hdec henc hchk habi hret h3 hesa hes H)
    minirust_facts
    simp only [callFrame3, soloMachine, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, Array.replicate, List.replicate_succ, List.replicate_zero,
      List.toList_toArray] at ⊢
    minirust_steps_to_block 1 0
    refine H _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ ?_
    all_goals first | (minirust_call_side; done) | simp

end MiniRust.Library
