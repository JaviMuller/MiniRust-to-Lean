import MiniRustTools.Calls.Walk
import MiniRustTools.Speed.Seal
import MiniRustStd.Iter.RangeNthI64
import MiniRustStd.Memory.BytesSplit
import MiniRustStd.Iter.MapForEach
import MiniRustTools.Types.Literals
/-!
# `<StepBy<Range<i64>> as Iterator>::for_each` with the writer of `Vec::extend_trusted`

The first element by `next`, the others by `nth(step - 1)`, over a row of calls (`FirstRow`); then the closure's drop writes the length.
-/

set_option autoImplicit false

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **The drop of `for_each`'s closure around the writer** writes the length back to the `Vec`. -/
theorem forEachDrop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ForEachDrop.Names) (hb : ForEachDrop.Body prog ns) (hp : ForEachDrop.Ptrs fp ns)
    (pre : List Allocation) (kx : Nat) (ax : Int) (kd : AllocationKind) (hl hr : Bytes) (n0 n : Nat) (hn : n < U64_MOD) (q : Bytes)
    (hX : pre[kx]? = some ⟨(hl ++ ((u64Bytes n0).toList ++ hr)).toArray, ax, 8, kd, true, ()⟩) (hax : LocalAddr ax 8 (hl.length + 8 + hr.length))
    (hhl : hl.length % 8 = 0) (hq : q.length = 8) :
    EnvDropsTo o prog gp fp vp ns.ptr_drop_in_place 8 (extendEnv kx (ax + hl.length) n q) pre
      (pre.set kx ⟨(hl ++ ((u64Bytes n).toList ++ hr)).toArray, ax, 8, kd, true, ()⟩) := by
  minirust_sealed
    minirust_open hb hp
    refine ⟨by simp, ⟨_, by constructor <;> assumption⟩, ForEachDrop.ptr_drop_in_place ns, _, _, _, rfl, by assumption, ?_⟩
    intro L ke ae ab kd' dl dr hke hE L2 k x0 x1 acc cf callers nb ub c out hk h0 h1
    obtain ⟨hE, hea, heb⟩ := hE
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    have hkne : kx ≠ ke := by omega
    replace hX := getElem?_append_of_some (l₂ := L2) (getElem?_append_of_some (l₂ := L) hX)
    replace hE := getElem?_append_of_some (l₂ := L2) hE
    rw [← List.set_append_left (t := L) _ _ hkxl, ← List.set_append_left (t := L2) _ _ (by simp; omega)]
    clear hke hkxl
    generalize pre ++ L ++ L2 = pre at *
    subst hk
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, rfl⟩ := Bytes.eight hq
    have hea' : (ae + (dl.length : Int)) % 8 = 0 := by exact_mod_cast hea
    have hel : (extendEnv kx (ax + hl.length) n [q0, q1, q2, q3, q4, q5, q6, q7]).length = 24 := by
      simp [extendEnv, ptrBytes, u64Bytes]
    rw [hel] at heb
    clear hea
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    simp only [extendEnv, u64Bytes, ptrBytes, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hE hX
    minirust_facts
    simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    unfold CallExitZ
    simp only [u64Bytes, List.toList_toArray, List.cons_append, List.nil_append]
    refine ⟨_, _, _, ?_, rfl⟩
    minirust_junk_parts

/-- `FromFn::fold`'s frame at the head of its loop (block 1). -/
def fromFnFoldFrame (ns : StepSpecFold.Names) (k : Nat)
    (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := StepSpecFold.FromFn_fold ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
      (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩), (⟨6⟩, ⟨a6, some (⟨k + 4⟩, ())⟩), (⟨9⟩, ⟨a9, some (⟨k + 5⟩, ())⟩),
      (⟨16⟩, ⟨a16, some (⟨k + 6⟩, ())⟩), (⟨18⟩, ⟨a18, some (⟨k + 7⟩, ())⟩), (⟨19⟩, ⟨a19, some (⟨k + 8⟩, ())⟩),
      (⟨4⟩, ⟨a4, some (⟨k + 9⟩, ())⟩), (⟨5⟩, ⟨a5, some (⟨k + 10⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨1⟩
    next_stmt := 0
    extra := () }

/-- Its locals there: the reference to the range `(kr, ar)` and the step `d` less one, the closure's environment `eb`, the last discriminant. -/
def fromFnFoldLocals (kr : Nat) (ar : Int) (d : Nat) (eb : Bytes) (d9 : Array (AbstractByte BasicProvenance)) (x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int) :
    List Allocation :=
  [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kr ar).toArray ++ u64Bytes d, x1, 8, .Stack, true, ()⟩, ⟨#[], x2, 1, .Stack, true, ()⟩,
   ⟨eb.toArray, x3, 8, .Stack, true, ()⟩, ⟨#[], a6, 1, .Stack, true, ()⟩, ⟨d9, a9, 8, .Stack, true, ()⟩, ⟨#[], a16, 1, .Stack, true, ()⟩,
   ⟨#[], a18, 1, .Stack, true, ()⟩, ⟨#[.Init 1 none], a19, 1, .Stack, true, ()⟩, ⟨#[], a4, 1, .Stack, true, ()⟩,
   ⟨#[], a5, 1, .Stack, true, ()⟩]

/-- The caller's locals `L0` with the range `s..e` in front of the bytes `dr` of the allocation `jr`. -/
def withRange (L0 : List Allocation) (jr : Nat) (ar : Int) (dr : Bytes) (s e : Int) : List Allocation :=
  L0.set jr ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩

theorem withRange_length (L0 : List Allocation) (jr : Nat) (ar : Int) (dr : Bytes) (s e : Int) : (withRange L0 jr ar dr s e).length = L0.length := by
  simp [withRange]

theorem withRange_get {A L0 : List Allocation} {jr : Nat} {ar : Int} {dr : Bytes} {s e : Int} (h : jr < L0.length) :
    (A ++ withRange L0 jr ar dr s e)[A.length + jr]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩ := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_set_self h

theorem withRange_set {A L0 : List Allocation} {jr : Nat} {ar : Int} {dr : Bytes} {s e s' : Int} :
    (A ++ withRange L0 jr ar dr s e).set (A.length + jr) ⟨(i64Bytes s' ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩ = A ++ withRange L0 jr ar dr s' e := by
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, withRange, withRange, List.set_set]

/-- **The loop of `FromFn::fold` over `nth` of a range**, by induction on the calls left: the items `y i`, `y (i + 1)`, … are `d + 1` apart. -/
theorem fromFnFold_loop (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepSpecFold.Names) (hb : StepSpecFold.Body prog ns) (hp : StepSpecFold.Ptrs fp ns)
    (d : Nat) (hd : d < U64_MOD) (y : Nat → Int) (cnt : Nat) (hy : ∀ i, y (i + 1) = y i + d + 1) (e : Int) (he : I64 e)
    (hin : ∀ i, i < cnt → I64 (y i) ∧ y i < e) (hout : e ≤ y cnt) (eb' : Bytes) (heb' : eb'.length = 24) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.ForEachDrop.ptr_drop_in_place 8 eb' mid post)
    (L0 : List Allocation) (jr : Nat) (ar : Int) (dr : Bytes) (hjr : jr < L0.length) (har : LocalAddr ar 8 (16 + dr.length))
    (k0 k r : Nat) (hk0 : k0 + L0.length = k) (hrk : k0 + jr ≠ r) (raddr x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 : Int)
    (hr : LocalAddr raddr 1 0) (hx0 : LocalAddr x0 1 0) (hx1 : LocalAddr x1 8 16) (hx2 : LocalAddr x2 1 0) (hx3 : LocalAddr x3 8 24)
    (h6 : LocalAddr a6 1 0) (h9 : LocalAddr a9 8 8) (h16 : LocalAddr a16 1 0) (h18 : LocalAddr a18 1 0) (h19 : LocalAddr a19 1 1)
    (h4 : LocalAddr a4 1 0) (h5 : LocalAddr a5 1 0)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (out : String)
    (hslot : RetSlot (post ++ withRange L0 jr ar dr e e) r raddr 0 1) :
    ∀ (j i : Nat) (s : Int) (eb : Bytes) (pre junk : List Allocation) (d9 : Array (AbstractByte BasicProvenance)) (acc : List Access) (c : Nat),
      i + j = cnt → s + d = y i → I64 s → pre.length = k0 → eb.length = 24 → d9.size = 8 → (∀ a ∈ junk, a.live = false ∧ a.kind = .Stack) →
      FoldRow o prog gp fp vp (fun _ => True) ns.ExtendCall.call__closure_0_ 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ (fun i => i64Bytes (y i)) [] eb' mid j i [] eb pre →
      ReachesF o (callers.length + 2) (CallExit prog gp fp vp (post ++ withRange L0 jr ar dr e e) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          ((pre ++ withRange L0 jr ar dr s e) ++ (fromFnFoldLocals (k0 + jr) ar d eb d9 x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 ++ junk)) acc
          (fromFnFoldFrame ns k x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    minirust_open hb hp
    minirust_forget ExtendCall
    minirust_forget ForEachDrop
    intro j
    induction j with
    | zero =>
      intro i s eb pre junk d9 acc c hij hsy hs hk heb hd9 hj hrow
      obtain ⟨-, hebm, hpm⟩ := hrow
      rw [hpm] at hk
      rw [hpm, hebm]
      clear hebm hpm heb
      obtain rfl : i = cnt := by omega
      obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
      obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
      have hl1 := hdrop.1
      have hkr := withRange_get (A := mid) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s) (e := e) hjr
      have hkr2 := withRange_get (A := mid) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := e) (e := e) hjr
      have hkr3 := withRange_get (A := post) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := e) (e := e) hjr
      have hset := withRange_set (A := mid) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s) (e := e) (s' := e)
      obtain ⟨⟨pd, hpd⟩, _, lsd, bld, std, rfl, hnd, hD⟩ := (hdrop.append (withRange L0 jr ar dr e e)).call
      have hle := withRange_length L0 jr ar dr e e
      have hls := withRange_length L0 jr ar dr s e
      rw [hk] at hkr hset hkr2
      rw [hl1.trans hk] at hkr3
      have hP : (mid ++ withRange L0 jr ar dr s e).length = k := by simp [hls]; omega
      have hP2 : (mid ++ withRange L0 jr ar dr e e).length = k := by simp [hle]; omega
      have hQ : (post ++ withRange L0 jr ar dr e e).length = k := by simp [hle]; omega
      generalize mid ++ withRange L0 jr ar dr s e = P at *
      generalize mid ++ withRange L0 jr ar dr e e = P2 at *
      generalize post ++ withRange L0 jr ar dr e e = Q at *
      have HN := fun (L : List Allocation) (k' r' : Nat) (raddr' y0 y1 y2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
          (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 (h7 : k0 + jr ≠ r') =>
        rangeNthI64_none o prog gp fp vp ns.RangeNthI64 h_RangeNthI64 p_RangeNthI64 s e hs he d (by omega) (by omega) (by omega) (P ++ L) k' r' raddr' y0 y1 y2 acc cf callers
          nb ub c out (k0 + jr) ar .Stack dr h1 h2 h3 h4 h5 h6 (by rw [List.getElem?_append_left (by omega)]; exact hkr) har h7
      simp only [List.set_append_left _ _ (show k0 + jr < P.length by omega), hset] at HN
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
      subst hP
      simp only [FnIn, FnAt, Map.get?] at *
      minirust_facts
      simp only [fromFnFoldLocals, fromFnFoldFrame, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
      minirust_steps_to [RangeNthI64.range_nth]
      minirust_call' HN entering 3
      simp only [soloMachine, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append,
        List.nil_append, ← hP2] at ⊢
      minirust_steps_to_top [MiniRust.glueFn]
      minirust_call' hD entering 2
      simp only [soloMachine, hP2, ← hQ] at ⊢
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      refine CallExit.unit_junk hR ?_
      minirust_junk_parts
    | succ j ih =>
      intro i s eb pre junk d9 acc c hij hsy hs hk heb hd9 hj hrow
      obtain ⟨-, -, a1, e1, m, hc, -, ha1, hrow⟩ := hrow
      obtain rfl : a1 = [] := List.eq_nil_of_length_eq_zero ha1
      have hl1 := hc.1
      have he1 := hc.2.1
      obtain ⟨hyi, hye⟩ := hin i (by omega)
      have hyb := I64.bounds hyi
      have hmid := I64.bounds he
      have hsb := I64.bounds hs
      have hs' : I64 (s + d + 1) := by simp only [I64_iff]; omega
      replace ih := ih (i + 1) (s + d + 1) e1 m
      replace ih := fun junk d9 acc c h2 h3 => ih junk d9 acc c (by omega) (by rw [hy]; omega) hs' (hl1.trans hk) (he1.trans heb) h2 h3 hrow
      have hkr := withRange_get (A := pre) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s) (e := e) hjr
      have hkr2 := withRange_get (A := pre) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s + d + 1) (e := e) hjr
      have hkr3 := withRange_get (A := m) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s + d + 1) (e := e) hjr
      have hset := withRange_set (A := pre) (L0 := L0) (jr := jr) (ar := ar) (dr := dr) (s := s) (e := e) (s' := s + d + 1)
      obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := (hc.append (withRange L0 jr ar dr (s + d + 1) e)).call
      have hle := withRange_length L0 jr ar dr (s + d + 1) e
      have hls := withRange_length L0 jr ar dr s e
      rw [hk] at hkr hset hkr2
      rw [hl1.trans hk] at hkr3
      have hP : (pre ++ withRange L0 jr ar dr s e).length = k := by simp [hls]; omega
      have hP2 : (pre ++ withRange L0 jr ar dr (s + d + 1) e).length = k := by simp [hle]; omega
      have hQ : (m ++ withRange L0 jr ar dr (s + d + 1) e).length = k := by simp [hle]; omega
      generalize pre ++ withRange L0 jr ar dr s e = P at *
      generalize pre ++ withRange L0 jr ar dr (s + d + 1) e = P2 at *
      generalize m ++ withRange L0 jr ar dr (s + d + 1) e = Q at *
      have HN := fun (L : List Allocation) (k' r' : Nat) (raddr' y0 y1 y2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
          (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 (h7 : k0 + jr ≠ r') =>
        rangeNthI64_some o prog gp fp vp ns.RangeNthI64 h_RangeNthI64 p_RangeNthI64 s e hs he d (by omega) (by omega) (by omega) (P ++ L) k' r' raddr' y0 y1 y2 acc cf callers
          nb ub c out (k0 + jr) ar .Stack dr h1 h2 h3 h4 h5 h6 (by rw [List.getElem?_append_left (by omega)]; exact hkr) har h7
      simp only [List.set_append_left _ _ (show k0 + jr < P.length by omega), hset] at HN
      simp only [hsy] at HN
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := Bytes.eightArray hd9
      subst hP
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ := Bytes.twentyfour heb
      dsimp only [unitV] at hC hpc hnc
      simp only [FnIn, FnAt, Map.get?] at *
      minirust_facts
      simp only [fromFnFoldLocals, fromFnFoldFrame, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append] at ⊢
      minirust_steps_to [RangeNthI64.range_nth]
      minirust_call' HN entering 3
      simp only [soloMachine, i64Bytes, i64LE, List.map_cons, List.map_nil, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, ← hP2] at ⊢
      minirust_steps_to_top [MiniRust.fn3]
      minirust_call2 hC entering 4
      simp only [soloMachine, ptrBytes, hP2, ← hQ] at ⊢
      minirust_steps_to_block 1 0
      simp only [hQ] at ⊢
      refine ih (junk ++ _) _ _ _ ?h8 ?hj
      case h8 => rfl
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hj a h
      · clear ha
        revert a h
        minirust_junk_parts

theorem _root_.MiniRust.RetSlot.setBehind {P : List Allocation} {pre post : List Allocation} {r kr : Nat} {addr : Int} {size align : Nat} {x : Allocation}
    (h : RetSlot P r addr size align) (hP : P.take pre.length = pre) (hl : post.length = pre.length) (hr : pre.length ≤ r) (hkr : pre.length ≤ kr) (hne : kr ≠ r) :
    RetSlot (post ++ (P.drop pre.length).set (kr - pre.length) x) r addr size align := by
  unfold RetSlot at h ⊢
  rw [List.getElem?_append_right (by omega), hl, List.getElem?_set_ne (by omega), List.getElem?_drop, Nat.add_sub_cancel' hr]
  exact h

/-- **`FromFn::fold` over `nth` of a range**, called with the range `s..e` in the allocation `kr` of the caller's memory `P`, which starts with
`pre`: the calls of the closure on `y i`, `y (i + 1)`, …, then its drop. -/
theorem fromFnFold (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepSpecFold.Names) (hb : StepSpecFold.Body prog ns) (hp : StepSpecFold.Ptrs fp ns)
    (d : Nat) (hd : d < U64_MOD) (y : Nat → Int) (cnt : Nat) (hy : ∀ i, y (i + 1) = y i + d + 1) (e : Int) (he : I64 e)
    (hin : ∀ i, i < cnt → I64 (y i) ∧ y i < e) (hout : e ≤ y cnt) (eb' : Bytes) (heb' : eb'.length = 24) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.ForEachDrop.ptr_drop_in_place 8 eb' mid post)
    (vE : Val BasicMemory) (j i : Nat) (s : Int) (eb : Bytes) (pre : List Allocation) (hE : TypedAt pre forEachV.ty vE eb)
    (hij : i + j = cnt) (hsy : s + d = y i) (hs : I64 s) (heb : eb.length = 24)
    (hrow : FoldRow o prog gp fp vp (fun _ => True) ns.ExtendCall.call__closure_0_ 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ (fun i => i64Bytes (y i)) [] eb' mid j i [] eb pre) :
    ∀ (P : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kr : Nat) (ar : Int) (dr : Bytes),
      P.length = k → P.take pre.length = pre → pre.length ≤ r → RetSlot P r raddr 0 1 → LocalAddr raddr 1 0 →
      LocalAddr x0 1 0 → LocalAddr x1 8 16 → LocalAddr x2 1 0 → LocalAddr x3 8 24 → pre.length ≤ kr →
      P[kr]? = some ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩ → LocalAddr ar 8 (16 + dr.length) → kr ≠ r →
      Reaches o (CallExit prog gp fp vp
          (post ++ (P.drop pre.length).set (kr - pre.length) ⟨(i64Bytes e ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (P ++ [⟨#[], x0, 1, .Stack, true, ()⟩, ⟨(ptrBytes kr ar).toArray ++ u64Bytes d, x1, 8, .Stack, true, ()⟩,
                 ⟨#[], x2, 1, .Stack, true, ()⟩, ⟨eb.toArray, x3, 8, .Stack, true, ()⟩])
          acc (callFrame3 (StepSpecFold.FromFn_fold ns) 13 k x0 x1 x2 x3 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro P k r raddr x0 x1 x2 x3 acc cf callers nb ub c out kr ar dr hk hP hrl hslot hr h0 h1 h2 h3 hkr hX har hne
    have hb0 := hb
    have hp0 := hp
    have hl := hrow.length_eq
    have hl' := hdrop.1
    have hkrl : kr < P.length := (List.getElem?_eq_some_iff.mp hX).1
    have hE' := hE.of_take hP
    have hPl : pre.length ≤ P.length := by omega
    have hPe : pre ++ withRange (P.drop pre.length) (kr - pre.length) ar dr s e = P := by
      have : (P.drop pre.length).set (kr - pre.length) ⟨(i64Bytes s ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩ = P.drop pre.length := by
        refine List.set_of_getElem?_eq ?_
        rw [List.getElem?_drop, Nat.add_sub_cancel' hkr]; exact hX
      rw [withRange, this]
      conv => lhs; arg 1; rw [← hP]
      exact List.take_append_drop _ _
    have hslot' := hslot.setBehind (x := ⟨(i64Bytes e ++ (i64Bytes e ++ dr)).toArray, ar, 8, .Stack, true, ()⟩) hP (hl'.trans hl) hrl hkr hne
    have HL := fun acc c x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 d9 hd9 =>
      fromFnFold_loop o prog gp fp vp ns hb0 hp0 d hd y cnt hy e he hin hout eb' heb' mid post hdrop (P.drop pre.length) (kr - pre.length) ar dr
        (by rw [List.length_drop]; omega) har pre.length k r (by rw [List.length_drop]; omega) (by omega) raddr x0 x1 x2 x3 a6 a9 a16 a18 a19 a4 a5
        hr g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 cf callers nb ub out hslot' j i s eb pre [] d9 acc c hij hsy hs rfl heb hd9 (by simp) hrow
    simp only [hPe, Nat.add_sub_cancel' hkr, List.append_nil] at HL
    minirust_open hb hp
    minirust_forget ExtendCall
    minirust_forget ForEachDrop
    subst hk
    clear hslot' hPe hP hrow hdrop hl hl'
    obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE'
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ := Bytes.twentyfour heb
    try dsimp only [forEachV, writerV] at *
    have hdrl : LocalAddr ar 1 16 := ⟨by omega, har.2.1, by have := har.2.2; omega⟩
    have hX0 := hX
    minirust_facts
    simp only [callFrame3, soloMachine, ptrBytes, u64Bytes, List.append_toArray, List.cons_append, List.nil_append, List.toList_toArray] at ⊢
    minirust_steps_to_block 1 0
    refine HL _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
    all_goals first | (minirust_call_side; done) | simp

/-- `StepBy<Range<i64>>`'s fields. -/
abbrev stepF : List (Nat × Ty) :=
  [(0, .Tuple [(0, .Int ⟨.Signed, 8⟩), (8, .Int ⟨.Signed, 8⟩)] ⟨16, 8, none⟩ none), (16, .Int ⟨.Unsigned, 8⟩), (24, .Bool)]

/-- The bytes of `StepBy<Range<i64>>`: the range `s..e`, the step less one, whether no element was taken yet. -/
def stepBytes (s e : Int) (d : Nat) (first : Bool) : Bytes :=
  i64Bytes s ++ (i64Bytes e ++ ((u64Bytes d).toList ++ (.Init (if first then 1 else 0) none :: List.replicate 7 .Uninit)))

/-- `FoldRow` from the item 0 for the writer, whose environment is known to be a valid value after the first call (`spec_fold` moves it then). -/
def FirstRow (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (n : FnName) (g : Nat → Bytes) (eb' : Bytes) (post : List Allocation) : Nat → Bytes → List Allocation → Prop
  | 0, eb, pre => eb = eb' ∧ pre = post
  | j + 1, eb, pre => ∃ (e1 : Bytes) (m : List Allocation), FoldClosureTo o prog gp fp vp n 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ eb [] (g 0) pre [] e1 m ∧
      (∃ v, TypedAt m forEachV.ty v e1) ∧ FoldRow o prog gp fp vp (fun _ => True) n 24 8 unitV ⟨.Int ⟨.Signed, 8⟩, 8, 8⟩ g [] eb' post j 1 [] e1 m

theorem FirstRow.append {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {g : Nat → Bytes} {eb' : Bytes} {post : List Allocation} (L : List Allocation) :
    ∀ {j : Nat} {eb : Bytes} {pre : List Allocation}, FirstRow o prog gp fp vp n g eb' post j eb pre →
      FirstRow o prog gp fp vp n g eb' (post ++ L) j eb (pre ++ L)
  | 0, _, _, h => ⟨h.1, by rw [h.2]⟩
  | _ + 1, _, _, ⟨e1, m, h1, ⟨v, h2⟩, h3⟩ => ⟨e1, m ++ L, h1.append L, ⟨v, h2.append L⟩, h3.append (fun _ _ h => h) L⟩

theorem FirstRow.length_eq {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {n : FnName} {g : Nat → Bytes} {eb' : Bytes} {post : List Allocation} :
    ∀ {j : Nat} {eb : Bytes} {pre : List Allocation}, FirstRow o prog gp fp vp n g eb' post j eb pre → post.length = pre.length
  | 0, _, _, h => by rw [h.2]
  | _ + 1, _, _, ⟨_, _, h1, _, h3⟩ => h3.length_eq.trans h1.1

/-- **`StepBy<Range<i64>>::spec_fold`** with `for_each`'s closure around the writer: the calls of the closure on `y 0 = a`, `y 1`, …, `y (cnt - 1)`,
`d + 1` apart and below `e`, then its drop. -/
theorem stepSpecFold (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepSpecFold.Names) (hb : StepSpecFold.Body prog ns) (hp : StepSpecFold.Ptrs fp ns)
    (d : Nat) (hd : d < U64_MOD) (y : Nat → Int) (cnt : Nat) (hy : ∀ i, y (i + 1) = y i + d + 1) (e : Int) (he : I64 e)
    (hin : ∀ i, i < cnt → I64 (y i) ∧ y i < e) (hout : e ≤ y cnt) (eb' : Bytes) (heb' : eb'.length = 24) (mid post : List Allocation)
    (hdrop : EnvDropsTo o prog gp fp vp ns.ForEachDrop.ptr_drop_in_place 8 eb' mid post)
    (vE : Val BasicMemory) (a : Int) (ha : I64 a) (hya : y 0 = a) (eb : Bytes) (pre : List Allocation) (hE : TypedAt pre forEachV.ty vE eb)
    (heb : eb.length = 24)
    (hrow : FirstRow o prog gp fp vp ns.ExtendCall.call__closure_0_ (fun i => i64Bytes (y i)) eb' mid cnt eb pre) :
    Fn3To o prog gp fp vp ns.StepBy_spec_fold (mapV stepF 32) unitV forEachV unitV (stepBytes a e d true) [] eb pre [] post := by
  minirust_sealed
    have hb0 := hb
    have hp0 := hp
    have hl := hrow.length_eq
    have hl' := hdrop.1
    minirust_open hb hp
    minirust_forget ExtendCall
    minirust_forget ForEachDrop
    refine ⟨by omega, ⟨_, by constructor <;> assumption⟩, StepSpecFold.StepBy_spec_fold ns, _, _, _, rfl, by assumption, ?_⟩
    intro L k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2 h3
    replace hslot := hslot.swap (P' := post) (by omega) hrl
    replace hE := hE.append L
    replace hrow := hrow.append L
    replace hdrop := hdrop.append L
    clear hrl hl hl'
    generalize pre ++ L = pre at *
    generalize post ++ L = post at *
    generalize mid ++ L = mid at *
    subst hk
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ := Bytes.twentyfour heb
    obtain ⟨ha0, ha1⟩ := I64.bounds ha
    obtain ⟨he0, he1⟩ := I64.bounds he
    obtain ⟨dd, hsz0, hrl, hR⟩ := hslot.elim
    obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0
    rcases cnt with _ | cnt
    · have hae : e ≤ a := by rw [← hya]; exact hout
      obtain ⟨hebm, hpm⟩ := hrow
      have hl1 := hdrop.1
      rw [← hebm, ← hpm] at hdrop
      obtain ⟨⟨pd, hpd⟩, _, lsd, bld, std, rfl, hnd, hD⟩ := hdrop.call
      rw [← hpm] at hl1
      clear hdrop hebm hpm hin hy hout
      obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
      dsimp only [unitV, mapV, stepF, forEachV, writerV] at *
      simp only [FnIn, FnAt, Map.get?] at *
      minirust_facts
      simp only [callFrame3, soloMachine, stepBytes, if_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to [RangeNextI64.range_next]
      minirust_call' (rangeNextI64_in_none o prog gp fp vp ns.RangeNextI64 h_RangeNextI64 p_RangeNextI64 a e ha he hae) entering 2
      simp only [soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to_top [MiniRust.glueFn]
      minirust_call' hD entering 2
      simp only [soloMachine, ← hl1] at ⊢
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      refine CallExit.unit_junk hR ?_
      minirust_junk_parts
    · have hae : a < e := by rw [← hya]; exact (hin 0 (by omega)).2
      obtain ⟨e1, m, hc, ⟨vE1, hE1⟩, hrow⟩ := hrow
      have hl1 := hc.1
      have hl2 := hrow.length_eq
      have hl3 := hdrop.1
      have he1' := hc.2.1
      have HF := fromFnFold o prog gp fp vp ns hb0 hp0 d hd y (cnt + 1) hy e he hin hout eb' heb' mid post hdrop vE1 cnt 1 (a + 1) e1 m hE1 (by omega)
        (by have := hy 0; rw [hya] at this; simp only [Nat.zero_add] at this; omega) (by simp only [I64_iff]; omega) (by omega) hrow
      obtain ⟨⟨pc, hpc⟩, _, lsc, blc, stc, rfl, hnc, hC⟩ := hc.call
      simp only [hya] at hC
      clear hrow hdrop hin hy hout hc
      obtain ⟨hdec, henc, hchk, habi, hret⟩ := hE
      obtain ⟨hdec1, henc1, hchk1, habi1, hret1⟩ := hE1
      obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, rfl⟩ := Bytes.twentyfour (he1'.trans rfl)
      dsimp only [unitV, mapV, stepF, forEachV, writerV] at *
      simp only [FnIn, FnAt, Map.get?] at *
      minirust_facts
      simp only [callFrame3, soloMachine, stepBytes, if_true, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to [RangeNextI64.range_next]
      minirust_call' (rangeNextI64_in_some o prog gp fp vp ns.RangeNextI64 h_RangeNextI64 p_RangeNextI64 a e ha he hae) entering 2
      simp only [soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_steps_to_top [MiniRust.fn3]
      minirust_call2 hC entering 4
      simp only [soloMachine, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc, ← hl1] at ⊢
      minirust_steps_to [StepSpecFold.FromFn_fold]
      minirust_call' HF entering 4
      simp only [soloMachine, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.cons_append, List.nil_append, List.set_cons_succ, List.set_cons_zero] at ⊢
      simp only [← hl2, ← hl3, List.append_toArray, i64Bytes, i64LE, List.map_cons, List.map_nil, ptrBytes, u64Bytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at ⊢
      minirust_run 24
      refine Reaches.here (M := BasicMemory) ?_
      refine CallExit.unit_junk hR ?_
      minirust_junk_parts

/-- **`StepBy<Range<i64>>::for_each`**: the call of `spec_fold` with `for_each`'s closure around the writer. -/
theorem stepForEach (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StepForEach.Names) (hb : StepForEach.Body prog ns) (hp : StepForEach.Ptrs fp ns)
    (mb wb : Bytes) (hml : mb.length = 32) (hw : wb.length = 24) (pre post : List Allocation)
    (vM vw : Val BasicMemory) (hM : TypedAt pre (mapV stepF 32).ty vM mb) (hW : TypedAt pre writerV.ty vw wb)
    (h : Fn3To o prog gp fp vp ns.StepSpecFold.StepBy_spec_fold (mapV stepF 32) unitV forEachV unitV mb [] wb pre [] post) :
    Fn2To o prog gp fp vp ns.StepBy_for_each (mapV stepF 32) writerV unitV mb wb pre [] post := by
  minirust_sealed
    have hl := h.1
    minirust_open hb hp
    minirust_forget StepSpecFold
    refine ⟨hl, ⟨_, by constructor <;> assumption⟩, StepForEach.StepBy_for_each ns, _, _, _, rfl, by assumption, ?_⟩
    intro L k r raddr x0 x1 x2 acc cf callers nb ub c out hk hrl hslot hr h0 h1 h2
    replace hslot := hslot.swap (P' := post) hl hrl
    replace hM := hM.append L
    replace hW := hW.append L
    replace h := h.append L
    replace hl : (post ++ L).length = (pre ++ L).length := by simp [hl]
    clear hrl
    generalize pre ++ L = pre at *
    generalize post ++ L = post at *
    subst hk
    have hE : TypedAt pre forEachV.ty (.Tuple [vw]) wb := hW.tuple1 rfl (by omega) (by omega) hw
    obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := h
    obtain ⟨dd, hsz0', hrl, hR⟩ := hslot.elim
    obtain rfl : dd = #[] := Array.eq_empty_of_size_eq_zero hsz0'
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl⟩ :=
      Bytes.twentyfour hw
    obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, rfl⟩ := Bytes.thirtytwo hml
    obtain ⟨hdecW, hencW, hchkW, habiW, hretW⟩ := hW
    obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
    obtain ⟨hdecE, hencE, hchkE, habiE, hretE⟩ := hE
    dsimp only [Run3, unitV, forEachV, writerV, mapV, stepF] at *
    simp only [FnIn, FnAt, Map.get?] at *
    minirust_facts
    simp only [callFrame2, soloMachine, Array.replicate, List.replicate_zero, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn3]
    minirust_call2 H entering 4
    simp only [callFrame3, soloMachine, ← hl] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts

end MiniRust.Library
