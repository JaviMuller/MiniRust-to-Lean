import AV0029.Next
/-! The summaries with the numbers of the callee's locals as separate variables. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option linter.unusedVariables false

theorem kIndex' (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : VecIndex.Names)
    (hb : VecIndex.Body prog ns Knap.c10 Knap.c11 Knap.c12) (hp : VecIndex.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kb : Nat) (ab N i : Int) (d : Bytes) (hd : (d.length : Int) = 8 * N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (hax : LocalAddr ax 8 24) (hi0 : 0 ≤ i) (hi1 : i < N) :
    ∀ (pre : List Allocation) (k0 k1 k2 r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 → pre.length + 2 = k2 → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨hdr kb ab N, ax, 8, .Stack, true, ()⟩ → kx ≠ r →
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndex.Vec_index ns Knap.c10 Knap.c11 Knap.c12
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 k2 r raddr x0 x1 x2 acc cf callers nb ub c out h h1 h2
  subst h h1 h2
  exact kIndex o prog gp fp vp ns hb hp kx ax kb ab N i d hd hN1 hab hax hi0 hi1 pre _ r raddr x0 x1 x2 acc cf callers nb ub c out rfl

theorem kIndexMut' (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : VecIndexMut.Names)
    (hb : VecIndexMut.Body prog ns Knap.c13 Knap.c14 Knap.c15) (hp : VecIndexMut.Ptrs fp ns)
    (kx : Nat) (ax : Int) (kb : Nat) (ab N i : Int) (d : Bytes) (hd : (d.length : Int) = 8 * N) (hN1 : N < 288230376151711744)
    (hab : LocalAddr ab 8 d.length) (hax : LocalAddr ax 8 24) (hi0 : 0 ≤ i) (hi1 : i < N) :
    ∀ (pre : List Allocation) (k0 k1 k2 r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 → pre.length + 2 = k2 → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨hdr kb ab N, ax, 8, .Stack, true, ()⟩ → kx ≠ r →
      pre[kb]? = some ⟨d.toArray, ab, 8, .Heap, true, ()⟩ →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (ptrBytes kb (ab + 8 * i)).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨u64Bytes i, x2, 8, .Stack, true, ()⟩])
          acc ({ func := VecIndexMut.Vec_index_mut ns Knap.c13 Knap.c14 Knap.c15
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨6⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 k2 r raddr x0 x1 x2 acc cf callers nb ub c out h h1 h2
  subst h h1 h2
  exact kIndexMut o prog gp fp vp ns hb hp kx ax kb ab N i d hd hN1 hab hax hi0 hi1 pre _ r raddr x0 x1 x2 acc cf callers nb ub c out rfl

theorem kMax' (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : U64Max.Names)
    (hb : U64Max.Body prog ns) (hp : U64Max.Ptrs fp ns) (a b : Int) (ha0 : 0 ≤ a) (ha1 : a < U64_MOD) (hb0 : 0 ≤ b) (hb1 : b < U64_MOD) :
    ∀ (pre : List Allocation) (k0 k1 k2 r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 → pre.length + 2 = k2 → RetSlot pre r raddr 8 8 → LocalAddr raddr 8 8 → LocalAddr x0 8 8 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes (max a b)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes a), x1, 8, .Stack, true, ()⟩,
                   ⟨(u64Bytes b), x2, 8, .Stack, true, ()⟩])
          acc ({ func := U64Max.u64_max ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k2⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨13⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 k2 r raddr x0 x1 x2 acc cf callers nb ub c out h h1' h2' h2 h3 h4 h5 h6
  subst h h1' h2'
  exact u64Max_summary o prog gp fp vp ns hb hp pre _ r raddr x0 x1 x2 acc cf callers nb ub c out a b rfl h2 h3 h4 h5 h6 ha0 ha1 hb0 hb1

theorem kNext' (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns)
    (kx : Nat) (ax s e s' : Int) (x' : Bool) (hax : LocalAddr ax 8 24) (hs0 : 0 ≤ s) (he : e < U64_MOD)
    (hn : (s < e ∧ s' = s + 1 ∧ x' = false) ∨ (s = e ∧ s' = e ∧ x' = true)) :
    ∀ (pre : List Allocation) (k0 k1 r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨rng s e false, ax, 8, .Stack, true, ()⟩ →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp (pre.set kx ⟨rng s' e x', ax, 8, .Stack, true, ()⟩) r raddr 8 (u64Bytes 1 ++ u64Bytes s) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := RangeInclusiveNext.range_next ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 r raddr x0 x1 acc cf callers nb ub c out h h1
  subst h h1
  exact kNext o prog gp fp vp ns hb hp kx ax s e s' x' hax hs0 he hn pre _ r raddr x0 x1 acc cf callers nb ub c out rfl

theorem kNone' (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : RangeInclusiveNext.Names) (hb : RangeInclusiveNext.Body prog ns) (hp : RangeInclusiveNext.Ptrs fp ns)
    (kx : Nat) (ax s e : Int) (x : Bool) (hax : LocalAddr ax 8 24) (hs0 : 0 ≤ s) (hs1 : s < U64_MOD) (he0 : 0 ≤ e) (he : e < U64_MOD)
    (hn : x = true ∨ e < s) :
    ∀ (pre : List Allocation) (k0 k1 r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k0 → pre.length + 1 = k1 →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 8 8 →
      pre[kx]? = some ⟨rng s e x, ax, 8, .Stack, true, ()⟩ →
      kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 8 (u64Bytes 0 ++ Array.replicate 8 .Uninit) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc ({ func := RangeInclusiveNext.range_next ns
                 locals := [(⟨0⟩, ⟨x0, some (⟨k0⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k1⟩, ())⟩)]
                 stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
                 next_block := ⟨2⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro pre k0 k1 r raddr x0 x1 acc cf callers nb ub c out h h1
  subst h h1
  exact kNone o prog gp fp vp ns hb hp kx ax s e x hax hs0 hs1 he0 he hn pre _ r raddr x0 x1 acc cf callers nb ub c out rfl

end AV0029
