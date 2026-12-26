import MiniRustTools.Closures.Closure
import MiniRustTools.Types.Tuple
import MiniRustEntry.Values.Box

/-!
# Calls of a function of one argument, and on a reference

As the relations of `MiniRustTools/Closures/Closure.lean`: `Fn1To` for a function of one argument, `RefCallIn` for one called on a reference to a value that may hold
pointers into the memory `pre` (an iterator over a slice); `TypedAt.ref`, `TypedAt.raw`: the pointers to live memory are valid.
-/

namespace MiniRust
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

open Lean Elab Tactic Meta in
/-- `minirust_forget X`, after `minirust_open`: clears where the functions of the used bundle `X` are. A summary that takes what
such a function does as a relation (`Fn3To`, `FoldClosureTo`, …) must read its body from the relation, not from the bundle. -/
elab "minirust_forget " x:ident : tactic => withMainContext do
  let has (e : Expr) : Bool := (e.find? fun t => match t with
    | .const n _ => n.lastComponentAsString == x.getId.toString && n.getPrefix.lastComponentAsString == "Names"
    | _ => false).isSome
  let mut gone : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && has ty then gone := gone.push d.fvarId
  let g ← (← getMainGoal).tryClearMany gone
  replaceMainGoal [g]

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
  (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The runs of the function `f` with one argument `b1`, called in the memory `pre`: as `Run2`. -/
def Run1 (S : Nat → Prop) (f : Function) (st : Nat) (T1 R : VTy) (b1 : Bytes) (pre : List Allocation)
    (res : Bytes) (post : List Allocation) : Prop :=
  ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    (pre ++ L).length = k → S r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
    LocalAddr x0 R.al R.sz → LocalAddr x1 T1.al T1.sz →
    Reaches o (CallExit prog gp fp vp (post ++ L) r raddr R.al res.toArray cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
              ⟨b1.toArray, x1, T1.al, .Stack, true, ()⟩])
        acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c)

/-- **The function `n` of one argument, called on `b1` in the memory `pre`, returns `res`, leaving the memory `post`**: as
`Fn2To`. -/
def Fn1To (n : FnName) (T1 R : VTy) (b1 : Bytes) (pre : List Allocation) (res : Bytes) (post : List Allocation) : Prop :=
  post.length = pre.length ∧ (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty T1.ty ls bl st ∧ FnIn prog n f ∧
  Run1 o prog gp fp vp (Behind pre) f st T1 R b1 pre res post

/-- **The function `n`, called on a reference to the bytes `pl`** (`sz` bytes aligned to `al`, behind `pre`), **returns `res` and changes
nothing**: `RefCallTo` for a value whose pointers may lead into `pre`. -/
def RefCallIn (n : FnName) (sz al : Nat) (R : VTy) (pl : Bytes) (pre : List Allocation) (res : Bytes) : Prop :=
  (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
  ∀ (L : List Allocation) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind) (dl dr : Bytes),
    pre.length ≤ kx → EnvIn (pre ++ L) kx ax ab kd dl pl dr al →
    Run1 o prog gp fp vp (BehindNe pre kx) f st ⟨sharedRefTy sz al, 8, 8⟩ R (ptrBytes kx (ax + dl.length)) (pre ++ L) res (pre ++ L)
end

section
variable {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
  {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}

theorem Run1.append {S : Nat → Prop} {f : Function} {st : Nat} {T1 R : VTy} {b1 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run1 o prog gp fp vp S f st T1 R b1 pre res post) (L : List Allocation) :
    Run1 o prog gp fp vp S f st T1 R b1 (pre ++ L) res (post ++ L) := by
  intro L' k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6
  rw [List.append_assoc] at h1 h3
  rw [List.append_assoc post, List.append_assoc pre]
  exact h (L ++ L') k r raddr x0 x1 acc cf callers nb ub c out h1 h2 h3 h4 h5 h6

theorem Run1.mono {S : Nat → Prop} {f : Function} {st : Nat} {T1 R : VTy} {b1 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Run1 o prog gp fp vp S f st T1 R b1 pre res post) {S' : Nat → Prop} (hS : ∀ r, S' r → S r) :
    Run1 o prog gp fp vp S' f st T1 R b1 pre res post :=
  fun L k r raddr x0 x1 acc cf callers nb ub c out h1 h2 => h L k r raddr x0 x1 acc cf callers nb ub c out h1 (hS r h2)

theorem Fn1To.append {n : FnName} {T1 R : VTy} {b1 : Bytes} {pre : List Allocation} {res : Bytes}
    {post : List Allocation} (h : Fn1To o prog gp fp vp n T1 R b1 pre res post) (L : List Allocation) :
    Fn1To o prog gp fp vp n T1 R b1 (pre ++ L) res (post ++ L) := by
  obtain ⟨hl, hp, f, ls, bl, st, hf, hn, H⟩ := h
  exact ⟨by simp [hl], hp, f, ls, bl, st, hf, hn, (H.append L).mono fun r h => by simp [Behind] at h ⊢; omega⟩

theorem RefCallIn.append {n : FnName} {sz al : Nat} {R : VTy} {pl : Bytes} {pre : List Allocation} {res : Bytes}
    (h : RefCallIn o prog gp fp vp n sz al R pl pre res) (L : List Allocation) :
    RefCallIn o prog gp fp vp n sz al R pl (pre ++ L) res := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L' kx ax ab kd dl dr h1 h2
  rw [List.append_assoc] at h2 ⊢
  simp only [List.length_append] at h1
  exact (H (L ++ L') kx ax ab kd dl dr (by omega) h2).mono fun r h => ⟨by have := h.1; simp at this; omega, h.2⟩

/-- `RefCallIn` in the middle of an execution, on a value in the memory `A`, which starts with `pre`. -/
theorem RefCallIn.at {n : FnName} {sz al : Nat} {R : VTy} {pl : Bytes} {pre : List Allocation} {res : Bytes}
    (h : RefCallIn o prog gp fp vp n sz al R pl pre res) {A : List Allocation}
    (hA : A.take pre.length = pre) {kx : Nat} {ax : Int} {ab : Nat} {kd : AllocationKind} {dl dr : Bytes}
    (hkx : pre.length ≤ kx) (hE : EnvIn A kx ax ab kd dl pl dr al) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
    Run1 o prog gp fp vp (BehindNe pre kx) f st ⟨sharedRefTy sz al, 8, 8⟩ R (ptrBytes kx (ax + dl.length)) A res A := by
  have e : pre ++ A.drop pre.length = A := by
    conv => lhs; arg 1; rw [← hA]
    exact List.take_append_drop _ _
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  have := H (A.drop pre.length) kx ax ab kd dl dr hkx (by rw [e]; exact hE)
  rw [e] at this
  exact ⟨hp, f, ls, bl, st, hf, hn, this⟩

/-- `RefCallIn` as a summary for a caller whose locals `L` hold the value. -/
theorem RefCallIn.call {n : FnName} {sz al : Nat} {R : VTy} {pl : Bytes} {pre : List Allocation} {res : Bytes}
    (h : RefCallIn o prog gp fp vp n sz al R pl pre res) :
    (∃ p, FnAt fp n p) ∧ ∃ f ls bl st, f = refFn R.ty (sharedRefTy sz al) ls bl st ∧ FnIn prog n f ∧
    ∀ (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ax : Int) (ab : Nat) (kd : AllocationKind),
      (pre ++ L).length = k → pre.length ≤ r → RetSlot (pre ++ L) r raddr R.sz R.al → LocalAddr raddr R.al R.sz →
      LocalAddr x0 R.al R.sz → LocalAddr x1 8 8 →
      pre.length ≤ kx → kx ≠ r → (pre ++ L)[kx]? = some ⟨pl.toArray, ax, ab, kd, true, ()⟩ → ax % al = 0 → LocalAddr ax 1 pl.length →
      Reaches o (CallExit prog gp fp vp (pre ++ L) r raddr R.al res.toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ L ++ [⟨Array.replicate R.sz .Uninit, x0, R.al, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 f st k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  obtain ⟨hp, f, ls, bl, st, hf, hn, H⟩ := h
  refine ⟨hp, f, ls, bl, st, hf, hn, ?_⟩
  intro L k r raddr x0 x1 acc cf callers nb ub c out kx ax ab kd g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have := H L kx ax ab kd [] [] g7 ⟨by simpa using g9, by simpa using g10, by simpa using g11⟩ [] k r raddr x0 x1 acc cf callers nb ub c out
    (by simpa using g1) ⟨g2, g8⟩ (by simpa using g3) g4 g5 g6
  simpa only [List.append_nil, List.nil_append, List.length_nil, Int.natCast_zero, Int.add_zero] using this
end

open Entry in
/-- **A reference to `sz` bytes of a live allocation**, aligned to `al`. -/
theorem TypedAt.ref {pre : List Allocation} {k : Nat} {ax : Int} {ab : Nat} {kd : AllocationKind} {dl m dr : Bytes} {sz al : Nat}
    (hk : pre[k]? = some ⟨(dl ++ (m ++ dr)).toArray, ax, ab, kd, true, ()⟩) (hm : m.length = sz) (hsz : 0 < sz)
    (hsz2 : sz ≤ I64_MAX) (hal : (ax + (dl.length : Int)) % (al : Int) = 0) (hax : LocalAddr ax 1 (dl.length + m.length + dr.length))
    (mu : Mutability) :
    TypedAt pre (.Ptr (.Ref mu ⟨.Sized sz al, true, .Sized [], true, true⟩)) (.Ptr ⟨⟨ax + dl.length, some (⟨k⟩, ())⟩, none⟩)
      (ptrBytes k (ax + dl.length)) := by
  obtain ⟨-, h1, h2⟩ := hax
  have he := encode_ptr_bytes (k := k) (a := ax + dl.length) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ty.decode, decodePtr, PtrType.as_wide_pair, PtrType.meta_kind, LayoutStrategy.meta_kind]
    rw [(decode_ptr_of_encode he).1]; rfl
  · simp only [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, LayoutStrategy.meta_kind]
    exact he
  · intros
    rename_i L _ _ _ _ _ _ _ _ _ _ _ _ _
    have hk' := getElem?_append_of_some (l₂ := L) hk
    have hb1 : Int.inBounds (ax + dl.length) Signedness.Unsigned T.PTR_SIZE = true := by
      rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
      simp only [Size.bits, Nat.reduceMul, Int.reducePow, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    have hb2 : Int.inBounds (sz : Int) Signedness.Signed T.PTR_SIZE = true := by
      rw [Int.inBounds_eq_fast]; simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64]
      simp only [Size.bits, Nat.reduceMul, Int.reducePow]
      simp; omega
    have ha0 : ax + (dl.length : Int) ≠ 0 := by omega
    have hal' : Align.isAligned al (ax + dl.length) = true := by simp [Align.isAligned]; omega
    simp [Machine.check_value, ensureElseUB, Machine.check_ptr,
      Machine.check_ptr_metadata, PtrType.meta_kind, LayoutStrategy.meta_kind, Machine.compute_size,
      Machine.compute_align, Machine.compute_size_and_align, basicMemory_dereferenceable, BasicMemory.check_ptr,
      ConcurrentMemory.dereferenceable, hb1, hb2, ha0, hal', AllocList.ofArray, hk', Allocation.size]
    rw [ite_eq_right (show ¬ sz = 0 by omega), ite_eq_right (show ¬ (((dl.length : Nat) : Int) < 0 ∨ (m.length : Int) + (dr.length : Int) < (sz : Int)) by omega)]
    rfl
  · minirust_exec
  · intros
    minirust_exec

open Entry in
/-- A raw pointer. -/
theorem TypedAt.raw {pre : List Allocation} {p : ThinPointer BasicProvenance} {bs : Bytes} (he : encode_ptr p = .ok bs) :
    TypedAt pre (.Ptr (.Raw .None)) (.Ptr ⟨p, none⟩) bs := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Ty.decode, decodePtr, PtrType.as_wide_pair, PtrType.meta_kind]
    rw [(decode_ptr_of_encode he).1]; rfl
  · simp only [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind]
    exact he
  · intros
    have hb := (decode_ptr_of_encode he).2.2
    simp [Machine.check_value, ensureElseUB, Machine.check_ptr, Machine.check_ptr_metadata, PtrType.meta_kind, hb]
    first | done | rfl
  · minirust_exec
  · intros
    minirust_exec

end MiniRust
