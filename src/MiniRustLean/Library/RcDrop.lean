import MiniRustLean.Library.RcWeakDrop
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.PayloadLayouts


/-!
# The drop of a singly linked `Option<Rc<RefCell<P>>>` chain, for every payload layout

`drop_in_place::<Option<Rc<RefCell<P>>>>` with `Rc::drop`, `drop_slow` and the node's drop glue in
one bundle (`OptRcDropL`, generic over `rust/rc.rs`'s `Node`/`INode` and `rust/rc2.rs`'s
`NNode`/`UNode`/`KNode`), so that the recursion back to the drop stays in one `Names` record. The
payload `P` is any struct whose field `fi` (at offset `o`) is the `Option<Rc<RefCell<P>>>` link and
whose other fields need no drop (`ChainLayout`); its bytes are `pl` (before the link) and `pr`
(after it).

A uniquely owned prefix of nodes (`RcUniqAt`, strong and weak count `1`) up to a shared node `e`
(or null) is dropped and deallocated (`rcDeadAll`), and `e` loses one strong count (`rcEndPost`).
By induction on the prefix (`optRcDrop_summary`), from the drop of a shared `Rc`
(`rcDropSharedC_summary`), of the last one (`rcDropLast_summary`) and `drop_slow`
(`dropSlow_summary`: the rest of the chain by the induction hypothesis, then the implicit `Weak`,
`Library/RcWeakDrop.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

example : (OptRcDropNode.c0).getD 1 default = (8, optRcTy) := rfl

/-- The bytes of a node `RcInner<RefCell<T>>` of a singly linked chain: the counts, the borrow
flag, then `T`'s bytes, `pl`, the `next` link, `pr`. -/
def rcCellBytes (s : RcState) (pl : List (AbstractByte BasicProvenance)) (nx : Option (Nat × Int))
    (pr : List (AbstractByte BasicProvenance)) : List (AbstractByte BasicProvenance) :=
  (u64Bytes s.strong).toList ++ (u64Bytes s.weak).toList ++ i64Bytes s.flag ++ pl ++ optPtrBytes nx ++ pr

structure RcShared where
  k : Nat
  a : Int
  s : Nat
  dn : List (AbstractByte BasicProvenance)
  kd : AllocationKind

def RcEndAt (sI : Nat) (allocs : List Allocation) : Option RcShared → Prop
  | none => True
  | some e => allocs[e.k]? = some ⟨((u64Bytes (e.s + 1)).toList ++ e.dn).toArray, e.a, 8, e.kd, true, ()⟩ ∧
      e.dn.length + 8 = sI ∧ BoxAddr e.a sI ∧ 1 ≤ e.s ∧ e.s + 1 < 18446744073709551616

def rcEndPost (allocs : List Allocation) : Option RcShared → List Allocation
  | none => allocs
  | some e => allocs.set e.k ⟨((u64Bytes e.s).toList ++ e.dn).toArray, e.a, 8, e.kd, true, ()⟩

def RcUniqAt (o sI : Nat) (allocs : List Allocation) :
    Option (Nat × Int) → List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance)) →
      List Nat → Option RcShared → Prop
  | p, [], [], e => p = e.map (fun e => (e.k, e.a))
  | some (k, a), (pl, pr) :: ds, k' :: ks, e => k' = k ∧ ∃ nx,
      allocs[k]? = some ⟨(rcCellBytes ⟨1, 1, 0⟩ pl nx pr).toArray, a, 8, .Heap, true, ()⟩ ∧
      pl.length = o ∧ 24 + o + 8 + pr.length = sI ∧ BoxAddr a sI ∧ RcUniqAt o sI allocs nx ds ks e
  | _, _, _, _ => False

def rcDead (a : Allocation) : Allocation :=
  { a with data := ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ a.data.toList.drop 16).toArray,
           live := false }

def rcDeadAll (allocs : List Allocation) : List Nat → List Allocation
  | [] => allocs
  | k :: ks => (rcDeadAll allocs ks).modify k rcDead

/-- The layout facts every summary of the chain assumes: `next` is field `fi` of the payload,
at offset `o`; the sizes of `T`, `RefCell<T>`, `RcInner<RefCell<T>>`. -/
structure ChainLayout (pt : List (Nat × Ty)) (fi : Int) (sT sR sI o : Nat) : Prop where
  fi0 : 0 ≤ fi
  fil : fi < pt.length
  fo : pt[fi.toNat]! = (o, optRcTy)
  o8 : o % 8 = 0
  oT : o + 8 ≤ sT
  hR : sT + 8 = sR
  hI : sR + 16 = sI
  I24 : 24 ≤ sI
  I8 : sI % 8 = 0
  I62 : sI < 4611686018427387904

def OptRcDropSpec (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (f : Function) (oo sI : Nat) (ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance))) : Prop :=
  ∀ (ids : List Nat) (p : Option (Nat × Int)) (e : Option RcShared)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨(dl ++ optPtrBytes p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
    RcUniqAt oo sI pre p ds ids e → RcEndAt sI pre e → ids.Nodup → kx ∉ ids →
    (∀ e' ∈ e, e'.k ∉ ids ∧ e'.k ≠ kx) →
    Reaches o (CallExitZ prog gp fp vp (rcDeadAll (rcEndPost pre e) ids) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f 3 k x0 x1 nb ub :: cf :: callers) out c)

minirust_generic_library OptRcDropL from "rust/rc.json" fn 12
  also 10, 16 in "rust/rc2.json", 15 in "rust/rc2.json", 14 in "rust/rc2.json"
  uses RcInner, RcStrong, RcDecStrong, WeakDrop

theorem RcUniqAt.append {o sI : Nat} {allocs : List Allocation} (L : List Allocation) :
    ∀ {p : Option (Nat × Int)} {ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance))} {ids : List Nat} {e : Option RcShared},
      RcUniqAt o sI allocs p ds ids e → RcUniqAt o sI (allocs ++ L) p ds ids e
  | _, [], [], _, h => h
  | some _, (_, _) :: _, _ :: _, _, ⟨hk, nx, hn, hl, hs, ha, hr⟩ =>
    ⟨hk, nx, getElem?_append_of_some hn, hl, hs, ha, RcUniqAt.append L hr⟩
  | none, _ :: _, _, _, h => h.elim
  | _, [], _ :: _, _, h => h.elim
  | some _, _ :: _, [], _, h => h.elim

theorem RcUniqAt.lt {o sI : Nat} {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance))} {ids : List Nat} {e : Option RcShared},
      RcUniqAt o sI allocs p ds ids e → ∀ k ∈ ids, k < allocs.length
  | _, [], [], _, _ => by simp
  | some (k, a), (_, _) :: ds, k' :: ks, e, ⟨hk, nx, hn, _, _, _, hr⟩ => by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · subst hk; exact (List.getElem?_eq_some_iff.mp hn).1
    · exact RcUniqAt.lt hr j hj
  | none, _ :: _, _, _, h => h.elim
  | _, [], _ :: _, _, h => h.elim
  | some _, _ :: _, [], _, h => h.elim

theorem RcEndAt.append {sI : Nat} {allocs : List Allocation} (L : List Allocation) :
    ∀ {e : Option RcShared}, RcEndAt sI allocs e → RcEndAt sI (allocs ++ L) e
  | none, h => h
  | some _, ⟨h1, h2⟩ => ⟨getElem?_append_of_some h1, h2⟩

theorem RcEndAt.lt {sI : Nat} {allocs : List Allocation} :
    ∀ {e : Option RcShared}, RcEndAt sI allocs e → ∀ e' ∈ e, e'.k < allocs.length
  | none, _ => by simp
  | some _, ⟨h1, _⟩ => by
    intro e' he; simp only [Option.mem_def, Option.some.injEq] at he; subst he
    exact (List.getElem?_eq_some_iff.mp h1).1

@[simp, minirust_simps, minirust_length] theorem length_rcEndPost (allocs : List Allocation) (e : Option RcShared) :
    (rcEndPost allocs e).length = allocs.length := by
  cases e <;> simp [rcEndPost]

@[simp, minirust_simps, minirust_length] theorem length_rcDeadAll (allocs : List Allocation) (ids : List Nat) :
    (rcDeadAll allocs ids).length = allocs.length := by
  induction ids with
  | nil => rfl
  | cons k ks ih => simp [rcDeadAll, ih]

theorem rcEndPost_append {l₁ : List Allocation} (l₂ : List Allocation) {e : Option RcShared}
    (h : ∀ e' ∈ e, e'.k < l₁.length) : rcEndPost (l₁ ++ l₂) e = rcEndPost l₁ e ++ l₂ := by
  cases e with
  | none => rfl
  | some e => simp only [rcEndPost]; exact List.set_append_left _ _ (h e rfl)

theorem rcDeadAll_append {l₁ : List Allocation} (l₂ : List Allocation) {ids : List Nat}
    (h : ∀ k ∈ ids, k < l₁.length) : rcDeadAll (l₁ ++ l₂) ids = rcDeadAll l₁ ids ++ l₂ := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [rcDeadAll, ih h.2]
    apply List.ext_getElem?; intro i
    rw [List.getElem?_modify]
    by_cases hi : j = i
    · subst hi
      rw [List.getElem?_append_left (by simp [h.1]), List.getElem?_append_left (by simp [h.1]),
        List.getElem?_modify]
    · simp only [hi, ite_false]
      by_cases hl : i < (rcDeadAll l₁ js).length
      · rw [List.getElem?_append_left hl, List.getElem?_append_left (by simpa using hl),
          List.getElem?_modify]; simp [hi]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp at hl ⊢; omega)]
        simp

theorem getElem?_rcEndPost_of_ne {allocs : List Allocation} {e : Option RcShared} {i : Nat}
    (h : ∀ e' ∈ e, e'.k ≠ i) : (rcEndPost allocs e)[i]? = allocs[i]? := by
  cases e with
  | none => rfl
  | some e => simp only [rcEndPost]; exact List.getElem?_set_ne (h e rfl)

theorem getElem?_rcDeadAll_of_not_mem {allocs : List Allocation} {ids : List Nat} {i : Nat}
    (h : i ∉ ids) : (rcDeadAll allocs ids)[i]? = allocs[i]? := by
  induction ids with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h
    simp [rcDeadAll, Ne.symm h.1, ih h.2]

theorem RcUniqAt.set_of_not_mem {o sI : Nat} {allocs : List Allocation} {kn : Nat} (A : Allocation) :
    ∀ {p : Option (Nat × Int)} {ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance))} {ids : List Nat} {e : Option RcShared},
      RcUniqAt o sI allocs p ds ids e → kn ∉ ids → RcUniqAt o sI (allocs.set kn A) p ds ids e
  | _, [], [], _, h, _ => h
  | some (k, a), (_, _) :: ds, k' :: ks, e, ⟨hk, nx, hn, hl, hs, ha, hr⟩, hm => by
    simp only [List.mem_cons, not_or] at hm
    subst hk
    exact ⟨rfl, nx, by rw [List.getElem?_set_ne hm.1]; exact hn, hl, hs, ha,
      RcUniqAt.set_of_not_mem A hr hm.2⟩
  | none, _ :: _, _, _, h, _ => h.elim
  | _, [], _ :: _, _, h, _ => h.elim
  | some _, _ :: _, [], _, h, _ => h.elim

theorem RcEndAt.set_ne {sI : Nat} {allocs : List Allocation} {kn : Nat} (A : Allocation) :
    ∀ {e : Option RcShared}, RcEndAt sI allocs e → (∀ e' ∈ e, e'.k ≠ kn) →
      RcEndAt sI (allocs.set kn A) e
  | none, h, _ => h
  | some e, ⟨h1, h2⟩, hn => ⟨by rw [List.getElem?_set_ne (Ne.symm (hn e rfl))]; exact h1, h2⟩

theorem rcEndPost_set_comm (allocs : List Allocation) {kn : Nat} (A : Allocation)
    {e : Option RcShared} (hn : ∀ e' ∈ e, e'.k ≠ kn) :
    rcEndPost (allocs.set kn A) e = (rcEndPost allocs e).set kn A := by
  cases e with
  | none => rfl
  | some e => simp only [rcEndPost]; exact List.set_comm _ _ (Ne.symm (hn e rfl))

theorem rcDeadAll_set_comm (allocs : List Allocation) {kn : Nat} (A : Allocation) :
    ∀ {ids : List Nat}, kn ∉ ids → rcDeadAll (allocs.set kn A) ids = (rcDeadAll allocs ids).set kn A
  | [], _ => rfl
  | j :: js, hm => by
    simp only [List.mem_cons, not_or] at hm
    simp only [rcDeadAll, rcDeadAll_set_comm allocs A hm.2]
    apply List.ext_getElem?; intro i
    rw [List.getElem?_modify, List.getElem?_set, List.getElem?_set, List.getElem?_modify]
    by_cases h1 : j = i <;> by_cases h2 : kn = i <;> simp_all

theorem rcDeadAll_cons_of_getElem? {allocs : List Allocation} {kn : Nat} {A : Allocation}
    {ks : List Nat} (h : allocs[kn]? = some A) (hm : kn ∉ ks) :
    rcDeadAll allocs (kn :: ks) = (rcDeadAll allocs ks).set kn (rcDead A) := by
  simp only [rcDeadAll]
  apply List.ext_getElem?; intro i
  rw [List.getElem?_modify, List.getElem?_set]
  by_cases h1 : kn = i
  · subst h1; rw [getElem?_rcDeadAll_of_not_mem hm, h]; simp [(List.getElem?_eq_some_iff.mp h).1]
  · simp [h1]

theorem rcDead_node (pl pr : List (AbstractByte BasicProvenance)) (nx : Option (Nat × Int)) (an : Int) :
    rcDead ⟨(rcCellBytes ⟨1, 1, 0⟩ pl nx pr).toArray, an, 8, .Heap, true, ()⟩ =
      ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (i64Bytes 0 ++ pl ++ optPtrBytes nx ++ pr)).toArray,
        an, 8, .Heap, false, ()⟩ := by
  simp [rcDead, rcCellBytes, u64Bytes_size, List.drop_append]

/-- The allocations after a recursive drop, with the junk `L` of the calls after the chain's
allocations moved out (`rw` right after the call). -/
theorem chain_post_append {pre : List Allocation} (L : List Allocation) {ks : List Nat}
    {e : Option RcShared} (hks : ∀ k ∈ ks, k < pre.length) (he : ∀ e' ∈ e, e'.k < pre.length) :
    rcDeadAll (rcEndPost (pre ++ L) e) ks = rcDeadAll (rcEndPost pre e) ks ++ L := by
  rw [rcEndPost_append L he, rcDeadAll_append L (by simpa using hks)]

/-- `chain_post_append` after the node `kn`'s own update `N0` (its strong count to `0`) and
its final value `D`. -/
theorem chain_post_set_append {pre : List Allocation} (L : List Allocation) {kn : Nat}
    (N0 D : Allocation) {ks : List Nat} {e : Option RcShared} (hkn : kn < pre.length)
    (hks : ∀ k ∈ ks, k < pre.length) (he : ∀ e' ∈ e, e'.k < pre.length ∧ e'.k ≠ kn)
    (hm : kn ∉ ks) :
    (rcDeadAll (rcEndPost (pre.set kn N0 ++ L) e) ks).set kn D =
      (rcDeadAll (rcEndPost pre e) ks).set kn D ++ L := by
  rw [chain_post_append L (by simpa using hks) (by simpa using fun e' h => (he e' h).1),
    rcEndPost_set_comm _ _ (fun e' h => (he e' h).2), rcDeadAll_set_comm _ _ hm,
    List.set_append_left _ _ (by simpa using hkn), List.set_set]

/-- The node `kn` of a prefix, after the rest of the chain was dropped. -/
theorem getElem?_chain_post {pre : List Allocation} {ks : List Nat} {e : Option RcShared}
    {kn : Nat} (hm : kn ∉ ks) (he : ∀ e' ∈ e, e'.k ≠ kn) :
    (rcDeadAll (rcEndPost pre e) ks)[kn]? = pre[kn]? := by
  rw [getElem?_rcDeadAll_of_not_mem hm, getElem?_rcEndPost_of_ne he]

theorem RcUniqAt.cons_iff {o sI : Nat} {allocs : List Allocation} {p : Option (Nat × Int)}
    {pl pr : List (AbstractByte BasicProvenance)}
    {ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance))}
    {ids : List Nat} {e : Option RcShared} :
    RcUniqAt o sI allocs p ((pl, pr) :: ds) ids e ↔ ∃ kn an ks nx, p = some (kn, an) ∧ ids = kn :: ks ∧
      allocs[kn]? = some ⟨(rcCellBytes ⟨1, 1, 0⟩ pl nx pr).toArray, an, 8, .Heap, true, ()⟩ ∧
      pl.length = o ∧ 24 + o + 8 + pr.length = sI ∧ BoxAddr an sI ∧ RcUniqAt o sI allocs nx ds ks e := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [RcUniqAt]

theorem RcUniqAt.nil_iff {o sI : Nat} {allocs : List Allocation} {p : Option (Nat × Int)} {ids : List Nat}
    {e : Option RcShared} :
    RcUniqAt o sI allocs p [] ids e ↔ ids = [] ∧ p = e.map (fun e => (e.k, e.a)) := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [RcUniqAt]

/-- `chain_post_append` for the post of the last `Rc`'s drop. -/
theorem chain_post_append_set {pre : List Allocation} (L : List Allocation) {kn : Nat}
    (D : Allocation) {ks : List Nat} {e : Option RcShared} (hkn : kn < pre.length)
    (hks : ∀ k ∈ ks, k < pre.length) (he : ∀ e' ∈ e, e'.k < pre.length) :
    (rcDeadAll (rcEndPost (pre ++ L) e) ks).set kn D =
      (rcDeadAll (rcEndPost pre e) ks).set kn D ++ L := by
  rw [chain_post_append L hks he, List.set_append_left _ _ (by simpa using hkn)]


syntax "rc_chain_at" : tactic
macro_rules
  | `(tactic| rc_chain_at) => `(tactic| first
      | assumption
      | (refine RcUniqAt.append _ ?_; rc_chain_at)
      | (refine RcEndAt.append _ ?_; rc_chain_at))
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| rc_chain_at)

/-- A node read back after its own update, up to the cast `((0 : Nat) : Int)` of a count. -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic|
      (rw [List.getElem?_append_left (by simp only [List.length_set]; omega),
        List.getElem?_set_self (by omega)]; simp))

theorem dropSlow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropL.Names) (pt : List (Nat × Ty)) (fi : Int) (sT sR sI oo : Nat)
    (hb : OptRcDropL.Body prog ns pt sT sR sI fi) (hp : OptRcDropL.Ptrs fp ns)
    (hL : ChainLayout pt fi sT sR sI oo)
    (ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance)))
    (hrec : OptRcDropSpec o prog gp fp vp (OptRcDropL.ptr_drop_in_place ns pt sT sR sI fi) oo sI ds)
    (ks : List Nat) (e : Option RcShared) (kn : Nat) (an : Int)
    (pl pr : List (AbstractByte BasicProvenance)) (nx : Option (Nat × Int))
    (kx : Nat) (ax : Int) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → 0 < raddr → raddr < 18446744073709551616 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dlx ++ ptrBytes kn an ++ drx).toArray, ax, 8, kdx, true, ()⟩ →
      dlx.length % 8 = 0 → BoxAddr ax (dlx.length + 8 + drx.length) →
      pre[kn]? = some ⟨(rcCellBytes ⟨0, 1, 0⟩ pl nx pr).toArray, an, 8, .Heap, true, ()⟩ →
      pl.length = oo → 24 + oo + 8 + pr.length = sI → BoxAddr an sI →
      RcUniqAt oo sI pre nx ds ks e → RcEndAt sI pre e → ks.Nodup → kn ∉ ks → kx ∉ ks → r ∉ ks →
      (∀ e' ∈ e, e'.k ∉ ks ∧ e'.k ≠ kn) → (∀ e' ∈ e, e'.k ≠ kx ∧ e'.k ≠ r) →
      kx ≠ kn → kx ≠ r → kn ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((rcDeadAll (rcEndPost pre e) ks).set kn
            ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (i64Bytes 0 ++ pl ++ optPtrBytes nx ++ pr)).toArray,
              an, 8, .Heap, false, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptRcDropL.Rc_drop_slow ns pt sT sR sI fi) 6 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' h0 h1 hX hdlx hax hN hpl hpr han
    hU hE hnd hkn hkx hkr he he' hxn hxr hnr
  subst hk
  obtain ⟨hfi0, hfil, hfo, ho8, hoT, hR, hI, hI24, hI8, hI62⟩ := hL
  have hW := hb.WeakDrop; have pW := hp.WeakDrop
  have := hW.ptr_drop_in_place; have := pW.ptr_drop_in_place
  revert hW pW
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hW pW
  obtain ⟨hrl, hR'⟩ := hslot.elim0
  have hksl := RcUniqAt.lt hU
  have hel := RcEndAt.lt hE
  have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hl24 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ pl).length = 24 + oo := by
    simp [u64Bytes_size, i64Bytes_length, hpl]; omega
  have hN32 : pre[kn]? = some ⟨(((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ pl) ++
      optPtrBytes nx ++ pr).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [hN]; simp [rcCellBytes]
  simp only [rcCellBytes] at hN
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [OptRcDropL.ptr_drop_in_place]
  rw [show an + 16 + 8 + (oo : Int) =
      an + ↑((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ pl).length by
    rw [hl24]; omega]
  have hb24 : BoxAddr an (((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ pl).length + 8 +
      pr.length) := by
    rw [hl24]; rw [show 24 + oo + 8 + pr.length = sI by omega]; exact han
  have hd24 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ pl).length % 8 = 0 := by
    rw [hl24]; omega
  minirust_call' (hrec ks nx e kn an .Heap _ pr) entering 2
  simp only [soloMachine] at ⊢
  rw [chain_post_append _ hksl (fun e' h => hel e' h)]
  have hNp : (rcDeadAll (rcEndPost pre e) ks)[kn]? = some ⟨((u64Bytes 0).toList ++ (u64Bytes 1).toList ++
      (i64Bytes 0 ++ pl ++ optPtrBytes nx ++ pr)).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [getElem?_chain_post hkn (fun e' h => (he e' h).2), hN]; simp
  have hRX : (rcDeadAll (rcEndPost pre e) ks)[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [getElem?_chain_post hkr (fun e' h => (he' e' h).2)]; exact hR'
  have hdn : (i64Bytes 0 ++ pl ++ optPtrBytes nx ++ pr).length + 16 = sI := by
    simp [i64Bytes_length, optPtrBytes_length, hpl]; omega
  minirust_steps_to [WeakDrop.ptr_drop_in_place]
  minirust_call' (weakDropLast_summary o prog gp fp vp ns.WeakDrop pt sT sR sI hW pW kn an
    (i64Bytes 0 ++ pl ++ optPtrBytes nx ++ pr) _ _ _ _) entering 2
  simp only [soloMachine] at ⊢
  minirust_run 24
  minirust_exit

/-- **`drop_in_place::<Rc<RefCell<Node>>>(p)`, another `Rc` still holds the node**: `p` points to
an `Rc` (offset `dl.length` of allocation `kx`) to the node `kn` with strong count `s + 1`,
`s ≥ 1`: the count is `s`, and nothing else changes. -/
theorem rcDropSharedC_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropL.Names) (pt : List (Nat × Ty)) (fi : Int) (sT sR sI oo : Nat)
    (hb : OptRcDropL.Body prog ns pt sT sR sI fi) (hp : OptRcDropL.Ptrs fp ns)
    (hL : ChainLayout pt fi sT sR sI oo)
    (kn : Nat) (an : Int) (s : Nat) (dn : List (AbstractByte BasicProvenance)) (kdn : AllocationKind) :
    ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k →
      0 < x0 → x0 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + 8 < 18446744073709551616 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      pre[kn]? = some ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ →
      dn.length + 8 = sI → BoxAddr an sI → kx ≠ kn → 1 ≤ s → s + 1 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptRcDropL.ptr_drop_in_place_38 ns pt sT sR sI fi) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0' h0'' h1 h1' h1''
    hX hdl hax hN hdn han hxn hs hs'
  subst hk
  obtain ⟨hfi0, hfil, hfo, ho8, hoT, hLR, hLI, hLI24, hLI8, hLI62⟩ := hL
  have hI := hb.RcInner; have pI := hp.RcInner
  have hD := hb.RcDecStrong; have pD := hp.RcDecStrong
  have hS := hb.RcStrong; have pS := hp.RcStrong
  have := hI.Rc_inner; have := pI.Rc_inner
  have := hD.RcInner_dec_strong; have := pD.RcInner_dec_strong
  have := hS.RcInner_strong; have := pS.RcInner_strong
  revert hI pI hD pD hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hI pI hD pD hS pS
  have hkx : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have hkn : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  have hl1 : ((u64Bytes (s + 1)).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have ⟨hn0, hn1, hn2⟩ := han
  have ⟨ha0, ha1, ha2⟩ := hax
  have hl2 : ((u64Bytes s).toList ++ dn).length = sI := by simp [u64Bytes]; omega
  have hu1 : (u64Bytes ((s : Int) + 1) : Array (AbstractByte BasicProvenance)).toList.length = 8 := by simp [u64Bytes]
  have hu0 : (u64Bytes (s : Int) : Array (AbstractByte BasicProvenance)).toList.length = 8 := by simp [u64Bytes]
  have hXu' : ∀ hh : kx < pre.length,
      pre[kx] = ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX)
  have hXu := hX
  simp only [ptrBytes] at hXu hXu'
  have hNu' : ∀ hh : kn < pre.length,
      pre[kn] = ⟨((u64Bytes (s + 1)).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN)
  simp only [u64Bytes] at hNu'
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RcInner.Rc_inner]
  minirust_call (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI hI pI kn an
      ((u64Bytes (s + 1)).toList ++ dn) kdn kx ax kd dl dr)
    entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RcDecStrong.RcInner_dec_strong]
  minirust_call (rcDecStrong_summary o prog gp fp vp ns.RcDecStrong pt sT sR sI hD pD kn an s dn kdn)
    entering 2
  have hN2 : (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn]? =
      some ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ := by
    simp [hkn]
  have hX2 : (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kx]? =
      some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hxn)]; exact hX
  have hX2' : ∀ hh : kx < (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩).length,
      (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kx] =
        ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hX2)
  simp only [ptrBytes] at hX2'
  have hN2' : ∀ hh : kn < (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩).length,
      (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩)[kn] =
        ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩ :=
    fun hh => Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hN2)
  simp only [u64Bytes] at hN2'
  simp only [soloMachine] at ⊢
  minirust_steps_to [RcInner.Rc_inner]
  minirust_call (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI hI pI kn an
      ((u64Bytes s).toList ++ dn) kdn kx ax kd dl dr)
    entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RcStrong.RcInner_strong]
  minirust_call (rcStrong_summary o prog gp fp vp ns.RcStrong pt sT sR sI hS pS kn an s dn kdn)
    entering 2
  simp only [soloMachine, u64Bytes] at ⊢
  minirust_run 200
  refine Reaches.here (M := BasicMemory) ?_
  try minirust_exec
  unfold CallExitZ
  refine ⟨_, _, _, ?_, rfl⟩
  simp
  simp only [or_imp, forall_and, forall_eq]
  simp only [true_and]
  repeat' constructor
  all_goals intro x hx
  all_goals solve_by_elim [And.left, And.right]

/-- The node after the drop of its last `Rc` (and, by `drop_slow`, of the implicit `Weak`):
both counts `0`, deallocated. -/
abbrev rcNodeDead (pl : List (AbstractByte BasicProvenance)) (nx : Option (Nat × Int))
    (pr : List (AbstractByte BasicProvenance)) (an : Int) : Allocation :=
  ⟨((u64Bytes 0).toList ++ ((u64Bytes 0).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr))))).toArray,
    an, 8, .Heap, false, ()⟩

/-- **`drop_in_place::<Rc<RefCell<Node>>>(p)`, the last `Rc` of the node `kn`** (strong and weak
count `1`): the strong count drops to `0`, so `drop_slow` drops the node's `next` (the uniquely
owned prefix `ks` up to `e`, by `hrec`) and deallocates the node. -/
theorem rcDropLast_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropL.Names) (pt : List (Nat × Ty)) (fi : Int) (sT sR sI oo : Nat)
    (hb : OptRcDropL.Body prog ns pt sT sR sI fi) (hp : OptRcDropL.Ptrs fp ns)
    (hL : ChainLayout pt fi sT sR sI oo)
    (ds : List (List (AbstractByte BasicProvenance) × List (AbstractByte BasicProvenance)))
    (hrec : OptRcDropSpec o prog gp fp vp (OptRcDropL.ptr_drop_in_place ns pt sT sR sI fi) oo sI ds)
    (ks : List Nat) (e : Option RcShared) (kn : Nat) (an : Int)
    (pl pr : List (AbstractByte BasicProvenance)) (nx : Option (Nat × Int)) :
    ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      pre[kn]? = some ⟨(rcCellBytes ⟨1, 1, 0⟩ pl nx pr).toArray, an, 8, .Heap, true, ()⟩ →
      pl.length = oo → 24 + oo + 8 + pr.length = sI → BoxAddr an sI →
      RcUniqAt oo sI pre nx ds ks e → RcEndAt sI pre e → ks.Nodup → kn ∉ ks → kx ∉ ks → kx ≠ kn →
      (∀ e' ∈ e, e'.k ∉ ks ∧ e'.k ≠ kn ∧ e'.k ≠ kx) →
      Reaches o (CallExitZ prog gp fp vp
          ((rcDeadAll (rcEndPost pre e) ks).set kn (rcNodeDead pl nx pr an)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptRcDropL.ptr_drop_in_place_38 ns pt sT sR sI fi) 2 k x0 x1 nb ub :: cf :: callers)
          out c) := by
  intro kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax hN hpl hpr han
    hU hE hnd hkn hkx hxn he
  subst hk
  have hL' := hL
  obtain ⟨hfi0, hfil, hfo, ho8, hoT, hLR, hLI, hLI24, hLI8, hLI62⟩ := hL
  have hb' := hb; have hp' := hp
  have hI := hb.RcInner; have pI := hp.RcInner
  have hD := hb.RcDecStrong; have pD := hp.RcDecStrong
  have hS := hb.RcStrong; have pS := hp.RcStrong
  have := hI.Rc_inner; have := pI.Rc_inner
  have := hD.RcInner_dec_strong; have := pD.RcInner_dec_strong
  have := hS.RcInner_strong; have := pS.RcInner_strong
  revert hI pI hD pD hS pS
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hI pI hD pD hS pS
  have hksl := RcUniqAt.lt hU
  have hel := RcEndAt.lt hE
  have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  -- the node's bytes after its strong count (`dec_strong`'s `dn`), and the node at counts 1 and 0
  have hdn : ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr)))).length + 8 = sI := by
    simp [u64Bytes_size, i64Bytes_length, optPtrBytes_length, hpl]; omega
  have hN1 : pre[kn]? = some ⟨((u64Bytes ((0 : Nat) + 1 : Int)).toList ++
      ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr))))).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [hN]; simp [rcCellBytes]
  have hl40 : (rcCellBytes ⟨1, 1, 0⟩ pl nx pr).length = sI := by
    simp [rcCellBytes, u64Bytes_size, i64Bytes_length, optPtrBytes_length, hpl]; omega
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI hI pI kn an
      (rcCellBytes ⟨1, 1, 0⟩ pl nx pr) .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcDecStrong.RcInner_dec_strong] (rcDecStrong_summary o prog gp fp vp
      ns.RcDecStrong pt sT sR sI hD pD kn an 0 ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr))))
      .Heap) entering 2
  -- the node at counts 0 and 1, and the chain facts for the allocations with it
  have hN0 : (pre.set kn ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++
      (pl ++ (optPtrBytes nx ++ pr))))).toArray, an, 8, .Heap, true, ()⟩)[kn]? =
      some ⟨(rcCellBytes ⟨0, 1, 0⟩ pl nx pr).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [List.getElem?_set_self hknl]; simp [rcCellBytes]
  have hU0 := RcUniqAt.set_of_not_mem ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++
      (pl ++ (optPtrBytes nx ++ pr))))).toArray, an, 8, .Heap, true, ()⟩ hU hkn
  have hE0 := RcEndAt.set_ne ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++
      (pl ++ (optPtrBytes nx ++ pr))))).toArray, an, 8, .Heap, true, ()⟩ hE (fun e' h => (he e' h).2.1)
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner pt sT sR sI hI pI kn an
      ((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr)))))
      .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcStrong.RcInner_strong] (rcStrong_summary o prog gp fp vp ns.RcStrong pt sT sR sI hS pS kn an 0
      ((u64Bytes 1).toList ++ (i64Bytes 0 ++ (pl ++ (optPtrBytes nx ++ pr)))) .Heap) entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [OptRcDropL.Rc_drop_slow] (dropSlow_summary o prog gp fp vp ns pt fi sT sR sI oo hb' hp' hL' ds hrec ks e kn an
    pl pr nx kx ax kd dl dr) entering 2
  rw [chain_post_set_append _ _ _ hknl hksl (fun e' h => ⟨hel e' h, (he e' h).2.1⟩) hkn]
  minirust_run 24
  try simp only [List.append_assoc] at ⊢
  minirust_exit

theorem optRcDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropL.Names) (pt : List (Nat × Ty)) (fi : Int) (sT sR sI oo : Nat)
    (hb : OptRcDropL.Body prog ns pt sT sR sI fi) (hp : OptRcDropL.Ptrs fp ns)
    (hL : ChainLayout pt fi sT sR sI oo) :
    ∀ ds, OptRcDropSpec o prog gp fp vp (OptRcDropL.ptr_drop_in_place ns pt sT sR sI fi) oo sI ds := by
  have hb' := hb; have hp' := hp
  have hL' := hL
  obtain ⟨hfi0, hfil, hfo, ho8, hoT, hLR, hLI, hLI24, hLI8, hLI62⟩ := hL
  have hD := hb.ptr_drop_in_place_38; have pD := hp.ptr_drop_in_place_38
  revert hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hD pD ds
  induction ds with
  | nil =>
    intro ids p e kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax
      hU hE hnd hkx he
    subst hk
    obtain ⟨rfl, rfl⟩ := RcUniqAt.nil_iff.mp hU
    have hkxl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
    rcases e with _ | ⟨kn, an, sn, dn, kdn⟩
    · -- `None`: nothing to drop
      simp only [Option.map_none, optPtrBytes_none, List.replicate_succ, List.replicate_zero] at hX
      minirust_facts
      simp only [dropFrame1, soloMachine, ptrBytes, rcDeadAll, rcEndPost] at ⊢
      minirust_run 24
      minirust_exit
    · -- a shared node: its strong count minus one
      obtain ⟨hN, hdn, han, hs1, hs2⟩ := hE
      dsimp only at hN hdn han hs1 hs2 he
      simp only [Option.map_some, optPtrBytes_some] at hX
      have hxn : kx ≠ kn := Ne.symm (he _ rfl).2
      minirust_facts
      simp only [dropFrame1, soloMachine, ptrBytes, rcDeadAll, rcEndPost] at ⊢
      minirust_call_at [OptRcDropL.ptr_drop_in_place_38] (rcDropSharedC_summary o prog gp fp vp ns pt fi sT sR sI oo hb' hp' hL'
        kn an sn dn kdn kx ax kd dl dr) entering 2
      minirust_run 24
      minirust_exit
  | cons d ds ih =>
    obtain ⟨pl, pr⟩ := d
    intro ids p e kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax
      hU hE hnd hkx he
    subst hk
    obtain ⟨kn, an, ks, nx, rfl, rfl, hN, hpl, hpr, han, hT⟩ := RcUniqAt.cons_iff.mp hU
    simp only [List.nodup_cons] at hnd
    obtain ⟨hkn, hnd⟩ := hnd
    simp only [List.mem_cons, not_or] at hkx
    obtain ⟨hxn, hkx⟩ := hkx
    have he' : ∀ e' ∈ e, e'.k ∉ ks ∧ e'.k ≠ kn ∧ e'.k ≠ kx := by
      intro e' h; have := he e' h; simp only [List.mem_cons, not_or] at this
      exact ⟨this.1.2, this.1.1, this.2⟩
    have hksl := RcUniqAt.lt hT
    have hel := RcEndAt.lt hE
    have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
    -- the post: the node `kn` dead, after the rest
    rw [rcDeadAll_cons_of_getElem? (by rw [getElem?_rcEndPost_of_ne (fun e' h => (he' e' h).2.1)]; exact hN) hkn,
      rcDead_node]
    simp only [optPtrBytes_some] at hX
    minirust_facts
    simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
    minirust_call_at [OptRcDropL.ptr_drop_in_place_38] (rcDropLast_summary o prog gp fp vp ns pt fi sT sR sI oo hb' hp' hL'
      ds ih ks e kn an pl pr nx kx ax kd dl dr) entering 2
    rw [chain_post_append_set _ _ hknl hksl hel]
    minirust_run 24
    try simp only [List.append_assoc] at ⊢
    minirust_exit

end MiniRust.Library
