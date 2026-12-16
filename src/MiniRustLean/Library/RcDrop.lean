import MiniRustLean.Library.RcWeakDrop
import MiniRustLean.Proof.Call
import MiniRustLean.Proof.LayoutRc

/-!
# The drop of an `Option<Rc<RefCell<Node>>>` chain, in every program

`drop_in_place::<Option<Rc<RefCell<Node>>>>` (fn 12 of `rust/rc.rs`, with `Rc::drop`,
`drop_slow` and the node's drop glue in one bundle, so that the recursion back to fn 12 stays in
one `Names` record): a uniquely owned prefix of nodes (`RcUniqAt`, strong and weak count `1`) up
to a shared node `e` (or null) is dropped and deallocated (`rcDeadAll`), `e` loses one strong
count (`rcEndPost`). By induction on the prefix (`optRcDrop_summary`), from the drop of a shared
`Rc` (`rcDropSharedC_summary`), of the last one (`rcDropLast_summary`) and `drop_slow`
(`dropSlow_summary`, which drops the rest of the chain by the induction hypothesis and then the
implicit `Weak`, `Library/RcWeakDrop.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- The end of a uniquely owned prefix of a chain of `rc.rs` nodes: a shared node (strong count
`s + 1 ≥ 2`), which the drop leaves alive with one count less. -/
structure RcShared where
  k : Nat
  a : Int
  s : Nat
  dn : List (AbstractByte BasicProvenance)
  kd : AllocationKind

/-- The shared end node is stored (if any). -/
def RcEndAt (allocs : List Allocation) : Option RcShared → Prop
  | none => True
  | some e => allocs[e.k]? = some ⟨((u64Bytes (e.s + 1)).toList ++ e.dn).toArray, e.a, 8, e.kd, true, ()⟩ ∧
      e.dn.length = 32 ∧ BoxAddr e.a 40 ∧ 1 ≤ e.s ∧ e.s + 1 < 18446744073709551616

/-- The allocations after the drop reached the shared end node: its strong count minus one. -/
def rcEndPost (allocs : List Allocation) : Option RcShared → List Allocation
  | none => allocs
  | some e => allocs.set e.k ⟨((u64Bytes e.s).toList ++ e.dn).toArray, e.a, 8, e.kd, true, ()⟩

/-- **A uniquely owned prefix of `rc.rs` nodes** at `p`: the nodes `ids` with the values `vs`,
each with strong and weak count `1` and not borrowed, each `next` the following one; after them
the link is the shared end node `e` (or null). -/
def RcUniqAt (allocs : List Allocation) : Option (Nat × Int) → List Int → List Nat → Option RcShared → Prop
  | p, [], [], e => p = e.map (fun e => (e.k, e.a))
  | some (k, a), v :: vs, k' :: ks, e => k' = k ∧ ∃ nx,
      allocs[k]? = some ⟨(rcNodeBytes ⟨1, 1, 0⟩ v nx).toArray, a, 8, .Heap, true, ()⟩ ∧
      BoxAddr a 40 ∧ RcUniqAt allocs nx vs ks e
  | _, _, _, _ => False

/-- A node after its last strong and weak reference are gone: counts `0`, deallocated. -/
def rcDead (a : Allocation) : Allocation :=
  { a with data := ((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ a.data.toList.drop 16).toArray,
           live := false }

/-- `allocs` with the nodes `ids` dead (`rcDead`), the last one first. -/
def rcDeadAll (allocs : List Allocation) : List Nat → List Allocation
  | [] => allocs
  | k :: ks => (rcDeadAll allocs ks).modify k rcDead

/-- **`drop_in_place::<Option<Rc<RefCell<Node>>>>(p)`**, for a chain in any program: the option
at offset `dl.length` of allocation `kx` points to a uniquely owned prefix `ids` ending at the
shared node `e` (or null); afterwards every node of the prefix is dead and deallocated, `e` has
one strong count less, nothing else changes. -/
def OptRcDropSpec (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (f : Function) (vs : List Int) : Prop :=
  ∀ (ids : List Nat) (p : Option (Nat × Int)) (e : Option RcShared)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
    (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨(dl ++ optPtrBytes p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
    RcUniqAt pre p vs ids e → RcEndAt pre e → ids.Nodup → kx ∉ ids →
    (∀ e' ∈ e, e'.k ∉ ids ∧ e'.k ≠ kx) →
    Reaches o (CallExitZ prog gp fp vp (rcDeadAll (rcEndPost pre e) ids) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f 3 k x0 x1 nb ub :: cf :: callers) out c)

theorem RcUniqAt.append {allocs : List Allocation} (L : List Allocation) :
    ∀ {p : Option (Nat × Int)} {vs : List Int} {ids : List Nat} {e : Option RcShared},
      RcUniqAt allocs p vs ids e → RcUniqAt (allocs ++ L) p vs ids e
  | _, [], [], _, h => h
  | some _, _ :: _, _ :: _, _, ⟨hk, nx, hn, ha, hr⟩ =>
    ⟨hk, nx, getElem?_append_of_some hn, ha, RcUniqAt.append L hr⟩
  | none, _ :: _, _, _, h => h.elim
  | _, [], _ :: _, _, h => h.elim
  | some _, _ :: _, [], _, h => h.elim

theorem RcUniqAt.lt {allocs : List Allocation} :
    ∀ {p : Option (Nat × Int)} {vs : List Int} {ids : List Nat} {e : Option RcShared},
      RcUniqAt allocs p vs ids e → ∀ k ∈ ids, k < allocs.length
  | _, [], [], _, _ => by simp
  | some (k, a), v :: vs, k' :: ks, e, ⟨hk, nx, hn, _, hr⟩ => by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · subst hk; exact (List.getElem?_eq_some_iff.mp hn).1
    · exact RcUniqAt.lt hr j hj
  | none, _ :: _, _, _, h => h.elim
  | _, [], _ :: _, _, h => h.elim
  | some _, _ :: _, [], _, h => h.elim

theorem RcEndAt.append {allocs : List Allocation} (L : List Allocation) :
    ∀ {e : Option RcShared}, RcEndAt allocs e → RcEndAt (allocs ++ L) e
  | none, h => h
  | some _, ⟨h1, h2⟩ => ⟨getElem?_append_of_some h1, h2⟩

theorem RcEndAt.lt {allocs : List Allocation} :
    ∀ {e : Option RcShared}, RcEndAt allocs e → ∀ e' ∈ e, e'.k < allocs.length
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

theorem RcUniqAt.set_of_not_mem {allocs : List Allocation} {kn : Nat} (A : Allocation) :
    ∀ {p : Option (Nat × Int)} {vs : List Int} {ids : List Nat} {e : Option RcShared},
      RcUniqAt allocs p vs ids e → kn ∉ ids → RcUniqAt (allocs.set kn A) p vs ids e
  | _, [], [], _, h, _ => h
  | some (k, a), v :: vs, k' :: ks, e, ⟨hk, nx, hn, ha, hr⟩, hm => by
    simp only [List.mem_cons, not_or] at hm
    subst hk
    exact ⟨rfl, nx, by rw [List.getElem?_set_ne hm.1]; exact hn, ha,
      RcUniqAt.set_of_not_mem A hr hm.2⟩
  | none, _ :: _, _, _, h, _ => h.elim
  | _, [], _ :: _, _, h, _ => h.elim
  | some _, _ :: _, [], _, h, _ => h.elim

theorem RcEndAt.set_ne {allocs : List Allocation} {kn : Nat} (A : Allocation) :
    ∀ {e : Option RcShared}, RcEndAt allocs e → (∀ e' ∈ e, e'.k ≠ kn) →
      RcEndAt (allocs.set kn A) e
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

theorem rcDead_node (v : Int) (nx : Option (Nat × Int)) (an : Int) :
    rcDead ⟨(rcNodeBytes ⟨1, 1, 0⟩ v nx).toArray, an, 8, .Heap, true, ()⟩ =
      ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)).toArray,
        an, 8, .Heap, false, ()⟩ := by
  simp [rcDead, rcNodeBytes, u64Bytes_size, List.drop_append]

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

theorem RcUniqAt.cons_iff {allocs : List Allocation} {p : Option (Nat × Int)} {v : Int}
    {vs : List Int} {ids : List Nat} {e : Option RcShared} :
    RcUniqAt allocs p (v :: vs) ids e ↔ ∃ kn an ks nx, p = some (kn, an) ∧ ids = kn :: ks ∧
      allocs[kn]? = some ⟨(rcNodeBytes ⟨1, 1, 0⟩ v nx).toArray, an, 8, .Heap, true, ()⟩ ∧
      BoxAddr an 40 ∧ RcUniqAt allocs nx vs ks e := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [RcUniqAt]

theorem RcUniqAt.nil_iff {allocs : List Allocation} {p : Option (Nat × Int)} {ids : List Nat}
    {e : Option RcShared} :
    RcUniqAt allocs p [] ids e ↔ ids = [] ∧ p = e.map (fun e => (e.k, e.a)) := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [RcUniqAt]

/-- `chain_post_append` for the post of the last `Rc`'s drop. -/
theorem chain_post_append_set {pre : List Allocation} (L : List Allocation) {kn : Nat}
    (D : Allocation) {ks : List Nat} {e : Option RcShared} (hkn : kn < pre.length)
    (hks : ∀ k ∈ ks, k < pre.length) (he : ∀ e' ∈ e, e'.k < pre.length) :
    (rcDeadAll (rcEndPost (pre ++ L) e) ks).set kn D =
      (rcDeadAll (rcEndPost pre e) ks).set kn D ++ L := by
  rw [chain_post_append L hks he, List.set_append_left _ _ (by simpa using hkn)]

/-- A chain predicate on allocations with locals appended: peel the appends, then assumption. -/
syntax "rc_chain_at" : tactic

macro_rules
  | `(tactic| rc_chain_at) => `(tactic| first
      | assumption
      | (refine RcUniqAt.append _ ?_; rc_chain_at)
      | (refine RcEndAt.append _ ?_; rc_chain_at))

/-- The chain predicates on allocations pushed after the chain's (`minirust_call_side_ext`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| rc_chain_at)

/-- **`Rc::<RefCell<Node>>::drop_slow(&mut self)`**, the strong count of the node `kn` already `0`
(weak count `1`): the node's value is dropped, i.e. its `next` link, the uniquely owned prefix
`ks` up to the shared node `e` (`hrec`: the summary of `drop_in_place::<Option<Rc<…>>>` for it);
then the implicit `Weak`, whose drop deallocates the node. -/
theorem dropSlow_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropNode.Names) (hb : OptRcDropNode.Body prog ns) (hp : OptRcDropNode.Ptrs fp ns)
    (vs : List Int) (hrec : OptRcDropSpec o prog gp fp vp (OptRcDropNode.ptr_drop_in_place ns) vs)
    (ks : List Nat) (e : Option RcShared) (kn : Nat) (an : Int) (v : Int) (nx : Option (Nat × Int))
    (kx : Nat) (ax : Int) (kdx : AllocationKind) (dlx drx : List (AbstractByte BasicProvenance)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 0 1 → 0 < raddr → raddr < 18446744073709551616 →
      LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dlx ++ ptrBytes kn an ++ drx).toArray, ax, 8, kdx, true, ()⟩ →
      dlx.length % 8 = 0 → BoxAddr ax (dlx.length + 8 + drx.length) →
      pre[kn]? = some ⟨(rcNodeBytes ⟨0, 1, 0⟩ v nx).toArray, an, 8, .Heap, true, ()⟩ →
      BoxAddr an 40 →
      RcUniqAt pre nx vs ks e → RcEndAt pre e → ks.Nodup → kn ∉ ks → kx ∉ ks → r ∉ ks →
      (∀ e' ∈ e, e'.k ∉ ks ∧ e'.k ≠ kn) → (∀ e' ∈ e, e'.k ≠ kx ∧ e'.k ≠ r) →
      kx ≠ kn → kx ≠ r → kn ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((rcDeadAll (rcEndPost pre e) ks).set kn
            ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)).toArray,
              an, 8, .Heap, false, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dlx.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (OptRcDropNode.Rc_drop_slow ns) 6 k x0 x1 nb ub r raddr :: cf :: callers)
          out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hr hr' h0 h1 hX hdlx hax hN han
    hU hE hnd hkn hkx hkr he he' hxn hxr hnr
  subst hk
  have hW := hb.WeakDrop; have pW := hp.WeakDrop
  have := hW.ptr_drop_in_place; have := pW.ptr_drop_in_place
  revert hW pW
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hW pW
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hksl := RcUniqAt.lt hU
  have hel := RcEndAt.lt hE
  have hknl : kn < pre.length := (List.getElem?_eq_some_iff.mp hN).1
  -- the node, as the recursive call's option slot sees it: its first 32 bytes, then `next`
  have hN32 : pre[kn]? = some ⟨(((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v) ++
      optPtrBytes nx ++ []).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [hN]; simp [rcNodeBytes]
  have hl32 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length]
  simp only [rcNodeBytes] at hN
  minirust_facts
  simp only [callFrame1, soloMachine, ptrBytes] at ⊢
  minirust_steps_to_top [OptRcDropNode.ptr_drop_in_place]
  rw [show an + 16 + 8 + 8 = an + ↑((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v).length by
    rw [hl32]; omega]
  have hb32 : BoxAddr an (((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v).length + 8 +
      ([] : List (AbstractByte BasicProvenance)).length) := by
    rw [hl32]; exact han
  have hd32 : ((u64Bytes 0).toList ++ (u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v).length % 8 = 0 := by
    rw [hl32]
  minirust_call' (hrec ks nx e kn an .Heap _ []) entering 2
  simp only [soloMachine] at ⊢
  rw [chain_post_append _ hksl (fun e' h => hel e' h)]
  -- the node, unchanged by the recursive drop (which only reads its `next`)
  have hNp : (rcDeadAll (rcEndPost pre e) ks)[kn]? = some ⟨((u64Bytes 0).toList ++ (u64Bytes 1).toList ++
      (i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [getElem?_chain_post hkn (fun e' h => (he e' h).2), hN]; simp
  -- the `()` slot `r`, untouched by the drop (for the exit's slot write)
  have hRX : (rcDeadAll (rcEndPost pre e) ks)[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    rw [getElem?_chain_post hkr (fun e' h => (he' e' h).2)]; exact hR
  minirust_steps_to [WeakDrop.ptr_drop_in_place]
  minirust_call' (weakDropLast_summary o prog gp fp vp ns.WeakDrop OptRcDropNode.c0 16 24 40 hW pW kn an
    (i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx) _ _ _ _) entering 2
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
    (ns : OptRcDropNode.Names) (hb : OptRcDropNode.Body prog ns) (hp : OptRcDropNode.Ptrs fp ns)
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
      dn.length = 32 → BoxAddr an 40 → kx ≠ kn → 1 ≤ s → s + 1 < 18446744073709551616 →
      Reaches o (CallExitZ prog gp fp vp
          (pre.set kn ⟨((u64Bytes s).toList ++ dn).toArray, an, 8, kdn, true, ()⟩) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptRcDropNode.ptr_drop_in_place_38 ns) 2 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0' h0'' h1 h1' h1''
    hX hdl hax hN hdn han hxn hs hs'
  subst hk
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
  have hl1 : ((u64Bytes (s + 1)).toList ++ dn).length = 40 := by simp [u64Bytes, hdn]
  have ⟨hn0, hn1, hn2⟩ := han
  have ⟨ha0, ha1, ha2⟩ := hax
  have hl2 : ((u64Bytes s).toList ++ dn).length = 40 := by simp [u64Bytes, hdn]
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
  minirust_call (rcInner_summary o prog gp fp vp ns.RcInner OptRcDropNode.c0 16 24 40 hI pI kn an
      ((u64Bytes (s + 1)).toList ++ dn) kdn kx ax kd dl dr)
    entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RcDecStrong.RcInner_dec_strong]
  minirust_call (rcDecStrong_summary o prog gp fp vp ns.RcDecStrong OptRcDropNode.c0 16 24 40 hD pD kn an s dn kdn)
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
  minirust_call (rcInner_summary o prog gp fp vp ns.RcInner OptRcDropNode.c0 16 24 40 hI pI kn an
      ((u64Bytes s).toList ++ dn) kdn kx ax kd dl dr)
    entering 2
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_steps_to [RcStrong.RcInner_strong]
  minirust_call (rcStrong_summary o prog gp fp vp ns.RcStrong OptRcDropNode.c0 16 24 40 hS pS kn an s dn kdn)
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
abbrev rcNodeDead (v : Int) (nx : Option (Nat × Int)) (an : Int) : Allocation :=
  ⟨((u64Bytes 0).toList ++ (u64Bytes 0).toList ++ (i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)).toArray,
    an, 8, .Heap, false, ()⟩

/-- **`drop_in_place::<Rc<RefCell<Node>>>(p)`, the last `Rc` of the node `kn`** (strong and weak
count `1`): the strong count drops to `0`, so `drop_slow` drops the node's `next` (the uniquely
owned prefix `ks` up to `e`, by `hrec`) and deallocates the node. -/
theorem rcDropLast_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropNode.Names) (hb : OptRcDropNode.Body prog ns) (hp : OptRcDropNode.Ptrs fp ns)
    (vs : List Int) (hrec : OptRcDropSpec o prog gp fp vp (OptRcDropNode.ptr_drop_in_place ns) vs)
    (ks : List Nat) (e : Option RcShared) (kn : Nat) (an : Int) (v : Int) (nx : Option (Nat × Int)) :
    ∀ (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : List (AbstractByte BasicProvenance))
      (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ ptrBytes kn an ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
      pre[kn]? = some ⟨(rcNodeBytes ⟨1, 1, 0⟩ v nx).toArray, an, 8, .Heap, true, ()⟩ →
      BoxAddr an 40 →
      RcUniqAt pre nx vs ks e → RcEndAt pre e → ks.Nodup → kn ∉ ks → kx ∉ ks → kx ≠ kn →
      (∀ e' ∈ e, e'.k ∉ ks ∧ e'.k ≠ kn ∧ e'.k ≠ kx) →
      Reaches o (CallExitZ prog gp fp vp
          ((rcDeadAll (rcEndPost pre e) ks).set kn (rcNodeDead v nx an)) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptRcDropNode.ptr_drop_in_place_38 ns) 2 k x0 x1 nb ub :: cf :: callers)
          out c) := by
  intro kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax hN han
    hU hE hnd hkn hkx hxn he
  subst hk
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
  have hdn : ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx).length = 32 := by
    simp [u64Bytes_size, i64Bytes_length, optPtrBytes_length]
  have hN1 : pre[kn]? = some ⟨((u64Bytes ((0 : Nat) + 1 : Int)).toList ++
      ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [hN]; simp [rcNodeBytes]
  have hl40 : (rcNodeBytes ⟨1, 1, 0⟩ v nx).length = 40 := rcNodeBytes_length _ _ _
  minirust_facts
  simp only [dropFrame1, soloMachine, ptrBytes] at ⊢
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner OptRcDropNode.c0 16 24 40 hI pI kn an
      (rcNodeBytes ⟨1, 1, 0⟩ v nx) .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcDecStrong.RcInner_dec_strong] (rcDecStrong_summary o prog gp fp vp
      ns.RcDecStrong OptRcDropNode.c0 16 24 40 hD pD kn an 0 ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx)
      .Heap) entering 2
  -- the node at counts 0 and 1, and the chain facts for the allocations with it
  have hN0 : (pre.set kn ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++
      optPtrBytes nx)).toArray, an, 8, .Heap, true, ()⟩)[kn]? =
      some ⟨(rcNodeBytes ⟨0, 1, 0⟩ v nx).toArray, an, 8, .Heap, true, ()⟩ := by
    rw [List.getElem?_set_self hknl]; simp [rcNodeBytes]
  have hU0 := RcUniqAt.set_of_not_mem ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0 ++
      i64Bytes v ++ optPtrBytes nx)).toArray, an, 8, .Heap, true, ()⟩ hU hkn
  have hE0 := RcEndAt.set_ne ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0 ++
      i64Bytes v ++ optPtrBytes nx)).toArray, an, 8, .Heap, true, ()⟩ hE (fun e' h => (he e' h).2.1)
  minirust_call_at [RcInner.Rc_inner] (rcInner_summary o prog gp fp vp ns.RcInner OptRcDropNode.c0 16 24 40 hI pI kn an
      ((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx))
      .Heap kx ax kd dl dr) entering 2
  minirust_call_at [RcStrong.RcInner_strong] (rcStrong_summary o prog gp fp vp ns.RcStrong OptRcDropNode.c0 16 24 40 hS pS kn an 0
      ((u64Bytes 1).toList ++ i64Bytes 0 ++ i64Bytes v ++ optPtrBytes nx) .Heap) entering 2
  simp only [u64Bytes] at ⊢
  minirust_call_at [OptRcDropNode.Rc_drop_slow] (dropSlow_summary o prog gp fp vp ns hb' hp' vs hrec ks e kn an
    v nx kx ax kd dl dr) entering 2
  rw [chain_post_set_append _ _ _ hknl hksl (fun e' h => ⟨hel e' h, (he e' h).2.1⟩) hkn]
  minirust_run 24
  minirust_exit

theorem optRcDrop_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptRcDropNode.Names) (hb : OptRcDropNode.Body prog ns) (hp : OptRcDropNode.Ptrs fp ns) :
    ∀ vs, OptRcDropSpec o prog gp fp vp (OptRcDropNode.ptr_drop_in_place ns) vs := by
  have hb' := hb; have hp' := hp
  have hD := hb.ptr_drop_in_place_38; have pD := hp.ptr_drop_in_place_38
  revert hD pD
  cases hb; cases hp
  casesm* (∃ _, _), FnAt _ _ _
  simp only [FnIn, Map.get?] at *
  intro hD pD vs
  induction vs with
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
      minirust_call_at [OptRcDropNode.ptr_drop_in_place_38] (rcDropSharedC_summary o prog gp fp vp ns hb' hp'
        kn an sn dn kdn kx ax kd dl dr) entering 2
      minirust_run 24
      minirust_exit
  | cons v vs ih =>
    intro ids p e kx ax kd dl dr pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax
      hU hE hnd hkx he
    subst hk
    obtain ⟨kn, an, ks, nx, rfl, rfl, hN, han, hT⟩ := RcUniqAt.cons_iff.mp hU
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
    minirust_call_at [OptRcDropNode.ptr_drop_in_place_38] (rcDropLast_summary o prog gp fp vp ns hb' hp'
      vs ih ks e kn an v nx kx ax kd dl dr) entering 2
    rw [chain_post_append_set _ _ hknl hksl hel]
    minirust_run 24
    minirust_exit

end MiniRust.Library
