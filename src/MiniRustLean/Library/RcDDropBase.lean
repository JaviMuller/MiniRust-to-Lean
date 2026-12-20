import MiniRustLean.Library.RcDrop
import MiniRustLean.Library.RcWeakDropOwned

/-!
# The doubly linked `Option<Rc<RefCell<P>>>` chain: bundles, state, list lemmas

The definitions `Library/RcDDropN.lean` and `Library/RcDDropP.lean` share: the two bundles of
`drop_in_place::<Option<Rc<RefCell<P>>>>` for a payload `P` with a strong link `next:
Option<Rc<RefCell<P>>>` and a weak back link `prev: Option<Weak<RefCell<P>>>` (`OptDRcDropN`:
`next` declared and laid out first, `rust/rc.rs`'s `DNode`, `rust/rc3.rs`'s `ENode`, `FNode`;
`OptDRcDropP`: `prev` first, `rust/rc2.rs`'s `PNode`, `rust/rc3.rs`'s `QNode`, `RNode`), the
chain state (`DUniqAt`: a uniquely owned prefix whose nodes have weak count `2`, the last `1`;
the first node's `prev` the node `q`, `RcPrevAt`), and the post (`rcPrevPost`, with `rcEndPost`
and `rcDeadAll` of `Library/RcDrop.lean`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist

/-- The type of a node's `prev` link, `Option<Weak<RefCell<_>>>` (the same for every payload). -/
def optWeakTy : Ty :=
  Ty.Enum
    [(0, Variant.mk (Ty.Tuple [] { «end» := 8, align := 8, packed_align := none } none)
        [(0, { signed := Signedness.Unsigned, size := 8 }, 0)]),
     (1, Variant.mk
        (Ty.Tuple
          [(0, Ty.Tuple
              [(0, Ty.Tuple [(0, Ty.Ptr (PtrType.Raw PointerMetaKind.None))]
                  { «end» := 8, align := 8, packed_align := none } none),
               (8, Ty.Tuple [] { «end» := 0, align := 1, packed_align := none } none)]
              { «end» := 8, align := 8, packed_align := none } none)]
          { «end» := 8, align := 8, packed_align := none } none)
        [])]
    { signed := Signedness.Signed, size := 8 }
    (Discriminator.Branch 0 { signed := Signedness.Unsigned, size := 8 } (Discriminator.Known 1)
      [((0, 1), Discriminator.Known 0)])
    8 8

minirust_generic_library OptDRcDropN from "rust/rc.json" fn 11
  also 16 in "rust/rc3.json", 15 in "rust/rc3.json"
  uses RcInner, RcStrong, RcDecStrong, WeakDrop, OptWeakDrop

minirust_generic_library OptDRcDropP from "rust/rc2.json" fn 13
  also 14 in "rust/rc3.json", 13 in "rust/rc3.json"
  uses RcInner, RcStrong, RcDecStrong, WeakDrop, OptWeakDrop

abbrev DBytes := List (AbstractByte BasicProvenance)

/-- A node's payload bytes: `pl`, the first link, `pm`, the second link, `pr`; the first link is
`next` if `nf`, else `prev`. Right-nested, as the executor writes byte lists. -/
def dPay (nf : Bool) (pl : DBytes) (nx : Option (Nat × Int)) (pm : DBytes) (pv : Option (Nat × Int))
    (pr : DBytes) : DBytes :=
  match nf with
  | true => pl ++ (optPtrBytes nx ++ (pm ++ (optPtrBytes pv ++ pr)))
  | false => pl ++ (optPtrBytes pv ++ (pm ++ (optPtrBytes nx ++ pr)))

@[simp] theorem dPay_true (pl : DBytes) (nx : Option (Nat × Int)) (pm : DBytes)
    (pv : Option (Nat × Int)) (pr : DBytes) :
    dPay true pl nx pm pv pr = pl ++ (optPtrBytes nx ++ (pm ++ (optPtrBytes pv ++ pr))) := rfl

@[simp] theorem dPay_false (pl : DBytes) (nx : Option (Nat × Int)) (pm : DBytes)
    (pv : Option (Nat × Int)) (pr : DBytes) :
    dPay false pl nx pm pv pr = pl ++ (optPtrBytes pv ++ (pm ++ (optPtrBytes nx ++ pr))) := rfl

theorem dPay_length (nf : Bool) (pl : DBytes) (nx : Option (Nat × Int)) (pm : DBytes)
    (pv : Option (Nat × Int)) (pr : DBytes) :
    (dPay nf pl nx pm pv pr).length = pl.length + 8 + pm.length + 8 + pr.length := by
  cases nf <;> simp [dPay, optPtrBytes_length] <;> omega

/-- The weak count of a chain node minus one: `1` if a later node of the prefix points back to
it (`ds`, the nodes after it), else `0`. -/
def dWk {α : Type} : List α → Nat
  | [] => 0
  | _ :: _ => 1

/-- The node `q` the first node's `prev` points to (outside the chain): strong count `s`, weak
count `w + 1`, its bytes after the counts `dn`. -/
structure RcPrev where
  k : Nat
  a : Int
  s : Nat
  w : Nat
  dn : DBytes
  kd : AllocationKind

def RcPrevAt (sI : Nat) (allocs : List Allocation) : Option RcPrev → Prop
  | none => True
  | some q => allocs[q.k]? = some ⟨((u64Bytes q.s).toList ++ (u64Bytes (q.w + 1)).toList ++ q.dn).toArray,
        q.a, 8, q.kd, true, ()⟩ ∧
      q.dn.length + 16 = sI ∧ BoxAddr q.a sI ∧ q.s < 18446744073709551616 ∧ q.w + 1 < 18446744073709551616

/-- `q` after the drop of a nonempty prefix: the first node's `prev` dropped, one weak count less. -/
def rcPrevPost (allocs : List Allocation) : Option RcPrev → List Nat → List Allocation
  | some q, _ :: _ => allocs.set q.k ⟨((u64Bytes q.s).toList ++ (u64Bytes q.w).toList ++ q.dn).toArray,
      q.a, 8, q.kd, true, ()⟩
  | _, _ => allocs

/-- The uniquely owned prefix `ids` of a doubly linked chain from the link `p` up to `e`: each
node strong count `1`, weak count `2` (`1` for the last: no later node points back to it), its
`prev` the node before it (the first one's `pv`), its `next` the next node. -/
def DUniqAt (nf : Bool) (o1 o2 sI : Nat) (allocs : List Allocation) :
    Option (Nat × Int) → Option (Nat × Int) → List (DBytes × DBytes × DBytes) → List Nat →
      Option RcShared → Prop
  | _, p, [], [], e => p = e.map (fun e => (e.k, e.a))
  | pv, some (k, a), (pl, pm, pr) :: ds, k' :: ks, e => k' = k ∧ ∃ nx,
      allocs[k]? = some ⟨((u64Bytes 1).toList ++ ((u64Bytes (dWk ds + 1)).toList ++
        (i64Bytes 0 ++ dPay nf pl nx pm pv pr))).toArray, a, 8, .Heap, true, ()⟩ ∧
      pl.length = o1 ∧ o1 + 8 + pm.length = o2 ∧ 24 + o2 + 8 + pr.length = sI ∧ BoxAddr a sI ∧
      DUniqAt nf o1 o2 sI allocs (some (k, a)) nx ds ks e
  | _, _, _, _, _ => False

/-- The layout facts: `next` is field `fiN` of the payload at offset `oN`, `prev` field `fiP` at
`oP`; the sizes of `T`, `RefCell<T>`, `RcInner<RefCell<T>>`. -/
structure DChainLayout (pt : List (Nat × Ty)) (fiN fiP : Int) (sT sR sI oN oP : Nat) : Prop where
  fiN0 : 0 ≤ fiN
  fiNl : fiN < pt.length
  fN : pt[fiN.toNat]! = (oN, optRcTy)
  fiP0 : 0 ≤ fiP
  fiPl : fiP < pt.length
  fP : pt[fiP.toNat]! = (oP, optWeakTy)
  oN8 : oN % 8 = 0
  oP8 : oP % 8 = 0
  oNT : oN + 8 ≤ sT
  oPT : oP + 8 ≤ sT
  hR : sT + 8 = sR
  hI : sR + 16 = sI
  I24 : 24 ≤ sI
  I8 : sI % 8 = 0
  I62 : sI < 4611686018427387904

/-- What the drop of a link `p` (at offset `dl.length` of allocation `kx`) does: the prefix
`ids` dead, `q` one weak count less (if `ids` is not empty), `e` one strong count less. -/
def OptDRcDropSpec (nf : Bool) (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (f : Function) (o1 o2 sI : Nat) (ds : List (DBytes × DBytes × DBytes)) : Prop :=
  ∀ (ids : List Nat) (p : Option (Nat × Int)) (q : Option RcPrev) (e : Option RcShared)
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : DBytes)
    (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
    (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
    pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
    pre[kx]? = some ⟨(dl ++ optPtrBytes p ++ dr).toArray, ax, 8, kd, true, ()⟩ →
    dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) →
    DUniqAt nf o1 o2 sI pre (q.map (fun q => (q.k, q.a))) p ds ids e → RcEndAt sI pre e →
    RcPrevAt sI pre q → (ids ≠ [] → ∀ q' ∈ q, 1 ≤ q'.w) → ids.Nodup → kx ∉ ids →
    (∀ e' ∈ e, e'.k ∉ ids ∧ e'.k ≠ kx) → (∀ q' ∈ q, q'.k ∉ ids ∧ ∀ e' ∈ e, e'.k ≠ q'.k) →
    Reaches o (CallExitZ prog gp fp vp (rcDeadAll (rcEndPost (rcPrevPost pre q ids) e) ids) cf callers nb out)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp
        (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                 ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
        acc (dropFrame1 f 3 k x0 x1 nb ub :: cf :: callers) out c)

/-! ## The chain facts along the allocations' changes -/

theorem DUniqAt.append {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation} (L : List Allocation) :
    ∀ {pv p : Option (Nat × Int)} {ds : List (DBytes × DBytes × DBytes)} {ids : List Nat}
      {e : Option RcShared},
      DUniqAt nf o1 o2 sI allocs pv p ds ids e → DUniqAt nf o1 o2 sI (allocs ++ L) pv p ds ids e
  | _, _, [], [], _, h => h
  | _, some _, (_, _, _) :: _, _ :: _, _, ⟨hk, nx, hn, h1, h2, h3, ha, hr⟩ =>
    ⟨hk, nx, getElem?_append_of_some hn, h1, h2, h3, ha, DUniqAt.append L hr⟩
  | _, none, _ :: _, _, _, h => h.elim
  | _, _, [], _ :: _, _, h => h.elim
  | _, some _, _ :: _, [], _, h => h.elim

theorem DUniqAt.lt {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation} :
    ∀ {pv p : Option (Nat × Int)} {ds : List (DBytes × DBytes × DBytes)} {ids : List Nat}
      {e : Option RcShared},
      DUniqAt nf o1 o2 sI allocs pv p ds ids e → ∀ k ∈ ids, k < allocs.length
  | _, _, [], [], _, _ => by simp
  | _, some (k, a), (_, _, _) :: ds, k' :: ks, e, ⟨hk, nx, hn, _, _, _, _, hr⟩ => by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · subst hk; exact (List.getElem?_eq_some_iff.mp hn).1
    · exact DUniqAt.lt hr j hj
  | _, none, _ :: _, _, _, h => h.elim
  | _, _, [], _ :: _, _, h => h.elim
  | _, some _, _ :: _, [], _, h => h.elim

theorem DUniqAt.length_eq {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation} :
    ∀ {pv p : Option (Nat × Int)} {ds : List (DBytes × DBytes × DBytes)} {ids : List Nat}
      {e : Option RcShared},
      DUniqAt nf o1 o2 sI allocs pv p ds ids e → ids.length = ds.length
  | _, _, [], [], _, _ => rfl
  | _, some _, (_, _, _) :: _, _ :: _, _, ⟨_, _, _, _, _, _, _, hr⟩ => by
    simp [DUniqAt.length_eq hr]
  | _, none, _ :: _, _, _, h => h.elim
  | _, _, [], _ :: _, _, h => h.elim
  | _, some _, _ :: _, [], _, h => h.elim

theorem DUniqAt.set_of_not_mem {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation} {kn : Nat}
    (A : Allocation) :
    ∀ {pv p : Option (Nat × Int)} {ds : List (DBytes × DBytes × DBytes)} {ids : List Nat}
      {e : Option RcShared},
      DUniqAt nf o1 o2 sI allocs pv p ds ids e → kn ∉ ids →
        DUniqAt nf o1 o2 sI (allocs.set kn A) pv p ds ids e
  | _, _, [], [], _, h, _ => h
  | _, some (k, a), (_, _, _) :: ds, k' :: ks, e, ⟨hk, nx, hn, h1, h2, h3, ha, hr⟩, hm => by
    simp only [List.mem_cons, not_or] at hm
    subst hk
    exact ⟨rfl, nx, by rw [List.getElem?_set_ne hm.1]; exact hn, h1, h2, h3, ha,
      DUniqAt.set_of_not_mem A hr hm.2⟩
  | _, none, _ :: _, _, _, h, _ => h.elim
  | _, _, [], _ :: _, _, h, _ => h.elim
  | _, some _, _ :: _, [], _, h, _ => h.elim

theorem DUniqAt.cons_iff {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation}
    {pv p : Option (Nat × Int)} {pl pm pr : DBytes} {ds : List (DBytes × DBytes × DBytes)}
    {ids : List Nat} {e : Option RcShared} :
    DUniqAt nf o1 o2 sI allocs pv p ((pl, pm, pr) :: ds) ids e ↔ ∃ kn an ks nx,
      p = some (kn, an) ∧ ids = kn :: ks ∧
      allocs[kn]? = some ⟨((u64Bytes 1).toList ++ ((u64Bytes (dWk ds + 1)).toList ++
        (i64Bytes 0 ++ dPay nf pl nx pm pv pr))).toArray, an, 8, .Heap, true, ()⟩ ∧
      pl.length = o1 ∧ o1 + 8 + pm.length = o2 ∧ 24 + o2 + 8 + pr.length = sI ∧ BoxAddr an sI ∧
      DUniqAt nf o1 o2 sI allocs (some (kn, an)) nx ds ks e := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [DUniqAt]

theorem DUniqAt.nil_iff {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation}
    {pv p : Option (Nat × Int)} {ids : List Nat} {e : Option RcShared} :
    DUniqAt nf o1 o2 sI allocs pv p [] ids e ↔ ids = [] ∧ p = e.map (fun e => (e.k, e.a)) := by
  rcases p with _ | ⟨kn, an⟩ <;> cases ids <;> simp [DUniqAt]

theorem RcPrevAt.append {sI : Nat} {allocs : List Allocation} (L : List Allocation) :
    ∀ {q : Option RcPrev}, RcPrevAt sI allocs q → RcPrevAt sI (allocs ++ L) q
  | none, h => h
  | some _, ⟨h1, h2⟩ => ⟨getElem?_append_of_some h1, h2⟩

theorem RcPrevAt.lt {sI : Nat} {allocs : List Allocation} :
    ∀ {q : Option RcPrev}, RcPrevAt sI allocs q → ∀ q' ∈ q, q'.k < allocs.length
  | none, _ => by simp
  | some _, ⟨h1, _⟩ => by
    intro q' hq; simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
    exact (List.getElem?_eq_some_iff.mp h1).1

theorem RcPrevAt.set_ne {sI : Nat} {allocs : List Allocation} {kn : Nat} (A : Allocation) :
    ∀ {q : Option RcPrev}, RcPrevAt sI allocs q → (∀ q' ∈ q, q'.k ≠ kn) →
      RcPrevAt sI (allocs.set kn A) q
  | none, h, _ => h
  | some q, ⟨h1, h2⟩, hn => ⟨by rw [List.getElem?_set_ne (Ne.symm (hn q rfl))]; exact h1, h2⟩

@[simp, minirust_simps, minirust_length] theorem length_rcPrevPost (allocs : List Allocation)
    (q : Option RcPrev) (ids : List Nat) : (rcPrevPost allocs q ids).length = allocs.length := by
  rcases q with _ | q <;> cases ids <;> simp [rcPrevPost]

theorem rcPrevPost_append {l₁ : List Allocation} (l₂ : List Allocation) {q : Option RcPrev}
    {ids : List Nat} (h : ∀ q' ∈ q, q'.k < l₁.length) :
    rcPrevPost (l₁ ++ l₂) q ids = rcPrevPost l₁ q ids ++ l₂ := by
  rcases q with _ | q <;> cases ids <;> simp only [rcPrevPost]
  exact List.set_append_left _ _ (h q rfl)

theorem getElem?_rcPrevPost_of_ne {allocs : List Allocation} {q : Option RcPrev} {ids : List Nat}
    {i : Nat} (h : ∀ q' ∈ q, q'.k ≠ i) : (rcPrevPost allocs q ids)[i]? = allocs[i]? := by
  rcases q with _ | q <;> cases ids <;> simp only [rcPrevPost]
  exact List.getElem?_set_ne (h q rfl)

theorem rcPrevPost_set_comm (allocs : List Allocation) {kn : Nat} (A : Allocation)
    {q : Option RcPrev} {ids : List Nat} (hn : ∀ q' ∈ q, q'.k ≠ kn) :
    rcPrevPost (allocs.set kn A) q ids = (rcPrevPost allocs q ids).set kn A := by
  rcases q with _ | q <;> cases ids <;> simp only [rcPrevPost]
  exact List.set_comm _ _ (Ne.symm (hn q rfl))

theorem rcPrevPost_cons (allocs : List Allocation) (q : Option RcPrev) (k : Nat) (ks : List Nat) :
    rcPrevPost allocs q (k :: ks) = rcPrevPost allocs q [k] := by
  rcases q with _ | q <;> rfl

/-- The node `kn` as the `q` of the rest of its chain (`ds`, `ks`), its strong count `0`: after
the rest's drop, its weak count is `1` whether the rest is empty or not. -/
theorem rcPrevPost_self {allocs : List Allocation} {kn : Nat} {an : Int} {dn : DBytes}
    {kd : AllocationKind} {α : Type} {ds : List α} {ks : List Nat} (hl : ks.length = ds.length)
    (h : allocs[kn]? = some ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ (u64Bytes ((dWk ds : Nat) + 1)).toList ++ dn).toArray,
      an, 8, kd, true, ()⟩) :
    rcPrevPost allocs (some ⟨kn, an, 0, dWk ds, dn, kd⟩) ks =
      allocs.set kn ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ (u64Bytes 1).toList ++ dn).toArray, an, 8, kd, true, ()⟩ := by
  cases ds with
  | nil =>
    cases ks with
    | nil =>
      simp only [rcPrevPost]
      have hk := (List.getElem?_eq_some_iff.mp h).1
      apply List.ext_getElem?; intro i
      rw [List.getElem?_set]
      by_cases hi : kn = i
      · subst hi; simp only [hk, ite_true]; rw [h]; simp [dWk]
      · simp [hi]
    | cons _ _ => simp at hl
  | cons _ _ =>
    cases ks with
    | nil => simp at hl
    | cons _ _ => simp [rcPrevPost, dWk]

/-- `rcPrevPost` of other allocations than the chain's and `e`'s commutes with their posts. -/
theorem rcPrevPost_chain_comm (pre : List Allocation) (q : Option RcPrev) (ids ks : List Nat)
    (e : Option RcShared) (h : ∀ q' ∈ q, q'.k ∉ ks ∧ ∀ e' ∈ e, e'.k ≠ q'.k) :
    rcDeadAll (rcEndPost (rcPrevPost pre q ids) e) ks = rcPrevPost (rcDeadAll (rcEndPost pre e) ks) q ids := by
  rcases q with _ | q <;> cases ids <;> simp only [rcPrevPost]
  rw [rcEndPost_set_comm _ _ (fun e' h' => (h q rfl).2 e' h'), rcDeadAll_set_comm _ _ (h q rfl).1]

/-- The post of the drop of a nonempty prefix `kn :: ks`, as its first node's drop leaves it:
the rest's post, then `q`'s, then the node `kn` dead. -/
theorem dpost_cons {pre : List Allocation} {q : Option RcPrev} {e : Option RcShared} {kn : Nat}
    {ks : List Nat} {A : Allocation} (hA : pre[kn]? = some A) (hkn : kn ∉ ks)
    (he : ∀ e' ∈ e, e'.k ≠ kn) (hq : ∀ q' ∈ q, q'.k ≠ kn ∧ q'.k ∉ ks ∧ ∀ e' ∈ e, e'.k ≠ q'.k) :
    rcDeadAll (rcEndPost (rcPrevPost pre q (kn :: ks)) e) (kn :: ks) =
      (rcPrevPost (rcDeadAll (rcEndPost pre e) ks) q [kn]).set kn (rcDead A) := by
  rw [rcPrevPost_chain_comm _ _ _ _ _ (fun q' h' => ⟨by
        simp only [List.mem_cons, not_or]; exact ⟨(hq q' h').1, (hq q' h').2.1⟩, (hq q' h').2.2⟩),
    rcDeadAll_cons_of_getElem? (by rw [getElem?_rcEndPost_of_ne he]; exact hA) hkn,
    rcPrevPost_set_comm _ _ (fun q' h' => (hq q' h').1), rcPrevPost_cons]

/-- The post of the recursive drop of a node's `next` (the rest `ks` of the chain, `q` the node
`kn` itself, strong count `0`), with the junk `L` of the calls after the allocations moved out. -/
theorem dchain_rec_post {P : List Allocation} (L : List Allocation) {kn : Nat} {an : Int}
    {dn : DBytes} {α : Type} {ds : List α} {ks : List Nat} {e : Option RcShared}
    (hl : ks.length = ds.length)
    (h : P[kn]? = some ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes ((dWk ds : Nat) + 1 : Int)).toList ++ dn)).toArray,
      an, 8, .Heap, true, ()⟩)
    (hkn : kn ∉ ks) (hks : ∀ k ∈ ks, k < P.length) (he : ∀ e' ∈ e, e'.k < P.length ∧ e'.k ≠ kn) :
    rcDeadAll (rcEndPost (rcPrevPost (P ++ L) (some ⟨kn, an, 0, dWk ds, dn, .Heap⟩) ks) e) ks =
      (rcDeadAll (rcEndPost P e) ks).set kn
        ⟨((u64Bytes ((0 : Nat) : Int)).toList ++ ((u64Bytes 1).toList ++ dn)).toArray, an, 8, .Heap, true, ()⟩ ++ L := by
  have hknl : kn < P.length := (List.getElem?_eq_some_iff.mp h).1
  rw [rcPrevPost_append L (by intro q' hq; simp only [Option.mem_def, Option.some.injEq] at hq; subst hq; exact hknl)]
  rw [rcPrevPost_self (kd := .Heap) hl (by rw [h]; simp)]
  rw [chain_post_append L (by simpa using hks) (by simpa using fun e' h' => (he e' h').1),
    rcEndPost_set_comm _ _ (fun e' h' => (he e' h').2), rcDeadAll_set_comm _ _ hkn]
  simp

/-- The post of a node's last `Rc` drop (`drop_slow`'s post, after the node's strong count
`N0`), with the junk `L` of the calls moved out. -/
theorem dchain_post_set_append {pre : List Allocation} (L : List Allocation) {kn : Nat}
    (N0 D : Allocation) {ks : List Nat} {e : Option RcShared} {q : Option RcPrev}
    (hkn : kn < pre.length) (hks : ∀ k ∈ ks, k < pre.length)
    (he : ∀ e' ∈ e, e'.k < pre.length ∧ e'.k ≠ kn) (hql : ∀ q' ∈ q, q'.k < pre.length ∧ q'.k ≠ kn)
    (hm : kn ∉ ks) :
    (rcPrevPost (rcDeadAll (rcEndPost (pre.set kn N0 ++ L) e) ks) q [kn]).set kn D =
      (rcPrevPost (rcDeadAll (rcEndPost pre e) ks) q [kn]).set kn D ++ L := by
  rw [chain_post_append L (by simpa using hks) (by simpa using fun e' h => (he e' h).1),
    rcEndPost_set_comm _ _ (fun e' h => (he e' h).2), rcDeadAll_set_comm _ _ hm,
    rcPrevPost_append L (by simpa using fun q' h => (hql q' h).1),
    rcPrevPost_set_comm _ _ (fun q' h => (hql q' h).2),
    List.set_append_left _ _ (by simpa using hkn), List.set_set]

@[simp] theorem rcPrevPost_nil (allocs : List Allocation) (q : Option RcPrev) :
    rcPrevPost allocs q [] = allocs := by
  rcases q with _ | q <;> rfl

theorem rcDead_dnode (w : Int) (P : DBytes) (an : Int) :
    rcDead ⟨((u64Bytes 1).toList ++ ((u64Bytes w).toList ++ (i64Bytes 0 ++ P))).toArray, an, 8, .Heap, true, ()⟩ =
      ⟨((u64Bytes 0).toList ++ ((u64Bytes 0).toList ++ (i64Bytes 0 ++ P))).toArray, an, 8, .Heap, false, ()⟩ := by
  simp [rcDead, u64Bytes_size, List.drop_append]

theorem dchain_post_append_set {pre : List Allocation} (L : List Allocation) {kn : Nat}
    (D : Allocation) {ks : List Nat} {e : Option RcShared} {q : Option RcPrev} (hkn : kn < pre.length)
    (hks : ∀ k ∈ ks, k < pre.length) (he : ∀ e' ∈ e, e'.k < pre.length)
    (hql : ∀ q' ∈ q, q'.k < pre.length) :
    (rcPrevPost (rcDeadAll (rcEndPost (pre ++ L) e) ks) q [kn]).set kn D =
      (rcPrevPost (rcDeadAll (rcEndPost pre e) ks) q [kn]).set kn D ++ L := by
  rw [chain_post_append L hks he, rcPrevPost_append L (by simpa using hql),
    List.set_append_left _ _ (by simpa using hkn)]

theorem RcPrevAt.chain_post {sI : Nat} {pre : List Allocation} {q : Option RcPrev} {ks : List Nat}
    {e : Option RcShared} (h : RcPrevAt sI pre q) (hq : ∀ q' ∈ q, q'.k ∉ ks ∧ ∀ e' ∈ e, e'.k ≠ q'.k) :
    RcPrevAt sI (rcDeadAll (rcEndPost pre e) ks) q := by
  rcases q with _ | q
  · trivial
  · obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [getElem?_chain_post (hq q rfl).1 (hq q rfl).2]; exact h1, h2⟩

theorem DUniqAt.rcPrevPost {nf : Bool} {o1 o2 sI : Nat} {allocs : List Allocation} {q : Option RcPrev}
    {ids' : List Nat} {pv p : Option (Nat × Int)} {ds : List (DBytes × DBytes × DBytes)} {ids : List Nat}
    {e : Option RcShared} (h : DUniqAt nf o1 o2 sI allocs pv p ds ids e) (hq : ∀ q' ∈ q, q'.k ∉ ids) :
    DUniqAt nf o1 o2 sI (rcPrevPost allocs q ids') pv p ds ids e := by
  rcases q with _ | q <;> cases ids' <;>
    first | exact h | exact DUniqAt.set_of_not_mem _ h (hq q rfl)

theorem RcEndAt.rcPrevPost {sI : Nat} {allocs : List Allocation} {q : Option RcPrev} {ids' : List Nat}
    {e : Option RcShared} (h : RcEndAt sI allocs e) (hq : ∀ q' ∈ q, ∀ e' ∈ e, e'.k ≠ q'.k) :
    RcEndAt sI (rcPrevPost allocs q ids') e := by
  rcases q with _ | q <;> cases ids' <;>
    first | exact h | exact RcEndAt.set_ne _ h (fun e' h' => hq q rfl e' h')

/-- **`drop_in_place::<Option<Weak<RefCell<T>>>>(p)` of a node's `prev`** (at offset `dl.length` of
allocation `kx`), pointing to `q` or null: `q` loses one weak count (`rcPrevPost`, for the node
`kn` being dropped). -/
theorem optWeakDropQ_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : OptWeakDrop.Names) (pt : List (Nat × Ty)) (sT sR sI : Nat)
    (hb : OptWeakDrop.Body prog ns pt sT sR sI) (hp : OptWeakDrop.Ptrs fp ns)
    (q : Option RcPrev) (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : DBytes) (kn : Nat) :
    ∀ (pre : List Allocation) (k : Nat) (x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes (q.map (fun q => (q.k, q.a))) ++ dr).toArray, ax, 8, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → RcPrevAt sI pre q →
      (∀ q' ∈ q, 1 ≤ q'.w ∧ kx ≠ q'.k) →
      sR + 16 = sI → 24 ≤ sI → sI % 8 = 0 → sI < 4611686018427387904 →
      Reaches o (CallExitZ prog gp fp vp (rcPrevPost pre q [kn]) cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (dropFrame1 (OptWeakDrop.ptr_drop_in_place ns pt sT sR sI) 3 k x0 x1 nb ub :: cf :: callers) out c) := by
  intro pre k x0 x1 acc cf callers nb ub c out hk h0 h1 hX hdl hax hQ hqw hszR hsz hsz8 hsz2
  rcases q with _ | ⟨kq, aq, sq, wq, dq, kdq⟩
  · exact optWeakDropNone_summary o prog gp fp vp ns pt sT sR sI hb hp kx ax kd dl dr pre k x0 x1 acc cf
      callers nb ub c out hk h0 h1 hX hdl hax
  · obtain ⟨w', rfl⟩ : ∃ w', wq = w' + 1 := ⟨wq - 1, by have := (hqw _ rfl).1; simp at this; omega⟩
    obtain ⟨hQb, hQl, hQa, hQs, hQw2⟩ := hQ
    dsimp only at hQb hQl hQa hQs hQw2
    have hP := optWeakDropSome_summary o prog gp fp vp ns pt sT sR sI hb hp kq aq sq w' dq kdq kx ax kd dl dr
      pre k x0 x1 acc cf callers nb ub c out hk h0 h1 (by simpa [optPtrBytes] using hX) hdl hax (hqw _ rfl).2
      (by rw [hQb, show ((w' + 1 : Nat) : Int) + 1 = (w' : Int) + 2 by omega]) hQl hszR hsz hsz8 hsz2 hQa
      (by omega) (by omega)
    simp only [rcPrevPost]
    rw [show ((w' + 1 : Nat) : Int) = (w' : Int) + 1 by omega]
    exact hP

syntax "rc_dchain_at" : tactic
macro_rules
  | `(tactic| rc_dchain_at) => `(tactic| first
      | assumption
      | (refine DUniqAt.append _ ?_; rc_dchain_at)
      | (refine RcPrevAt.append _ ?_; rc_dchain_at)
      | (refine RcEndAt.append _ ?_; rc_dchain_at))
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| rc_dchain_at)

end MiniRust.Library
