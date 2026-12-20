import MiniRustLean.Proof.Layout

/-!
# Layouts over shared chains (plan C5)

The layouts whose nodes are `Rc<RefCell<n>>`, `struct n { val, next: Option<Rc<RefCell<n>>>,
prev?: Option<Weak<RefCell<n>>> }`, and whose nodes a single path does not own: a `chain`
(`shared`, circular or not), `header` (`head`, `tail`, `len`), `sentinel`, `ring`, `cursor`, and
the parameters that point into another one's chain (`joins`, `nodeAt`). VerificationGym's
adapter places these nodes directly, as `std` lays them out (`RcInner { strong, weak, value:
RefCell { borrow, value } }`, rustc's offsets), with the counts Rust keeps: a node's strong count
is the number of `Rc`s to it, its weak count one more than the number of `Weak`s to it, its
borrow flag `0`.

The chain's nodes are explicit, a list `ns` of (allocation, address) in order, so that a proof
over a chain of unknown length works by induction on it and so that two parameters (a list and
a node of it, two halves of one chain), or a list and a cursor's position, name the same nodes:

* `RcNode`: one node: its header (`RcState`), payload, `next` and `prev`;
* `Seg`: a segment, by recursion on the nodes, with `Seg.append` (split and join at any node),
  `Seg.get` (the node at position `i`, the segment around it), frame lemmas (`Seg.local_`,
  `Seg.congr_st`);
* `RcChainAt`: a whole chain: distinct nodes, the last one's `next` none or (circular) the first,
  and the counts (`Counted`) of its own links and of the handles held outside it; the counting
  lemmas `count_linkTargets_none`, `count_linkTargets_circ`, `count_prevTargets`;
* one predicate per layout with the nodes explicit (`RcChainL`, `RcHeaderL`, `RcSentinelL`,
  `RcRingL`, `RcCursorL`; `at_`: the positions of handles held elsewhere), its `Rep` (`∃ ns`),
  and the predicates of two parameters over one chain (`RcNodeAt`, `RcJoins`);
* their frame property (`GoodL`, `Rep.Good`).
-/

namespace MiniRust

/-- The state of an `Rc<RefCell<_>>` node's header: the strong and weak counts of `RcInner`
(the weak count includes the one all strong references share) and the `RefCell`'s borrow flag
(`0` not borrowed, `n > 0` shared borrows, `-1` borrowed mutably). -/
structure RcState where
  strong : Nat
  weak : Nat
  flag : Int

/-- A node type of shared chains, `Rc<RefCell<n>>` with `struct n { val, next, prev? }`, by
rustc's offsets inside the `RcInner` allocation (strong count at 0, weak at 8, borrow flag at
16): its size, the payload's offset and size, the `next` link's offset, the `prev` (`Weak`)
link's offset if the node has one. -/
structure RcCfg where
  size : Nat
  valOff : Nat
  esize : Nat
  nextOff : Nat
  prevOff : Option Nat

/-- The bytes of an `RcInner<RefCell<T>>`: the strong and weak counts, the borrow flag, the
payload's bytes `pl`. -/
def rcBytes (s : RcState) (pl : List (AbstractByte BasicProvenance)) :
    List (AbstractByte BasicProvenance) :=
  (u64Bytes s.strong).toList ++ ((u64Bytes s.weak).toList ++ (i64Bytes s.flag ++ pl))

@[minirust_simps, minirust_length] theorem rcBytes_length (s : RcState) (pl : List (AbstractByte BasicProvenance)) :
    (rcBytes s pl).length = pl.length + 24 := by
  simp [rcBytes, u64Bytes_size, i64Bytes_length]; omega

/-- The 40 bytes of an `RcInner<RefCell<Node>>` node of `rc.rs` (`Node { val: i64, next:
Option<Rc<RefCell<Node>>> }`), as `Rc::new` writes them: the strong and weak counts, the borrow
flag, the value, the `next` link. -/
def rcNodeBytes (s : RcState) (v : Int) (nx : Option (Nat × Int)) :
    List (AbstractByte BasicProvenance) :=
  (u64Bytes s.strong).toList ++ (u64Bytes s.weak).toList ++ i64Bytes s.flag ++ i64Bytes v ++
    optPtrBytes nx

@[minirust_simps, minirust_length] theorem rcNodeBytes_length (s : RcState) (v : Int) (nx : Option (Nat × Int)) :
    (rcNodeBytes s v nx).length = 40 := by
  simp [rcNodeBytes, u64Bytes_size, i64Bytes_length, optPtrBytes_length]

theorem rcNodeBytes_eq (s : RcState) (v : Int) (nx : Option (Nat × Int)) :
    rcNodeBytes s v nx = rcBytes s (i64Bytes v ++ optPtrBytes nx) := by
  simp only [rcNodeBytes, rcBytes, List.append_assoc]

/-- A non-negative `i64` below `2^63` (a borrow flag, a count) has the bytes of the same `u64`. -/
theorem i64Bytes_of_nonneg {v : Int} (h0 : 0 ≤ v) (h1 : v < 18446744073709551616) :
    i64Bytes v = (u64Bytes v).toList := by
  simp only [i64Bytes, i64LE, u64Bytes, Int.emod_eq_of_lt h0 h1, List.map_cons, List.map_nil]

/-- The 8 bytes at offset `o` of `d`. -/
def at8 (d : Bytes) (o : Nat) : Bytes := (d.drop o).take 8

/-- **One node** of a shared chain: allocation `k` at `addr`, a live heap allocation of the node
type's size aligned to 8, whose header is `s`, whose payload represents `x` (footprint `ids`),
whose `next` link is `nx` and whose `prev` link (if the type has one) is `pv`. -/
def RcNode {α : Type} (c : RcCfg) (r : Rep α) (allocs : List Allocation) (k : Nat) (addr : Int)
    (s : RcState) (x : α) (nx pv : Option (Nat × Int)) (ids : List Nat) : Prop :=
  ∃ d : Bytes, allocs[k]? = some ⟨d.toArray, addr, 8, .Heap, true, ()⟩ ∧ BoxAddr addr c.size ∧
    d.length = c.size ∧ at8 d 0 = (u64Bytes s.strong).toList ∧
    at8 d 8 = (u64Bytes s.weak).toList ∧ at8 d 16 = i64Bytes s.flag ∧
    r allocs x ids ((d.drop c.valOff).take c.esize) ∧ at8 d c.nextOff = optPtrBytes nx ∧
    (∀ o, c.prevOff = some o → at8 d o = optPtrBytes pv)

/-- `RcNode` reads only the node and its payload's footprint. -/
theorem RcNode.local_ {α : Type} {c : RcCfg} {r : Rep α} (hr : r.Good) {allocs allocs' : List Allocation}
    {k : Nat} {addr : Int} {s : RcState} {x : α} {nx pv : Option (Nat × Int)} {ids : List Nat}
    (hk : allocs'[k]? = allocs[k]?) (hf : ∀ j ∈ ids, allocs'[j]? = allocs[j]?)
    (h : RcNode c r allocs k addr s x nx pv ids) : RcNode c r allocs' k addr s x nx pv ids := by
  obtain ⟨d, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨d, by rw [hk]; exact h0, h1, h2, h3, h4, h5, hr.local_ _ _ _ _ _ hf h6, h7, h8⟩

/-- The pointer to the first node of `ns`, or `q` if there is none. -/
def headOr (ns : List (Nat × Int)) (q : Option (Nat × Int)) : Option (Nat × Int) :=
  match ns with
  | [] => q
  | n :: _ => some n

/-- **A segment of a shared chain**: the nodes `ns` (allocation and address, in order) hold the
values `xs`; each node's `next` is the following node, the last one's is `q`; the first node's
`prev` is `pv`, every other node's its predecessor. `st` gives every node's header. The
footprint lists each node, then its payload's footprint. -/
def Seg {α : Type} (c : RcCfg) (r : Rep α) (allocs : List Allocation) (st : Nat → RcState)
    (pv : Option (Nat × Int)) : List (Nat × Int) → List α → Option (Nat × Int) → List Nat → Prop
  | [], [], _, ids => ids = []
  | (k, a) :: ns, x :: xs, q, ids => ∃ i₀ i₁, ids = k :: (i₀ ++ i₁) ∧
      RcNode c r allocs k a (st k) x (headOr ns q) pv i₀ ∧ Seg c r allocs st (some (k, a)) ns xs q i₁
  | _, _, _, _ => False

/-- The strong handles a chain's own links hold: every node but the first is its predecessor's
`next`, and the last node's `next` is `q`. -/
def linkTargets (ns : List (Nat × Int)) (q : Option (Nat × Int)) : List Nat :=
  ns.tail.map (·.1) ++ q.toList.map (·.1)

/-- The weak handles a chain's own links hold (if its nodes have `prev`): every node's `prev` is
its predecessor, the first node's is `pv`. -/
def prevTargets (c : RcCfg) (ns : List (Nat × Int)) (pv : Option (Nat × Int)) : List Nat :=
  if c.prevOff.isSome then pv.toList.map (·.1) ++ (ns.dropLast).map (·.1) else []

/-- **The headers as Rust keeps them**: every node not borrowed, its strong count the number of
strong handles to it (`strong`: the links and the handles outside the chain), its weak count one
more than the weak handles to it. -/
def Counted (ns : List (Nat × Int)) (st : Nat → RcState) (strong weak : List Nat) : Prop :=
  ∀ n ∈ ns, st n.1 = ⟨strong.count n.1, weak.count n.1 + 1, 0⟩

namespace Seg
variable {α : Type} {c : RcCfg} {r : Rep α} {st : Nat → RcState}

theorem length_eq : ∀ {allocs pv ns xs q ids}, Seg c r allocs st pv ns xs q ids →
    ns.length = xs.length
  | _, _, [], [], _, _, _ => rfl
  | _, _, _ :: _, _ :: _, _, _, ⟨_, _, _, _, h⟩ => by simp [length_eq h]
  | _, _, [], _ :: _, _, _, h => h.elim
  | _, _, _ :: _, [], _, _, h => h.elim

/-- **Split** a segment at any node: the first part ends where the second begins. -/
theorem append : ∀ {allocs : List Allocation} {pv : Option (Nat × Int)} {ns₁ ns₂ : List (Nat × Int)}
    {xs₁ xs₂ : List α} {q : Option (Nat × Int)} {ids : List Nat}, ns₁.length = xs₁.length →
    (Seg c r allocs st pv (ns₁ ++ ns₂) (xs₁ ++ xs₂) q ids ↔
      ∃ i₁ i₂, ids = i₁ ++ i₂ ∧ Seg c r allocs st pv ns₁ xs₁ (headOr ns₂ q) i₁ ∧
        Seg c r allocs st ((ns₁.getLast?).or pv) ns₂ xs₂ q i₂)
  | _, _, [], _, [], _, _, _, _ => by
    simp only [List.nil_append, Seg, List.getLast?_nil, Option.none_or]
    constructor
    · intro h; exact ⟨[], _, rfl, rfl, h⟩
    · rintro ⟨i₁, i₂, rfl, rfl, h⟩; exact h
  | allocs, pv, (k, a) :: ns₁, ns₂, x :: xs₁, xs₂, q, ids, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.cons_append, Seg]
    constructor
    · rintro ⟨i₀, i₁, rfl, hn, hs⟩
      obtain ⟨j₁, j₂, rfl, h1, h2⟩ := (append hl).mp hs
      refine ⟨k :: (i₀ ++ j₁), j₂, by simp, ⟨i₀, j₁, rfl, ?_, h1⟩, ?_⟩
      · cases ns₁ <;> simpa [headOr] using hn
      · cases ns₁ with
        | nil => simpa using h2
        | cons n ns => simpa [List.getLast?_cons] using h2
    · rintro ⟨_, j₂, rfl, ⟨i₀, j₁, rfl, hn, h1⟩, h2⟩
      refine ⟨i₀, j₁ ++ j₂, by simp, ?_, (append hl).mpr ⟨j₁, j₂, rfl, h1, ?_⟩⟩
      · cases ns₁ <;> simpa [headOr] using hn
      · cases ns₁ with
        | nil => simpa using h2
        | cons n ns => simpa [List.getLast?_cons] using h2
  | _, _, [], _, _ :: _, _, _, _, hl => by simp at hl
  | _, _, _ :: _, _, [], _, _, _, hl => by simp at hl

/-- `Seg` reads only its footprint. -/
theorem local_ (hr : r.Good) : ∀ {allocs allocs' : List Allocation} {pv ns xs q ids},
    (∀ k ∈ ids, allocs'[k]? = allocs[k]?) → Seg c r allocs st pv ns xs q ids →
    Seg c r allocs' st pv ns xs q ids
  | _, _, _, [], [], _, _, _, h => h
  | allocs, allocs', pv, (k, a) :: ns, x :: xs, q, _, hf, ⟨i₀, i₁, hids, hn, hs⟩ => by
    subst hids
    exact ⟨i₀, i₁, rfl, hn.local_ hr (hf k List.mem_cons_self) (fun j hj => hf j (by simp [hj])),
      local_ hr (fun j hj => hf j (by simp [hj])) hs⟩
  | _, _, _, [], _ :: _, _, _, _, h => h.elim
  | _, _, _, _ :: _, [], _, _, _, h => h.elim

/-- `Seg` reads the headers of its own nodes only. -/
theorem congr_st {st' : Nat → RcState} : ∀ {allocs : List Allocation} {pv ns xs q ids},
    (∀ n ∈ ns, st' n.1 = st n.1) → Seg c r allocs st pv ns xs q ids →
    Seg c r allocs st' pv ns xs q ids
  | _, _, [], [], _, _, _, h => h
  | _, _, (k, a) :: ns, x :: xs, q, _, he, ⟨i₀, i₁, hids, hn, hs⟩ =>
    ⟨i₀, i₁, hids, by rw [he (k, a) List.mem_cons_self]; exact hn,
      congr_st (fun n hn => he n (List.mem_cons_of_mem _ hn)) hs⟩
  | _, _, [], _ :: _, _, _, _, h => h.elim
  | _, _, _ :: _, [], _, _, _, h => h.elim

/-- `Seg`'s footprint is allocated. -/
theorem bound (hr : r.Good) : ∀ {allocs : List Allocation} {pv ns xs q ids},
    Seg c r allocs st pv ns xs q ids → ∀ k ∈ ids, k < allocs.length
  | _, _, [], [], _, _, h, k, hk => by rw [h] at hk; simp at hk
  | allocs, pv, (k', a) :: ns, x :: xs, q, _, ⟨i₀, i₁, hids, ⟨d, hk', hn⟩, hs⟩, k, hk => by
    subst hids
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (List.getElem?_eq_some_iff.mp hk').1
    rcases List.mem_append.mp hk with hk | hk
    · exact hr.bound _ _ _ _ hn.2.2.2.2.2.1 k hk
    · exact bound hr hs k hk
  | _, _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _, _ :: _, [], _, _, h, _, _ => h.elim

/-- The nodes are in the footprint. -/
theorem nodes_sub : ∀ {allocs : List Allocation} {pv ns xs q ids},
    Seg c r allocs st pv ns xs q ids → ∀ n ∈ ns, n.1 ∈ ids
  | _, _, [], [], _, _, _, _, hn => by simp at hn
  | _, _, (k, a) :: ns, x :: xs, q, _, ⟨i₀, i₁, hids, _, hs⟩, n, hn => by
    subst hids
    rcases List.mem_cons.mp hn with rfl | hn
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (nodes_sub hs n hn))
  | _, _, [], _ :: _, _, _, h, _, _ => h.elim
  | _, _, _ :: _, [], _, _, h, _, _ => h.elim

/-- **The node at position `i`**: the segment splits around it; its `next` is the node after it
(or `q`), its `prev` the node before it (or `pv`). -/
theorem get {allocs : List Allocation} {pv : Option (Nat × Int)} {ns : List (Nat × Int)}
    {xs : List α} {q : Option (Nat × Int)} {ids : List Nat} {i : Nat} {n : Nat × Int}
    (h : Seg c r allocs st pv ns xs q ids) (hi : ns[i]? = some n) :
    ∃ x i₁ i₀ i₂, xs[i]? = some x ∧ ids = i₁ ++ n.1 :: (i₀ ++ i₂) ∧
      Seg c r allocs st pv (ns.take i) (xs.take i) (some n) i₁ ∧
      RcNode c r allocs n.1 n.2 (st n.1) x (headOr (ns.drop (i + 1)) q)
        ((ns.take i).getLast?.or pv) i₀ ∧
      Seg c r allocs st (some n) (ns.drop (i + 1)) (xs.drop (i + 1)) q i₂ := by
  have hl := length_eq h
  have hlt : i < ns.length := (List.getElem?_eq_some_iff.mp hi).1
  have hd : ns.drop i = n :: ns.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt]; congr 1; exact (List.getElem?_eq_some_iff.mp hi).2
  obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x := ⟨xs[i]'(hl ▸ hlt), List.getElem?_eq_getElem _⟩
  have hdx : xs.drop i = x :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (hl ▸ hlt)]; congr 1
    exact (List.getElem?_eq_some_iff.mp hx).2
  have h' := h
  rw [← List.take_append_drop i ns, ← List.take_append_drop i xs] at h'
  obtain ⟨i₁, i₂', rfl, h1, h2⟩ :=
    (append (by simp [List.length_take, hl])).mp h'
  rw [hd] at h1; rw [hd, hdx] at h2
  obtain ⟨i₀, i₂, rfl, hn, hs⟩ := h2
  exact ⟨x, i₁, i₀, i₂, hx, rfl, by simpa [headOr] using h1, by simpa using hn, hs⟩

end Seg

/-! ## Counting the handles -/

theorem count_map_fst_nodup {ns : List (Nat × Int)} (hnd : (ns.map (·.1)).Nodup) {n : Nat × Int}
    (hn : n ∈ ns) : (ns.map (·.1)).count n.1 = 1 :=
  by rw [hnd.count]; simp [List.mem_map_of_mem hn]

theorem count_map_fst_not_mem {ns : List (Nat × Int)} {k : Nat} (hk : ∀ n ∈ ns, n.1 ≠ k) :
    (ns.map (·.1)).count k = 0 :=
  List.count_eq_zero.mpr (by simp only [List.mem_map, not_exists, not_and]; exact fun n h e => hk n h e)

/-- In a non-circular chain, the links hold one strong handle to every node but the first. -/
theorem count_linkTargets_none {ns : List (Nat × Int)} (hnd : (ns.map (·.1)).Nodup) {i : Nat}
    {n : Nat × Int} (hi : ns[i]? = some n) :
    (linkTargets ns none).count n.1 = if i = 0 then 0 else 1 := by
  cases ns with
  | nil => simp at hi
  | cons m ns =>
    simp only [linkTargets, List.tail_cons, Option.toList_none, List.map_nil, List.append_nil]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      exact count_map_fst_not_mem fun n' hn' he => hnd.1 ⟨n', hn', he⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact count_map_fst_nodup hnd.2 (List.mem_of_getElem? hi)

/-- In a circular chain, the links (the last node's back to the first) hold one strong handle to
every node. -/
theorem count_linkTargets_circ {ns : List (Nat × Int)} (hnd : (ns.map (·.1)).Nodup)
    {n : Nat × Int} (hn : n ∈ ns) : (linkTargets ns ns.head?).count n.1 = 1 := by
  cases ns with
  | nil => simp at hn
  | cons m ns =>
    simp only [linkTargets, List.tail_cons, List.head?_cons, Option.toList_some, List.map_cons,
      List.map_nil]
    rw [List.count_append, ← count_map_fst_nodup hnd hn]
    simp only [List.map_cons, List.count_cons, List.count_nil]
    omega

/-- Every node of a chain with back links but the last is the `prev` of its successor. -/
theorem count_prevTargets {c : RcCfg} (hp : c.prevOff.isSome) {ns : List (Nat × Int)}
    (hnd : (ns.map (·.1)).Nodup) {i : Nat} {n : Nat × Int} (hi : ns[i]? = some n) :
    (prevTargets c ns none).count n.1 = if i + 1 < ns.length then 1 else 0 := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  simp only [prevTargets, hp, ↓reduceIte, Option.toList_none, List.map_nil, List.nil_append]
  have hnd' : (ns.dropLast.map (·.1)).Nodup :=
    List.map_dropLast ▸ hnd.sublist (List.dropLast_sublist _)
  split
  · refine count_map_fst_nodup hnd' (List.mem_of_getElem? (i := i) ?_)
    rw [List.getElem?_dropLast]; simp [hi, show i < ns.length - 1 by omega]
  · refine count_map_fst_not_mem fun n' hn' he => ?_
    obtain ⟨j, hj, hjn⟩ := List.getElem_of_mem hn'
    rw [List.getElem_dropLast] at hjn
    simp only [List.length_dropLast] at hj
    have hjs : ns[j]? = some n' := by rw [← hjn]; simp
    have hj' : j < (ns.map (·.1)).length := by simp only [List.length_map]; omega
    have hi' : i < (ns.map (·.1)).length := by simpa using hlt
    have e1 := hnd.idxOf_getElem j hj'
    have e2 := hnd.idxOf_getElem i hi'
    have : (ns.map (·.1))[j] = (ns.map (·.1))[i] := by
      simp only [List.getElem_map]
      rw [(List.getElem?_eq_some_iff.mp hjs).2, (List.getElem?_eq_some_iff.mp hi).2, he]
    rw [this] at e1
    omega

/-! ## Whole chains -/

/-- **A shared chain** of the nodes `ns` holding `xs`, as Rust keeps it: a `Seg` from the first
node (whose `prev` is the last node if `circular`, else none) whose last node links back to the
first if `circular` (else its `next` is none), and whose headers count its own links and the
strong handles `ext` held outside it (the holder's `head`, a header's `tail`, a cursor's
`current`, …). Its nodes are distinct (else a circular chain of one node would also be one of
two). -/
def RcChainAt {α : Type} (c : RcCfg) (r : Rep α) (allocs : List Allocation) (circular : Bool)
    (ns : List (Nat × Int)) (xs : List α) (ext : List Nat) (ids : List Nat) : Prop :=
  ∃ st : Nat → RcState, (ns.map (·.1)).Nodup ∧
    Seg c r allocs st (if circular then ns.getLast? else none) ns xs
      (if circular then ns.head? else none) ids ∧
    Counted ns st (linkTargets ns (if circular then ns.head? else none) ++ ext)
      (prevTargets c ns (if circular then ns.getLast? else none))

/-- The ids of the nodes at positions `ps` of `ns` (the strong handles a `nodeAt` argument, a
cursor's `current`, … hold). -/
def nodesAt (ns : List (Nat × Int)) (ps : List Nat) : List Nat :=
  ps.filterMap fun p => (ns[p]?).map (·.1)

/-! The layouts over a shared chain, with its nodes `ns` explicit, so that another parameter
(`nodeAt`, `joins`) or a cursor's `current` can name them; `at_` lists the positions of the
strong handles to the chain's nodes held outside the layout. Each `Rep` below is `∃ ns`. -/

/-- `chain` (`shared`): `Option<Rc<RefCell<n>>>`, the first node of a chain holding the list. -/
def RcChainL {α : Type} (c : RcCfg) (r : Rep α) (circular : Bool) (at_ : List Nat)
    (a : List Allocation) (ns : List (Nat × Int)) (xs : List α) (ids : List Nat) (bs : Bytes) :
    Prop :=
  bs = optPtrBytes ns.head? ∧ RcChainAt c r a circular ns xs (ns.head?.toList.map (·.1) ++ nodesAt ns at_) ids

/-- `header`: `struct { head, tail?, len? }` over a (non-circular) chain, `head` its first node,
`tail` (at offset `o`, if named) its last, `len` (at offset `o`, of type `it`, if named) its
length; offsets are rustc's. -/
def RcHeaderL {α : Type} (c : RcCfg) (r : Rep α) (size headOff : Nat) (tailOff : Option Nat)
    (len : Option (Nat × IntType)) (at_ : List Nat) (a : List Allocation) (ns : List (Nat × Int))
    (xs : List α) (ids : List Nat) (bs : Bytes) : Prop :=
  bs.length = size ∧ at8 bs headOff = optPtrBytes ns.head? ∧
    (∀ o, tailOff = some o → at8 bs o = optPtrBytes ns.getLast?) ∧
    (∀ o it, len = some (o, it) →
      encodeInt (P := BasicProvenance) it xs.length = .ok ((bs.drop o).take it.size)) ∧
    RcChainAt c r a false ns xs (ns.head?.toList.map (·.1) ++
      (if tailOff.isSome then ns.getLast?.toList.map (·.1) else []) ++ nodesAt ns at_) ids

/-- `sentinel`: `struct { head, last }` over a chain whose last node `last` holds no element
(any value `y`); the others hold the list. -/
def RcSentinelL {α : Type} (c : RcCfg) (r : Rep α) (size headOff lastOff : Nat) (at_ : List Nat)
    (a : List Allocation) (ns : List (Nat × Int)) (xs : List α) (ids : List Nat) (bs : Bytes) :
    Prop :=
  ∃ y, bs.length = size ∧ at8 bs headOff = optPtrBytes ns.head? ∧
    at8 bs lastOff = optPtrBytes ns.getLast? ∧
    RcChainAt c r a false ns (xs ++ [y])
      (ns.head?.toList.map (·.1) ++ ns.getLast?.toList.map (·.1) ++ nodesAt ns at_) ids

/-- `ring` of capacity `cap`: `struct { active, inactive, len: usize, capacity: usize }` over a
circular chain of `cap` nodes: the `len` nodes from `active` hold the list, the others (from
`inactive`, the node after them) any values `ys`. -/
def RcRingL {α : Type} (c : RcCfg) (r : Rep α) (size activeOff inactiveOff lenOff capOff : Nat)
    (cap : Nat) (a : List Allocation) (ns : List (Nat × Int)) (xs : List α) (ids : List Nat)
    (bs : Bytes) : Prop :=
  ∃ ys, bs.length = size ∧ cap < 18446744073709551616 ∧ ns.length = cap ∧ xs.length + ys.length = cap ∧
    at8 bs activeOff = optPtrBytes ns.head? ∧
    at8 bs inactiveOff = optPtrBytes ns[xs.length % cap]? ∧
    at8 bs lenOff = (u64Bytes xs.length).toList ∧ at8 bs capOff = (u64Bytes cap).toList ∧
    RcChainAt c r a true ns (xs ++ ys) (ns.head?.toList.map (·.1) ++ nodesAt ns [xs.length % cap]) ids

/-- `cursor`: `struct { list: &mut List, current }` (`list` at `listOff`, `current` at `curOff`)
over a `header` list (`hdr`, `hsize` bytes aligned to `halign`) that another allocation (the
harness's local) holds; `current` is the node at position `p`, `None` in an empty list. -/
def RcCursorL {α : Type} (hdr : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop)
    (size listOff curOff hsize halign : Nat) (a : List Allocation) (ns : List (Nat × Int))
    (v : List α × Nat) (ids : List Nat) (bs : Bytes) : Prop :=
  bs.length = size ∧ at8 bs curOff = optPtrBytes ns[v.2]? ∧
    (if v.1 = [] then v.2 = 0 else v.2 < v.1.length) ∧
    Rep.ref hsize halign (fun a xs ids bs => hdr [v.2] a ns xs ids bs) a v.1 ids (at8 bs listOff)

/-- `RcChainAt` reads only its footprint. -/
theorem RcChainAt.local_ {α : Type} {c : RcCfg} {r : Rep α} (hr : r.Good)
    {allocs allocs' : List Allocation} {circ : Bool} {ns : List (Nat × Int)} {xs : List α}
    {ext ids : List Nat} (hf : ∀ k ∈ ids, allocs'[k]? = allocs[k]?)
    (h : RcChainAt c r allocs circ ns xs ext ids) : RcChainAt c r allocs' circ ns xs ext ids :=
  let ⟨st, hn, hs, hc⟩ := h; ⟨st, hn, hs.local_ hr hf, hc⟩

/-- `RcChainAt`'s footprint is allocated. -/
theorem RcChainAt.bound {α : Type} {c : RcCfg} {r : Rep α} (hr : r.Good)
    {allocs : List Allocation} {circ : Bool} {ns : List (Nat × Int)} {xs : List α}
    {ext ids : List Nat} (h : RcChainAt c r allocs circ ns xs ext ids) :
    ∀ k ∈ ids, k < allocs.length :=
  let ⟨_, _, hs, _⟩ := h; hs.bound hr

namespace Rep
variable {α : Type}

def rcChain (c : RcCfg) (r : Rep α) (circular : Bool) : Rep (List α) :=
  fun a xs ids bs => ∃ ns, RcChainL c r circular [] a ns xs ids bs

def rcHeader (c : RcCfg) (r : Rep α) (size headOff : Nat) (tailOff : Option Nat)
    (len : Option (Nat × IntType)) : Rep (List α) :=
  fun a xs ids bs => ∃ ns, RcHeaderL c r size headOff tailOff len [] a ns xs ids bs

def rcSentinel (c : RcCfg) (r : Rep α) (size headOff lastOff : Nat) : Rep (List α) :=
  fun a xs ids bs => ∃ ns, RcSentinelL c r size headOff lastOff [] a ns xs ids bs

def rcRing (c : RcCfg) (r : Rep α) (size activeOff inactiveOff lenOff capOff cap : Nat) :
    Rep (List α) :=
  fun a xs ids bs => ∃ ns, RcRingL c r size activeOff inactiveOff lenOff capOff cap a ns xs ids bs

def rcCursor (hdr : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop)
    (size listOff curOff hsize halign : Nat) : Rep (List α × Nat) :=
  fun a v ids bs => ∃ ns, RcCursorL hdr size listOff curOff hsize halign a ns v ids bs

end Rep

/-! ## Two parameters over one chain -/

/-- **`nodeAt k`**: parameter `k` (`lay`, one of the `…L` layouts above with its nodes `ns`)
holds `xs`, and the argument `bs` is an `Rc` to its node at position `p` (whose handle `lay`
counts). -/
def RcNodeAt {α : Type}
    (lay : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop)
    (a : List Allocation) (xs : List α) (p : Nat) (ids : List Nat) (bk bs : Bytes) : Prop :=
  ∃ ns n, ns[p]? = some n ∧ bs = ptrBytes n.1 n.2 ∧ lay [p] a ns xs ids bk

/-- **`joins k`**: parameters `k` and `j` are one (non-circular) chain, `k`'s nodes `ns₁`
(holding `xs₁`) first and `j`'s `ns₂` (holding `xs₂`) after them; `bk` is `k`'s
`Option<Rc<…>>`, and `bj` is `j`'s, the first node of `ns₂`. Both count as strong handles. -/
def RcJoins {α : Type} (c : RcCfg) (r : Rep α) (a : List Allocation) (xs₁ xs₂ : List α)
    (ids : List Nat) (bk bj : Bytes) : Prop :=
  ∃ ns₁ ns₂, bk = optPtrBytes (ns₁ ++ ns₂).head? ∧ bj = optPtrBytes ns₂.head? ∧
    RcChainAt c r a false (ns₁ ++ ns₂) (xs₁ ++ xs₂)
      ((ns₁ ++ ns₂).head?.toList.map (·.1) ++ ns₂.head?.toList.map (·.1)) ids

/-! ## Frame lemmas -/

/-- A layout over a chain with its nodes explicit reads only its footprint, which is allocated
(`Rep.Good` for each choice of the nodes). -/
structure GoodL {β : Type} (lay : List Allocation → List (Nat × Int) → β → List Nat → Bytes → Prop) :
    Prop where
  local_ : ∀ a a' ns v ids bs, (∀ k ∈ ids, a'[k]? = a[k]?) → lay a ns v ids bs → lay a' ns v ids bs
  bound : ∀ a ns v ids bs, lay a ns v ids bs → ∀ k ∈ ids, k < a.length

theorem GoodL.ex {β : Type} {lay : List Allocation → List (Nat × Int) → β → List Nat → Bytes → Prop}
    (h : GoodL lay) : Rep.Good (fun a v ids bs => ∃ ns, lay a ns v ids bs) where
  local_ a a' v ids bs hf := fun ⟨ns, hl⟩ => ⟨ns, h.local_ a a' ns v ids bs hf hl⟩
  bound a v ids bs := fun ⟨ns, hl⟩ => h.bound a ns v ids bs hl

section
variable {α : Type} {c : RcCfg} {r : Rep α}

theorem rcChainL_good (hr : r.Good) (circ : Bool) (at_ : List Nat) :
    GoodL (RcChainL c r circ at_) where
  local_ _ _ _ _ _ _ hf := fun ⟨h1, h2⟩ => ⟨h1, h2.local_ hr hf⟩
  bound _ _ _ _ _ := fun ⟨_, h2⟩ => h2.bound hr

theorem rcHeaderL_good (hr : r.Good) (size headOff : Nat) (tailOff : Option Nat)
    (len : Option (Nat × IntType)) (at_ : List Nat) :
    GoodL (RcHeaderL c r size headOff tailOff len at_) where
  local_ _ _ _ _ _ _ hf := fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5.local_ hr hf⟩
  bound _ _ _ _ _ := fun ⟨_, _, _, _, h5⟩ => h5.bound hr

theorem rcSentinelL_good (hr : r.Good) (size headOff lastOff : Nat) (at_ : List Nat) :
    GoodL (RcSentinelL c r size headOff lastOff at_) where
  local_ _ _ _ _ _ _ hf := fun ⟨y, h1, h2, h3, h4⟩ => ⟨y, h1, h2, h3, h4.local_ hr hf⟩
  bound _ _ _ _ _ := fun ⟨_, _, _, _, h4⟩ => h4.bound hr

theorem rcRingL_good (hr : r.Good) (size activeOff inactiveOff lenOff capOff cap : Nat) :
    GoodL (RcRingL c r size activeOff inactiveOff lenOff capOff cap) where
  local_ _ _ _ _ _ _ hf := fun ⟨ys, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨ys, h0, h1, h2, h3, h4, h5, h6, h7, h8.local_ hr hf⟩
  bound _ _ _ _ _ := fun ⟨_, _, _, _, _, _, _, _, _, h8⟩ => h8.bound hr

theorem rcCursorL_good
    {hdr : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop}
    (hh : ∀ at_, GoodL (hdr at_)) (size listOff curOff hsize halign : Nat) :
    GoodL (RcCursorL hdr size listOff curOff hsize halign) where
  local_ a a' ns v ids _ hf := fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, h2, h3, (Rep.ref_good (r := fun a xs ids bs => hdr [v.2] a ns xs ids bs)
      ⟨fun x y => (hh _).local_ x y ns, fun x => (hh _).bound x ns⟩).local_ a a' _ ids _ hf h4⟩
  bound a ns v ids _ := fun ⟨_, _, _, h4⟩ =>
    (Rep.ref_good (r := fun a xs ids bs => hdr [v.2] a ns xs ids bs)
      ⟨fun x y => (hh _).local_ x y ns, fun x => (hh _).bound x ns⟩).bound a _ ids _ h4

theorem Rep.rcChain_good (hr : r.Good) (circ : Bool) : (Rep.rcChain c r circ).Good :=
  (rcChainL_good hr circ []).ex

theorem Rep.rcHeader_good (hr : r.Good) (size headOff : Nat) (tailOff : Option Nat)
    (len : Option (Nat × IntType)) : (Rep.rcHeader c r size headOff tailOff len).Good :=
  (rcHeaderL_good hr size headOff tailOff len []).ex

theorem Rep.rcSentinel_good (hr : r.Good) (size headOff lastOff : Nat) :
    (Rep.rcSentinel c r size headOff lastOff).Good :=
  (rcSentinelL_good hr size headOff lastOff []).ex

theorem Rep.rcRing_good (hr : r.Good) (size activeOff inactiveOff lenOff capOff cap : Nat) :
    (Rep.rcRing c r size activeOff inactiveOff lenOff capOff cap).Good :=
  (rcRingL_good hr size activeOff inactiveOff lenOff capOff cap).ex

theorem Rep.rcCursor_good
    {hdr : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop}
    (hh : ∀ at_, GoodL (hdr at_)) (size listOff curOff hsize halign : Nat) :
    (Rep.rcCursor hdr size listOff curOff hsize halign).Good :=
  (rcCursorL_good hh size listOff curOff hsize halign).ex

/-- **Frame** for `nodeAt`. -/
theorem RcNodeAt.local_
    {lay : List Nat → List Allocation → List (Nat × Int) → List α → List Nat → Bytes → Prop}
    (hl : ∀ at_, GoodL (lay at_)) {a a' : List Allocation} {xs : List α} {p : Nat}
    {ids : List Nat} {bk bs : Bytes} (hf : ∀ k ∈ ids, a'[k]? = a[k]?) :
    RcNodeAt lay a xs p ids bk bs → RcNodeAt lay a' xs p ids bk bs :=
  fun ⟨ns, n, h1, h2, h3⟩ => ⟨ns, n, h1, h2, (hl _).local_ _ _ _ _ _ _ hf h3⟩

/-- **Frame** for `joins`. -/
theorem RcJoins.local_ (hr : r.Good) {a a' : List Allocation} {xs₁ xs₂ : List α}
    {ids : List Nat} {bk bj : Bytes} (hf : ∀ k ∈ ids, a'[k]? = a[k]?) :
    RcJoins c r a xs₁ xs₂ ids bk bj → RcJoins c r a' xs₁ xs₂ ids bk bj :=
  fun ⟨ns₁, ns₂, h1, h2, h3⟩ => ⟨ns₁, ns₂, h1, h2, h3.local_ hr hf⟩

end

end MiniRust
