import MiniRustLean.Proof.Tactic
import MiniRustLean.Proof.Heap
import MiniRustLean.Proof.Omega

/-!
# `Machine.init` of any program

`init_spec_wf`: for every well-formed program whose globals have distinct names and valid sizes,
and whose start function returns a type ABI-compatible with `()`, `Machine.init` (the spec's
`Machine::new`, `upstream/minirust/spec/lang/machine.md`) either stops without behaviour (an
invalid oracle answer) or leaves `InitPost`: one thread running the start function, the machine a
`soloMachine`, every function of the program at its pointer (`FnAt`), and every global's bytes,
with its relocations written in (`globalBytes`), in the allocation its pointer names. It is proved about
`init` itself, for any program, never by symbolic execution of one (fact 1 of the adapter's entry
lemma, VerificationGym `docs/PROVING-RUST.md`).

The proof follows `init`'s steps:
* the allocation loops (globals, functions, vtables): `run'_allocLoop` (each address an oracle
  answer satisfying `AddrFit`), in closed form `allocLoop_arr` and `allocLoop_lookup` (distinct
  keys: the `i`-th key's pointer is the `i`-th new allocation), `tableLoop_spec` (`PtrTable`,
  hence `FnAt`);
* the fill loop of the globals: `run'_relocLoop` (relocations encode, giving `globalBytes`),
  `store_whole` and `store_empty` (the bytes fill the global's allocation), `run'_fillLoop` (each
  step writes one allocation's contents, `setData`; `shape` is kept), `global_contents`;
* the start thread: `afterStepT_newThread` (its return local is a fresh stack allocation);
* the facts `check_wf` gives (`check_wf_init`).
-/

namespace MiniRust
namespace Init
open MachineM

/-- The machine after one allocation of `size` bytes at `a` (the oracle's answer), as
`run'_memAllocate_basic` leaves it, and the pointer to it. -/
def allocStep (kind : AllocationKind) (size : Nat) (align : Nat) (a : Int)
    (m : Machine BasicMemory) : Machine BasicMemory × ThinPointer BasicProvenance :=
  ({ m with choices := m.choices + 1,
            mem := { m.mem with memory := { allocations := (m.mem.memory.allocations.push
              { addr := a, align, kind, live := true, data := Array.replicate size .Uninit,
                extra := () }) } } },
   { addr := a, provenance := some (⟨m.mem.memory.allocations.arr.size⟩, ()) })

/-- The machine after an allocation loop of `init` over `l` with the addresses `as`. -/
def allocLoop {γ : Type} (kind : AllocationKind) (sz al : γ → Nat)
    (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory) :
    List γ → List Int → Machine BasicMemory → Machine BasicMemory
  | x :: l, a :: addrs, m =>
    allocLoop kind sz al upd l addrs (upd (allocStep kind (sz x) (al x) a m).1 x
      (allocStep kind (sz x) (al x) a m).2)
  | _, _, m => m

/-- The arithmetic facts of an address the oracle gave for an allocation of `size` bytes aligned
to `align` (`allocPred`, without the overlap check). -/
def AddrFit (size align : Nat) (a : Int) : Prop :=
  0 < a ∧ Align.isAligned align a = true ∧ Int.inBounds (a + size) .Unsigned T.PTR_SIZE = true

/-- An allocation loop of `init`: every iteration allocates (`memAllocate kind (sz x) (al x)`)
and records the pointer (`upd`). Either an oracle answer is not a valid address (`noBehavior`), or
the loop ends in `allocLoop` with one address per element. -/
theorem run'_allocLoop {γ : Type} (kind : AllocationKind) (sz al : γ → Nat)
    (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory)
    (f : γ → PUnit → MachineM BasicMemory (ForInStep PUnit))
    (hf : ∀ x u o m, (f x u).run' o m = bindK ((Machine.memAllocate kind (sz x) (al x)).run' o m)
      (fun p m' => (.ok (.yield PUnit.unit), upd m' x p)))
    (o : Oracle) (l : List γ) (hv : ∀ x ∈ l, T.valid_size (sz x) = true) :
    ∀ m : Machine BasicMemory,
    (∃ msg m', (forIn l PUnit.unit f).run' o m = (.error (.noBehavior msg), m')) ∨
    ∃ addrs : List Int, addrs.length = l.length ∧
      List.Forall₂ (fun x a => AddrFit (sz x) (al x) a) l addrs ∧
      (forIn l PUnit.unit f).run' o m = (.ok PUnit.unit, allocLoop kind sz al upd l addrs m) := by
  induction l with
  | nil => intro m; exact Or.inr ⟨[], rfl, List.Forall₂.nil, rfl⟩
  | cons x l ih =>
    intro m
    have hx := hv x (List.mem_cons_self ..)
    have ih := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    rw [run'_forIn_cons, hf, MiniRust.run'_memAllocate_basic]
    simp only [hx, Bool.true_eq_false, ↓reduceIte, MachineM.run'_pick]
    generalize o.pick m.choices (BasicMemory.allocDistr T (al x)) (m.mem.memory.allocHint (al x))
      (BasicMemory.allocPred T m.mem.memory (sz x) (al x)) = a
    split
    · rename_i hp
      simp only [Bool.and_eq_true, allocPred_eq_true] at hp
      have hfit : AddrFit (sz x) (al x) a := ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      simp only [bindK_ok]
      rcases ih (upd (allocStep kind (sz x) (al x) a m).1 x (allocStep kind (sz x) (al x) a m).2)
        with ⟨msg, m', h⟩ | ⟨addrs, hl, hF, h⟩
      · exact Or.inl ⟨msg, m', h⟩
      · refine Or.inr ⟨a :: addrs, by simp [hl], List.Forall₂.cons hfit hF, ?_⟩
        exact h
    · simp only [bindK_error]
      exact Or.inl ⟨_, _, rfl⟩


/-- `run'_allocLoop` as a step of a `bindK` chain: an allocation loop followed by `k`. -/
theorem afterStepT_allocLoop {γ : Type} {R : Machine BasicMemory → Prop}
    {Q : Outcome → Machine BasicMemory → Prop} (kind : AllocationKind) (sz al : γ → Nat)
    (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory)
    (f : γ → PUnit → MachineM BasicMemory (ForInStep PUnit))
    (hf : ∀ x u o m, (f x u).run' o m = bindK ((Machine.memAllocate kind (sz x) (al x)).run' o m)
      (fun p m' => (.ok (.yield PUnit.unit), upd m' x p)))
    (o : Oracle) (l : List γ) (hv : ∀ x ∈ l, T.valid_size (sz x) = true) (m : Machine BasicMemory)
    (k : PUnit → Machine BasicMemory → Except Outcome Unit × Machine BasicMemory)
    (hk : ∀ addrs : List Int, addrs.length = l.length →
      List.Forall₂ (fun x a => AddrFit (sz x) (al x) a) l addrs →
      AfterStepT R Q (bindK (.ok PUnit.unit, allocLoop kind sz al upd l addrs m) k)) :
    AfterStepT R Q (bindK ((forIn l PUnit.unit f).run' o m) k) := by
  rcases run'_allocLoop kind sz al upd f hf o l hv m with ⟨msg, m', h⟩ | ⟨addrs, hl, hF, h⟩
  · rw [h, bindK_error, afterStepT_error]; exact outcomeOkT_noBehavior _ _ _
  · rw [h]; exact hk addrs hl hF

/-! ### Pointer tables: `Map.insert` and `FnAt` -/

section Table
variable {K V : Type} [DecidableEq K]

theorem lookup_cons_ne {k k' : K} {v' : V} {m : Map K V} (hk : k ≠ k') :
    List.lookup k ((k', v') :: m) = List.lookup k m := by
  have : (k == k') = false := by simp [hk]
  simp only [List.lookup_cons, this]

theorem lookup_map_replace (m : Map K V) (k k' : K) (v : V) :
    List.lookup k' (m.map (fun p => if p.1 == k then (k, v) else p)) =
      if k' = k then (if (List.lookup k m).isSome then some v else none) else List.lookup k' m := by
  induction m with
  | nil => split <;> rfl
  | cons e m ih =>
    obtain ⟨k'', v''⟩ := e
    by_cases h1 : k'' = k
    · subst h1
      by_cases h2 : k' = k''
      · subst h2; simp
      · simp only [List.map_cons, beq_self_eq_true, ite_true, lookup_cons_ne h2]
        rw [ih]; simp [h2]
    · have hb : (k'' == k) = false := by simp [h1]
      simp only [List.map_cons, hb, Bool.false_eq_true, ite_false]
      by_cases h2 : k' = k''
      · subst h2; simp [h1]
      · rw [lookup_cons_ne h2, lookup_cons_ne h2, ih]
        by_cases h3 : k' = k
        · subst h3; rw [lookup_cons_ne (Ne.symm h1)]
        · simp [h3]

theorem lookup_insert (m : Map K V) (k k' : K) (v : V) :
    List.lookup k' (Map.insert m k v) = if k' = k then some v else List.lookup k' m := by
  unfold Map.insert Map.contains
  split
  · rename_i h
    rw [lookup_map_replace]
    split <;> simp_all
  · rename_i h
    rw [List.lookup_append]
    by_cases h3 : k' = k
    · subst h3
      have : List.lookup k' m = none := by cases hl : List.lookup k' m <;> simp_all
      simp [this]
    · cases hl : List.lookup k' m <;> simp [h3, lookup_cons_ne h3]

theorem keys_map_replace (m : Map K V) (k : K) (v : V) :
    (m.map (fun p => if p.1 == k then (k, v) else p)).map (·.1) = m.map (·.1) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases h : p.1 = k <;> simp [h]

theorem vals_map_replace (m : Map K V) (k : K) (v : V) (hk : (m.map (·.1)).Nodup)
    (hv : (m.map (·.2)).Nodup) (hnew : v ∉ m.map (·.2)) :
    ((m.map (fun p => if p.1 == k then (k, v) else p)).map (·.2)).Nodup := by
  induction m with
  | nil => simp
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    rw [List.map_cons, List.nodup_cons] at hk hv
    rw [List.map_cons, List.mem_cons, not_or] at hnew
    have ih' := ih hk.2 hv.2 hnew.2
    by_cases h : k' = k
    · subst h
      have hrest : m.map (fun p => if p.1 == k' then (k', v) else p) = m := by
        refine (List.map_congr_left (g := id) ?_).trans (List.map_id m)
        intro p hp
        have : p.1 ≠ k' := fun he => hk.1 (List.mem_map.mpr ⟨p, hp, he⟩)
        simp [this]
      rw [List.map_cons, ite_eq_left (by simp), hrest, List.map_cons, List.nodup_cons]
      exact ⟨hnew.2, hv.2⟩
    · rw [List.map_cons, ite_eq_right (by simpa using h), List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hx
      rw [List.map_map, List.mem_map] at hx
      obtain ⟨y, hy, he⟩ := hx
      by_cases hy1 : y.1 = k
      · simp only [Function.comp, hy1, beq_self_eq_true, ite_true] at he
        exact hnew.1 he
      · have hb : (y.1 == k) = false := by simp [hy1]
        simp only [Function.comp, hb, Bool.false_eq_true, ite_false] at he
        exact hv.1 (List.mem_map.mpr ⟨y, hy, he⟩)

theorem lookup_isSome_of_mem {m : Map K V} {k : K} {v : V} (h : (k, v) ∈ m) :
    (List.lookup k m).isSome := by
  induction m with
  | nil => simp at h
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    by_cases hk : k = k'
    · subst hk; simp
    · rw [lookup_cons_ne hk]
      rcases List.mem_cons.mp h with he | he
      · cases he; exact absurd rfl hk
      · exact ih he

/-- `Map.insert` of a value not yet in the table keeps keys and values without duplicates. -/
theorem insert_nodup (m : Map K V) (k : K) (v : V) (hk : (m.map (·.1)).Nodup)
    (hv : (m.map (·.2)).Nodup) (hnew : v ∉ m.map (·.2)) :
    ((Map.insert m k v).map (·.1)).Nodup ∧ ((Map.insert m k v).map (·.2)).Nodup := by
  unfold Map.insert
  split
  · exact ⟨by rw [keys_map_replace]; exact hk, vals_map_replace m k v hk hv hnew⟩
  · rename_i h
    have hnk : k ∉ m.map (·.1) := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨⟨k', v'⟩, hm, he⟩ := hm
      simp only at he
      subst he
      exact h (lookup_isSome_of_mem hm)
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine ⟨List.nodup_append.mpr ⟨hk, (by simp), ?_⟩,
      List.nodup_append.mpr ⟨hv, (by simp), ?_⟩⟩
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun he => hnk (he ▸ ha)
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact fun he => hnew (he ▸ ha)

theorem mem_insert {m : Map K V} {k : K} {v : V} {e : K × V} (he : e ∈ Map.insert m k v) :
    e = (k, v) ∨ e ∈ m := by
  unfold Map.insert at he
  split at he
  · rw [List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    split
    · exact Or.inl rfl
    · exact Or.inr hp
  · rw [List.mem_append, List.mem_singleton] at he
    exact he.symm.imp id id

theorem mem_of_lookup {m : Map K V} {k : K} {v : V} (h : List.lookup k m = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp at h
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    by_cases hk : k = k'
    · subst hk; simp at h; simp [h]
    · rw [lookup_cons_ne hk] at h; exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq K] in
theorem find?_of_vals_nodup [DecidableEq V] {m : Map K V} {k : K} {v : V}
    (hv : (m.map (·.2)).Nodup) (hm : (k, v) ∈ m) :
    m.find? (fun x => decide (x.2 = v)) = some (k, v) := by
  induction m with
  | nil => simp at hm
  | cons e m ih =>
    obtain ⟨k', v'⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    rcases List.mem_cons.mp hm with he | he
    · cases he; simp
    · have : v' ≠ v := fun hvv => hv.1 (k, v) he (by simp [hvv])
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih hv.2 he

end Table

/-! ### The function loop: `FnAt` for every function -/

/-- A pointer table `init` builds: keys and pointers without duplicates, every pointer to an
allocation below `N`. -/
def PtrTable {K : Type} (t : Map K (ThinPointer BasicProvenance)) (N : Nat) : Prop :=
  (t.map (·.1)).Nodup ∧ (t.map (·.2)).Nodup ∧
    ∀ e ∈ t, ∃ (a : Int) (k : Nat), e.2 = ⟨a, some (⟨k⟩, ())⟩ ∧ k < N

theorem PtrTable.nil {K : Type} (N : Nat) : PtrTable ([] : Map K (ThinPointer BasicProvenance)) N :=
  ⟨List.nodup_nil, List.nodup_nil, by simp⟩

theorem PtrTable.insert {K : Type} [DecidableEq K] {t : Map K (ThinPointer BasicProvenance)}
    {N : Nat} (h : PtrTable t N) (k : K) (a : Int) :
    PtrTable (Map.insert t k ⟨a, some (⟨N⟩, ())⟩) (N + 1) := by
  obtain ⟨hk, hv, hb⟩ := h
  have hnew : (⟨a, some (⟨N⟩, ())⟩ : ThinPointer BasicProvenance) ∉ t.map (·.2) := by
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨e, he, heq⟩ := hm
    obtain ⟨a', k', he2, hk'⟩ := hb e he
    rw [he2] at heq
    cases heq
    omega
  obtain ⟨h1, h2⟩ := insert_nodup t k _ hk hv hnew
  refine ⟨h1, h2, fun e he => ?_⟩
  rcases mem_insert he with rfl | he
  · exact ⟨a, N, rfl, by omega⟩
  · obtain ⟨a', k', he2, hk'⟩ := hb e he
    exact ⟨a', k', he2, by omega⟩

theorem PtrTable.mono {K : Type} {t : Map K (ThinPointer BasicProvenance)} {N N' : Nat}
    (h : PtrTable t N) (hN : N ≤ N') : PtrTable t N' :=
  ⟨h.1, h.2.1, fun e he => let ⟨a, k, h1, h2⟩ := h.2.2 e he; ⟨a, k, h1, by omega⟩⟩

/-- A name of a pointer table of `init` is at its pointer (`FnAt`: the lookup, and the pointer is
no other name's). -/
theorem PtrTable.fnAt {t : Map FnName (ThinPointer BasicProvenance)} {N : Nat} (h : PtrTable t N)
    {n : FnName} {p : ThinPointer BasicProvenance} (hl : List.lookup n t = some p) : FnAt t n p :=
  ⟨hl, find?_of_vals_nodup h.2.1 (mem_of_lookup hl)⟩

/-- `init`'s function loop records each function's pointer under its name. -/
def fnUpd (m : Machine BasicMemory) (x : FnName × Function) (p : ThinPointer BasicProvenance) :
    Machine BasicMemory :=
  { m with fn_ptrs := m.fn_ptrs.insert x.1 p }

/-- The machine after `init`'s function loop with the addresses `as`. -/
abbrev fnLoop (l : List (FnName × Function)) (addrs : List Int) (m : Machine BasicMemory) :
    Machine BasicMemory :=
  allocLoop .Function (fun _ => 0) (fun _ => 1) fnUpd l addrs m

/-- An allocation loop of `init` that records each new pointer in a table (`get`) under the
element's key (`upd` changes only that table): the table stays a `PtrTable`, every key gets a
pointer, and keys that had one keep one. -/
theorem tableLoop_spec {γ K : Type} [DecidableEq K] (kind : AllocationKind) (sz al : γ → Nat)
    (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory)
    (get : Machine BasicMemory → Map K (ThinPointer BasicProvenance)) (key : γ → K)
    (hget : ∀ m x p, get (upd m x p) = (get m).insert (key x) p)
    (hmem : ∀ m x p, (upd m x p).mem = m.mem)
    (hget0 : ∀ (m : Machine BasicMemory) c mem, get { m with choices := c, mem := mem } = get m)
    (l : List γ) :
    ∀ (addrs : List Int) (m : Machine BasicMemory),
    addrs.length = l.length → PtrTable (get m) m.mem.memory.allocations.arr.size →
    PtrTable (get (allocLoop kind sz al upd l addrs m))
      (allocLoop kind sz al upd l addrs m).mem.memory.allocations.arr.size ∧
    (∀ x ∈ l, (List.lookup (key x) (get (allocLoop kind sz al upd l addrs m))).isSome) ∧
    (∀ n, (List.lookup n (get m)).isSome →
      (List.lookup n (get (allocLoop kind sz al upd l addrs m))).isSome) := by
  induction l with
  | nil =>
    intro addrs m _ ht
    cases addrs <;> exact ⟨ht, by simp, fun _ h => h⟩
  | cons x l ih =>
    intro addrs m hl ht
    cases addrs with
    | nil => simp at hl
    | cons a addrs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hs : (upd (allocStep kind (sz x) (al x) a m).1 x
          (allocStep kind (sz x) (al x) a m).2).mem.memory.allocations.arr.size =
          m.mem.memory.allocations.arr.size + 1 := by
        rw [hmem]; simp [allocStep, AllocList.push, AllocList.ofArray]
      have hg : get (upd (allocStep kind (sz x) (al x) a m).1 x (allocStep kind (sz x) (al x) a m).2)
          = (get (allocStep kind (sz x) (al x) a m).1).insert (key x)
            ⟨a, some (⟨m.mem.memory.allocations.arr.size⟩, ())⟩ := hget _ _ _
      have hg0 : get (allocStep kind (sz x) (al x) a m).1 = get m := hget0 _ _ _
      obtain ⟨h1, h2, h3⟩ := ih addrs _ hl (by rw [hs, hg, hg0]; exact ht.insert (key x) a)
      refine ⟨h1, ?_, fun n hn => h3 n ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · apply h3
          rw [hg, lookup_insert]; simp
        · exact h2 y hy
      · rw [hg, hg0, lookup_insert]
        split <;> simp_all

theorem fnLoop_spec (l : List (FnName × Function)) (addrs : List Int) (m : Machine BasicMemory)
    (hl : addrs.length = l.length) (ht : PtrTable m.fn_ptrs m.mem.memory.allocations.arr.size) :
    PtrTable (fnLoop l addrs m).fn_ptrs (fnLoop l addrs m).mem.memory.allocations.arr.size ∧
    (∀ x ∈ l, (List.lookup x.1 (fnLoop l addrs m).fn_ptrs).isSome) ∧
    (∀ n, (List.lookup n m.fn_ptrs).isSome → (List.lookup n (fnLoop l addrs m).fn_ptrs).isSome) :=
  tableLoop_spec .Function _ _ fnUpd (·.fn_ptrs) (·.1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) l addrs m hl ht

/-! ### Globals: relocations and stores -/


/-- A pointer encodes when its address is in bounds, into `PTR_SIZE` bytes. -/
theorem encode_ptr_ok (p : ThinPointer BasicProvenance) (h0 : 0 ≤ p.addr) (h1 : p.addr < 18446744073709551616) :
    ∃ l, encode_ptr p = .ok l ∧ l.length = 8 := by
  have h0' : @LE.le Int _ 0 p.addr := h0
  have h1' : @LT.lt Int _ p.addr 18446744073709551616 := h1
  have hb : Int.inBounds p.addr .Unsigned T.PTR_SIZE = true := by
    rw [Int.inBounds_eq_fast]
    simp only [Int.inBoundsFast, Size.pow2Bits_eq, T, x86_64, Size.bits]
    simp only [Nat.reduceMul, Int.reducePow,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [encode_ptr, Endianness.encode, hb, Bool.not_true, Bool.false_eq_true, ite_false,
    unwrapOr]
  exact ⟨_, rfl, by simp [T, x86_64]⟩

/-- `bringInBounds` lands in bounds. -/
theorem bringInBounds_bounds (x : Int) :
    0 ≤ Int.bringInBounds x .Unsigned T.PTR_SIZE ∧ Int.bringInBounds x .Unsigned T.PTR_SIZE < 18446744073709551616 := by
  simp only [Int.bringInBounds, T, x86_64, Size.bits, Nat.reduceMul]
  omega

/-- One relocation of `init`'s fill loop: the pointer to the named global, moved by the offset,
written into the bytes at the relocation's position (left alone if the name or the encoding
fails, which `run'_relocLoop`'s hypotheses exclude). -/
def relocStep (gp : Map GlobalName (ThinPointer BasicProvenance))
    (bs : List (AbstractByte BasicProvenance)) (r : Offset × Relocation) :
    List (AbstractByte BasicProvenance) :=
  match gp.get? r.2.name with
  | some t =>
    match encode_ptr (ThinPointer.wrapping_offset T t ↑r.2.offset) with
    | .ok e => writeSubsliceAtIndex bs r.1 e
    | .error _ => bs
  | none => bs

/-- The bytes `init` stores into global `g`'s allocation: its bytes with every relocation
written in. -/
def globalBytes (gp : Map GlobalName (ThinPointer BasicProvenance)) (g : Global) :
    List (AbstractByte BasicProvenance) :=
  g.relocations.foldl (relocStep gp) (g.bytes.map fun
    | some b => .Init b none
    | none => .Uninit)

/-- `init`'s relocation loop for one global: it succeeds when every relocation names a global of
the table and fits in the bytes, and keeps their number. -/
theorem run'_relocLoop (gp : Map GlobalName (ThinPointer BasicProvenance)) (o : Oracle)
    (m : Machine BasicMemory) (rs : List (Offset × Relocation))
    (hn : ∀ r ∈ rs, (gp.get? r.2.name).isSome)
    : ∀ bs : List (AbstractByte BasicProvenance), (∀ r ∈ rs, r.1 + 8 ≤ bs.length) →
    ∃ bs', bs'.length = bs.length ∧ bs' = rs.foldl (relocStep gp) bs ∧
      (forIn rs bs fun x s => (do
        let target ← unwrapOr "relocation to unknown global" (gp.get? x.2.name)
        let encoded_ptr ← liftResult (encode_ptr (ThinPointer.wrapping_offset T target ↑x.2.offset))
        pure (ForInStep.yield (writeSubsliceAtIndex s x.1 encoded_ptr)) : MachineM BasicMemory _)).run' o m
        = (.ok bs', m) := by
  induction rs with
  | nil => intro bs _; exact ⟨bs, rfl, rfl, by rw [run'_forIn_nil]⟩
  | cons r rs ih =>
    intro bs hb
    obtain ⟨tgt, ht⟩ := Option.isSome_iff_exists.mp (hn r (List.mem_cons_self ..))
    have hbr := bringInBounds_bounds (tgt.addr + ↑r.2.offset)
    obtain ⟨enc, he, hl⟩ := encode_ptr_ok (ThinPointer.wrapping_offset T tgt ↑r.2.offset)
      hbr.1 hbr.2
    have hb0 := hb r (List.mem_cons_self ..)
    obtain ⟨bs', hl', hf, h⟩ := ih (fun r' hr' => hn r' (List.mem_cons_of_mem _ hr'))
      (writeSubsliceAtIndex bs r.1 enc) (fun r' hr' => by
        have := hb r' (List.mem_cons_of_mem _ hr')
        simp only [writeSubsliceAtIndex, List.length_append, List.length_take, List.length_drop, hl]
        minirust_omega)
    refine ⟨bs', by rw [hl']; simp only [writeSubsliceAtIndex, List.length_append,
      List.length_take, List.length_drop, hl]; minirust_omega, ?_, ?_⟩
    · rw [hf, List.foldl_cons]
      simp only [relocStep, ht, he]
    rw [run'_forIn_cons]
    simp only [run'_bind, ht, unwrapOr, run'_pure, bindK_ok, run'_liftResult, he]
    exact h


/-- Writing the first `n` of `bytes` over an array of the same size. -/
theorem foldl_set_prefix {α : Type} [Inhabited α] (data bytes : Array α)
    (h : data.size = bytes.size) (n : Nat) (hn : n ≤ bytes.size) :
    ((List.range n).foldl (fun d i => d.set! (0 + i) bytes[i]!) data).size = data.size ∧
    ∀ j, j < data.size → ((List.range n).foldl (fun d i => d.set! (0 + i) bytes[i]!) data)[j]! =
      if j < n then bytes[j]! else data[j]! := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (fun d i => d.set! (0 + i) bytes[i]!) data (List.range n) = F at hs hg ⊢
    rw [Nat.zero_add, Array.set!_eq_setIfInBounds]
    refine ⟨by rw [Array.size_setIfInBounds, hs], fun j hj => ?_⟩
    have hj' : j < F.size := by omega
    rw [getElem!_pos _ j (by rw [Array.size_setIfInBounds]; exact hj'),
      Array.getElem_setIfInBounds hj']
    by_cases hjn : n = j
    · subst hjn; simp
    · rw [ite_eq_right hjn, ← getElem!_pos _ j hj', hg j hj]
      by_cases hlt : j < n
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Writing `bytes` over the whole of an array of the same size gives `bytes`. -/
theorem foldl_set_whole {α : Type} [Inhabited α] (data bytes : Array α) (h : data.size = bytes.size) :
    (List.range bytes.size).foldl (fun d i => d.set! (0 + i) bytes[i]!) data = bytes := by
  obtain ⟨hs, hg⟩ := foldl_set_prefix data bytes h bytes.size (le_refl _)
  apply Array.ext
  · rw [hs, h]
  · intro j hj1 hj2
    have := hg j (by omega)
    rw [ite_eq_left hj2] at this
    rw [← getElem!_pos, this, getElem!_pos]

/-- `BasicMemory::store` of as many bytes as a live allocation holds, at its start: the
allocation's data becomes `bytes`. -/
theorem store_whole (mem : BasicMemory) (k : Nat) (a : Int) (al : Nat) (alloc : Allocation)
    (bytes : Array (AbstractByte BasicProvenance))
    (hk : mem.allocations.arr[k]? = some alloc) (hlive : alloc.live = true) (haddr : alloc.addr = a)
    (hsz : alloc.data.size = bytes.size) (hpos : 0 < bytes.size) (hal : Align.isAligned al a = true) :
    (BasicMemory.store ⟨a, some (⟨k⟩, ())⟩ bytes al (fun e _ _ => pure e)).run' mem =
      (.ok (), { mem with allocations := mem.allocations.set k { alloc with data := bytes } }) := by
  have hne : bytes.size ≠ 0 := by omega
  simp only [BasicMemory.store, hal, Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind,
    MemM.run'_get, MemM.run'_ofResult, BasicMemory.check_ptr, hne, MachineM.bindK_ok, hk, hlive,
    haddr, Allocation.size, hsz, Int.sub_self, Bool.not_true]
  simp (config := {decide := true}) only [lt_irrefl, decide_false, Bool.false_or, Int.zero_add,
    Bool.false_eq_true, ite_false,
    ]
  rw [show (pure (some ((⟨k⟩ : AllocId), (), Int.toNat 0)) : Result _) =
    .ok (some ((⟨k⟩ : AllocId), (), 0)) from rfl]
  simp only [MachineM.bindK_ok, MemM.run'_bind, MemM.run'_get, hk, MemM.run'_ofResult,
    MemM.run'_modify]
  rw [show (pure alloc.extra : Result Unit) = .ok alloc.extra from rfl, MachineM.bindK_ok,
    foldl_set_whole _ _ hsz, ← haddr, ← hlive]


/-- `BasicMemory::store` of no bytes at an aligned address changes nothing. -/
theorem store_empty (mem : BasicMemory) (p : ThinPointer BasicProvenance) (al : Nat)
    (hal : Align.isAligned al p.addr = true) :
    (BasicMemory.store p #[] al (fun e _ _ => pure e)).run' mem = (.ok (), mem) := by
  simp only [BasicMemory.store, hal, Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind,
    MemM.run'_get, MemM.run'_ofResult, BasicMemory.check_ptr, Array.size_empty, ite_true]
  rfl

/-! ### The fill loop: contents change, shapes stay -/

/-- What `init`'s later steps need of an allocation: everything but its contents. -/
def shape (a : Allocation) : Int × Nat × AllocationKind × Bool × Nat :=
  (a.addr, a.align, a.kind, a.live, a.data.size)

/-- `m` with the allocations `arr` and the access log `acc`. -/
def memUpd (m : Machine BasicMemory) (arr : Array Allocation) (acc : List Access) :
    Machine BasicMemory :=
  { m with mem := { memory := { allocations := AllocList.ofArray arr }, accesses := acc } }

theorem memUpd_memUpd (m : Machine BasicMemory) (a a' : Array Allocation) (c c' : List Access) :
    memUpd (memUpd m a c) a' c' = memUpd m a' c' := rfl

theorem memUpd_self (m : Machine BasicMemory) :
    memUpd m m.mem.memory.allocations.arr m.mem.accesses = m := by
  obtain ⟨_, ⟨⟨⟨arr, top, h⟩⟩, acc⟩, _⟩ := m
  subst h
  rfl

theorem memUpd_accesses (m : Machine BasicMemory) (acc : List Access) :
    { m with mem := { memory := m.mem.memory, accesses := acc } } =
      memUpd m m.mem.memory.allocations.arr acc := by
  obtain ⟨_, ⟨⟨⟨arr, top, h⟩⟩, _⟩, _⟩ := m
  subst h
  rfl


/-! ### The allocation loops in closed form -/

/-- The allocation `allocStep` adds. -/
def newAlloc (kind : AllocationKind) (size align : Nat) (a : Int) : Allocation :=
  { addr := a, align, kind, live := true, data := Array.replicate size .Uninit, extra := () }

section ClosedForm
variable {γ K : Type} [DecidableEq K] (kind : AllocationKind) (sz al : γ → Nat)
  (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory)

theorem allocLoop_arr (hmem : ∀ m x p, (upd m x p).mem = m.mem) :
    ∀ (l : List γ) (addrs : List Int) (m : Machine BasicMemory), addrs.length = l.length →
    (allocLoop kind sz al upd l addrs m).mem.memory.allocations.arr.toList =
      m.mem.memory.allocations.arr.toList ++
        (l.zip addrs).map fun xa => newAlloc kind (sz xa.1) (al xa.1) xa.2 := by
  intro l
  induction l with
  | nil => intro addrs m _; cases addrs <;> simp [allocLoop]
  | cons x l ih =>
    intro addrs m hl
    cases addrs with
    | nil => simp at hl
    | cons a addrs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [allocLoop, ih addrs _ hl, hmem, allocStep, AllocList.push, AllocList.ofArray_arr,
        Array.toList_push, List.zip_cons_cons, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append, newAlloc]

variable (get : Machine BasicMemory → Map K (ThinPointer BasicProvenance)) (key : γ → K)
  (hget : ∀ m x p, get (upd m x p) = (get m).insert (key x) p)
  (hget0 : ∀ (m : Machine BasicMemory) c mem, get { m with choices := c, mem := mem } = get m)
include hget hget0

/-- Keys the loop does not insert keep their pointer. -/
theorem allocLoop_lookup_other :
    ∀ (l : List γ) (addrs : List Int) (m : Machine BasicMemory) (k : K), k ∉ l.map key →
    List.lookup k (get (allocLoop kind sz al upd l addrs m)) = List.lookup k (get m) := by
  intro l
  induction l with
  | nil => intro addrs m k _; cases addrs <;> rfl
  | cons x l ih =>
    intro addrs m k hk
    rw [List.map_cons, List.mem_cons, not_or] at hk
    cases addrs with
    | nil => rfl
    | cons a addrs =>
      simp only [allocLoop]
      rw [ih addrs _ k hk.2, hget, allocStep, hget0, lookup_insert, ite_eq_right hk.1]

/-- With distinct keys, the `i`-th element's key gets the `i`-th address and the `i`-th new
allocation. -/
theorem allocLoop_lookup (hmem : ∀ m x p, (upd m x p).mem = m.mem) (l : List γ) :
    ∀ (addrs : List Int) (m : Machine BasicMemory) (hl : addrs.length = l.length)
    (_ : (l.map key).Nodup) (i : Nat) (hi : i < l.length),
    List.lookup (key l[i]) (get (allocLoop kind sz al upd l addrs m)) =
      some ⟨addrs[i]'(by omega), some (⟨m.mem.memory.allocations.arr.size + i⟩, ())⟩ := by
  induction l with
  | nil => intro _ _ _ _ i hi; simp at hi
  | cons x l ih =>
    intro addrs m hl hnd i hi
    rw [List.map_cons, List.nodup_cons] at hnd
    cases addrs with
    | nil => simp at hl
    | cons a addrs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      cases i with
      | zero =>
        simp only [allocLoop, List.getElem_cons_zero]
        rw [allocLoop_lookup_other kind sz al upd get key hget hget0 l addrs _ _ hnd.1, hget,
          allocStep, hget0, lookup_insert, ite_eq_left rfl]
        simp
      | succ j =>
        simp only [allocLoop, List.getElem_cons_succ]
        rw [ih addrs _ hl hnd.2 j (Nat.lt_of_succ_lt_succ hi), hmem]
        simp only [allocStep, AllocList.push, AllocList.ofArray_arr, Array.size_push]
        rw [Nat.add_assoc, Nat.add_comm 1 j]

end ClosedForm


/-- After `init`'s function loop from an empty table, every function is at its pointer. -/
theorem fnLoop_fnAt (l : List (FnName × Function)) (addrs : List Int) (m : Machine BasicMemory)
    (hl : addrs.length = l.length) (h0 : m.fn_ptrs = []) :
    ∀ x ∈ l, ∃ q, FnAt (fnLoop l addrs m).fn_ptrs x.1 q := by
  obtain ⟨hT, hS, -⟩ := fnLoop_spec l addrs m hl (by rw [h0]; exact PtrTable.nil _)
  intro x hx
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hS x hx)
  exact ⟨q, hT.fnAt hq⟩



/-! ### `init` -/

/-- `init`'s vtable loop records each vtable's pointer under its name. -/
def vtUpd (m : Machine BasicMemory) (x : VTableName × VTable) (p : ThinPointer BasicProvenance) :
    Machine BasicMemory :=
  { m with vtable_ptrs := m.vtable_ptrs.insert x.1 p }

/-- `init`'s first loop records each global's pointer under its name. -/
def globUpd (m : Machine BasicMemory) (x : GlobalName × Global) (p : ThinPointer BasicProvenance) :
    Machine BasicMemory :=
  { m with global_ptrs := m.global_ptrs.insert x.1 p }


/-- Replacing an allocation's contents by as many bytes keeps the shapes. -/
theorem shape_set (arr : Array Allocation) (k : Nat) (al : Allocation)
    (b : Array (AbstractByte BasicProvenance)) (hk : arr[k]? = some al) (hb : b.size = al.data.size) :
    (arr.set! k { al with data := b }).map shape = arr.map shape := by
  rw [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds]
  have hk' : k < arr.size := by
    by_contra h; rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
  have hal : arr[k] = al := by rw [Array.getElem?_eq_getElem hk'] at hk; exact Option.some.inj hk
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_setIfInBounds h2]
    split
    · subst_vars; simp [shape, hb]
    · rfl



/-! ### The fill loop: the contents it writes -/

theorem lt_of_getElem?_some {α : Type} {A : Array α} {k : Nat} {v : α} (h : A[k]? = some v) :
    k < A.size := by
  by_contra hn; rw [Array.getElem?_eq_none (by omega)] at h; cases h

/-- `arr` with the contents of allocation `k` replaced by `d`. -/
def setData (arr : Array Allocation) (k : Nat) (d : Array (AbstractByte BasicProvenance)) :
    Array Allocation :=
  match arr[k]? with
  | some al => arr.set! k { al with data := d }
  | none => arr

theorem setData_size (arr : Array Allocation) (k : Nat) (d : Array (AbstractByte BasicProvenance)) :
    (setData arr k d).size = arr.size := by
  unfold setData; split <;> simp

theorem setData_get_self (arr : Array Allocation) (k : Nat) (d : Array (AbstractByte BasicProvenance)) :
    (setData arr k d)[k]? = arr[k]?.map ({ · with data := d }) := by
  unfold setData
  split
  · rename_i al h
    have hk : k < arr.size := by
      by_contra hn; rw [Array.getElem?_eq_none (by omega)] at h; cases h
    rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hk]; rfl
  · rename_i h; rw [h]; rfl

theorem setData_get_ne (arr : Array Allocation) (k j : Nat) (d : Array (AbstractByte BasicProvenance))
    (h : k ≠ j) : (setData arr k d)[j]? = arr[j]? := by
  unfold setData
  split
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]
  · rfl

theorem setData_shape (arr : Array Allocation) (k : Nat) (d : Array (AbstractByte BasicProvenance))
    (h : ∀ al, arr[k]? = some al → d.size = al.data.size) :
    (setData arr k d).map shape = arr.map shape := by
  unfold setData
  split
  · rename_i al hk; exact shape_set arr k al d hk (h al hk)
  · rfl

/-- Contents written at distinct slots, one per element. -/
theorem foldl_setData_get {γ : Type} (slot : γ → Nat) (D : γ → Array (AbstractByte BasicProvenance)) :
    ∀ (l : List γ) (arr : Array Allocation), (l.map slot).Nodup →
    (∀ x ∈ l, (l.foldl (fun a y => setData a (slot y) (D y)) arr)[slot x]? =
      arr[slot x]?.map ({ · with data := D x })) ∧
    (∀ j, j ∉ l.map slot → (l.foldl (fun a y => setData a (slot y) (D y)) arr)[j]? = arr[j]?) := by
  intro l
  induction l with
  | nil => intro arr _; exact ⟨by simp, fun _ _ => rfl⟩
  | cons x l ih =>
    intro arr hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, h2⟩ := ih (setData arr (slot x) (D x)) hnd.2
    rw [List.foldl_cons]
    refine ⟨fun y hy => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [h2 _ hnd.1, setData_get_self]
      · have hne : slot x ≠ slot y := fun he => hnd.1 (he ▸ List.mem_map_of_mem hy)
        rw [h1 y hy, setData_get_ne _ _ _ _ hne]
    · rw [List.map_cons, List.mem_cons, not_or] at hj
      rw [h2 j hj.2, setData_get_ne _ _ _ _ (Ne.symm hj.1)]


theorem setData_same (arr : Array Allocation) (k : Nat) (al : Allocation)
    (d : Array (AbstractByte BasicProvenance)) (hk : arr[k]? = some al) (hd : al.data = d) :
    setData arr k d = arr := by
  unfold setData
  rw [hk]
  dsimp only
  rw [← hd, Array.set!_eq_setIfInBounds]
  have hlt : k < arr.size := by
    by_contra hn; rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
  have hal : arr[k] = al := by rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_setIfInBounds h2]
    split
    · subst_vars; rfl
    · rfl

/-- A loop whose every step writes `D x` into allocation `slot x` and extends the access log, as
long as `P` holds of the machine and the element (and survives such writes). -/
theorem run'_fillLoop {γ : Type} (f : γ → PUnit → MachineM BasicMemory (ForInStep PUnit))
    (o : Oracle) (P : Machine BasicMemory → γ → Prop) (slot : γ → Nat)
    (D : γ → Array (AbstractByte BasicProvenance))
    (hf : ∀ x m, P m x → ∃ acc', (f x PUnit.unit).run' o m =
      (.ok (.yield PUnit.unit), memUpd m (setData m.mem.memory.allocations.arr (slot x) (D x)) acc'))
    (hP : ∀ m acc' x y, P m y → P m x →
      P (memUpd m (setData m.mem.memory.allocations.arr (slot y) (D y)) acc') x) (l : List γ) :
    ∀ m, (∀ x ∈ l, P m x) → ∃ acc', (forIn l PUnit.unit f).run' o m =
      (.ok PUnit.unit, memUpd m (l.foldl (fun a y => setData a (slot y) (D y))
        m.mem.memory.allocations.arr) acc') := by
  induction l with
  | nil => intro m _; exact ⟨_, by rw [run'_forIn_nil, List.foldl_nil, memUpd_self]⟩
  | cons x l ih =>
    intro m hl
    obtain ⟨acc1, h1⟩ := hf x m (hl x (List.mem_cons_self ..))
    obtain ⟨acc2, h2⟩ := ih (memUpd m (setData m.mem.memory.allocations.arr (slot x) (D x)) acc1)
      (fun y hy => hP m acc1 y x (hl x (List.mem_cons_self ..)) (hl y (List.mem_cons_of_mem _ hy)))
    refine ⟨acc2, ?_⟩
    rw [run'_forIn_cons, h1]
    simp only [bindK_ok]
    rw [h2, memUpd_memUpd, List.foldl_cons]
    rfl

/-- `run'_fillLoop` as a step of a `bindK` chain. -/
theorem afterStepT_fillLoop {γ : Type} {R : Machine BasicMemory → Prop}
    {Q : Outcome → Machine BasicMemory → Prop} (f : γ → PUnit → MachineM BasicMemory (ForInStep PUnit))
    (o : Oracle) (P : Machine BasicMemory → γ → Prop) (slot : γ → Nat)
    (D : γ → Array (AbstractByte BasicProvenance))
    (hf : ∀ x m, P m x → ∃ acc', (f x PUnit.unit).run' o m =
      (.ok (.yield PUnit.unit), memUpd m (setData m.mem.memory.allocations.arr (slot x) (D x)) acc'))
    (hP : ∀ m acc' x y, P m y → P m x →
      P (memUpd m (setData m.mem.memory.allocations.arr (slot y) (D y)) acc') x)
    (l : List γ) (m : Machine BasicMemory) (hl : ∀ x ∈ l, P m x)
    (k : PUnit → Machine BasicMemory → Except Outcome Unit × Machine BasicMemory)
    (hk : ∀ acc', AfterStepT R Q (k PUnit.unit (memUpd m (l.foldl (fun a y => setData a (slot y) (D y))
      m.mem.memory.allocations.arr) acc'))) :
    AfterStepT R Q (bindK ((forIn l PUnit.unit f).run' o m) k) := by
  obtain ⟨acc', h⟩ := run'_fillLoop f o P slot D hf hP l m hl
  rw [h, bindK_ok]; exact hk acc'


/-- The allocation a global's pointer in `gp` points to. -/
def slotOf (gp : Map GlobalName (ThinPointer BasicProvenance)) (x : GlobalName × Global) : Nat :=
  match List.lookup x.1 gp with
  | some ⟨_, some (⟨k⟩, _)⟩ => k
  | _ => 0

/-- Relocations that name globals of the table and fit keep the bytes' number. -/
theorem foldl_relocStep_length (gp : Map GlobalName (ThinPointer BasicProvenance))
    (rs : List (Offset × Relocation)) (hn : ∀ r ∈ rs, (gp.get? r.2.name).isSome) :
    ∀ bs : List (AbstractByte BasicProvenance), (∀ r ∈ rs, r.1 + 8 ≤ bs.length) →
    (rs.foldl (relocStep gp) bs).length = bs.length := by
  induction rs with
  | nil => intro bs _; rfl
  | cons r rs ih =>
    intro bs hb
    obtain ⟨tgt, ht⟩ := Option.isSome_iff_exists.mp (hn r (List.mem_cons_self ..))
    have hbr := bringInBounds_bounds (tgt.addr + ↑r.2.offset)
    obtain ⟨enc, he, hl⟩ := encode_ptr_ok (ThinPointer.wrapping_offset T tgt ↑r.2.offset)
      hbr.1 hbr.2
    have hb0 := hb r (List.mem_cons_self ..)
    have hw : (writeSubsliceAtIndex bs r.1 enc).length = bs.length := by
      simp only [writeSubsliceAtIndex, List.length_append, List.length_take, List.length_drop, hl]
      minirust_omega
    rw [List.foldl_cons, show relocStep gp bs r = writeSubsliceAtIndex bs r.1 enc by
      simp only [relocStep, ht, he]]
    rw [ih (fun r' hr' => hn r' (List.mem_cons_of_mem _ hr')) _ (fun r' hr' => by
      rw [hw]; exact hb r' (List.mem_cons_of_mem _ hr')), hw]

theorem globalBytes_length (gp : Map GlobalName (ThinPointer BasicProvenance)) (g : Global)
    (hr : ∀ r ∈ g.relocations, (gp.get? r.2.name).isSome ∧ r.1 + 8 ≤ g.bytes.length) :
    (globalBytes gp g).length = g.bytes.length := by
  unfold globalBytes
  rw [foldl_relocStep_length gp _ (fun r h => (hr r h).1) _ (fun r h => by
    rw [List.length_map]; exact (hr r h).2), List.length_map]

/-! ### Globals after their allocation loop -/

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ (i : Nat) (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons hr _, 0, _, _ => hr
  | _, _, .cons _ hs, i + 1, h1, h2 =>
    forall₂_getElem hs i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Global `x`'s pointer in `gp` is to a live allocation of `arr` at its start, as large as the
global and aligned for it: what `init`'s store of the global's bytes needs. -/
def GlobalSlot (gp : Map GlobalName (ThinPointer BasicProvenance)) (arr : Array Allocation)
    (x : GlobalName × Global) : Prop :=
  ∃ (a : Int) (k : Nat) (al : Allocation), List.lookup x.1 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧
    arr[k]? = some al ∧ al.live = true ∧ al.addr = a ∧ al.data.size = x.2.bytes.length ∧
    Align.isAligned x.2.align a = true

theorem GlobalSlot.of_shape {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {arr arr' : Array Allocation} {x : GlobalName × Global} (h : GlobalSlot gp arr x)
    (hs : arr.map shape = arr'.map shape) : GlobalSlot gp arr' x := by
  obtain ⟨a, k, al, hl, hk, hlive, haddr, hsz, hal⟩ := h
  have hk' : (arr.map shape)[k]? = some (shape al) := by simp [hk]
  rw [hs, Array.getElem?_map] at hk'
  obtain ⟨al', hk2, he⟩ := Option.map_eq_some_iff.mp hk'
  simp only [shape, Prod.mk.injEq] at he
  exact ⟨a, k, al', hl, hk2, by rw [he.2.2.2.1, hlive], by rw [he.1, haddr],
    by rw [he.2.2.2.2, hsz], hal⟩

/-- After `init`'s first loop, every global (names without duplicates) has its slot. -/
theorem globalSlot_after_alloc (prog : Program) (params : Memory.Params BasicMemory)
    (addrs : List Int) (hl : addrs.length = prog.globals.length)
    (hF : List.Forall₂ (fun x a => AddrFit x.2.bytes.length x.2.align a) prog.globals addrs)
    (hnd : (prog.globals.map (·.1)).Nodup) (x : GlobalName × Global) (hx : x ∈ prog.globals) :
    GlobalSlot (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
        prog.globals addrs (Machine.empty prog params)).global_ptrs
      (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
        prog.globals addrs (Machine.empty prog params)).mem.memory.allocations.arr x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hai : i < addrs.length := by omega
  have hlk := allocLoop_lookup .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
    (·.global_ptrs) (·.1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) prog.globals
    addrs (Machine.empty prog params) hl hnd i hi
  have harr := allocLoop_arr .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
    (fun _ _ _ => rfl) prog.globals addrs (Machine.empty prog params) hl
  have hfit := forall₂_getElem hF i hi hai
  refine ⟨addrs[i], i, newAlloc .Global prog.globals[i].2.bytes.length prog.globals[i].2.align
    addrs[i], ?_, ?_, rfl, rfl, by simp [newAlloc], hfit.2.1⟩
  · simpa [Machine.empty, ConcurrentMemory.new, Memory.new, BasicMemory.new] using hlk
  · rw [← Array.getElem?_toList, harr]
    simp only [Machine.empty, ConcurrentMemory.new, Memory.new, BasicMemory.new,
      AllocList.ofArray_arr, List.nil_append, List.getElem?_map, Array.toList_empty]
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zip]
    rfl

/-- After `init`'s first loop, every global name has a pointer. -/
theorem global_lookup_after_alloc (prog : Program) (params : Memory.Params BasicMemory)
    (addrs : List Int) (hl : addrs.length = prog.globals.length)
    (hnd : (prog.globals.map (·.1)).Nodup) (n : GlobalName) (hn : n ∈ prog.globals.map (·.1)) :
    (List.lookup n (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
        prog.globals addrs (Machine.empty prog params)).global_ptrs).isSome := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [allocLoop_lookup .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
    (·.global_ptrs) (·.1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) prog.globals
    addrs (Machine.empty prog params) hl hnd i hi]
  rfl

/-- The start function's frame, with its return local at `p`. -/
def startFrame (f : Function) (p : ThinPointer BasicProvenance) : StackFrame BasicMemory :=
  { func := f, locals := [(f.ret, p)], stack_pop_action := .BottomOfStack, next_block := f.start,
    next_stmt := 0, extra := Memory.new_call }

/-- The start function's thread. -/
def initThread (f : Function) (p : ThinPointer BasicProvenance) : Thread BasicMemory :=
  { state := .Enabled, stack := [startFrame f p], unwind_payloads := [] }

/-- `m` with the thread `t` added. -/
def addThread (m : Machine BasicMemory) (t : Thread BasicMemory) : Machine BasicMemory :=
  { m with threads := m.threads ++ [t] }

set_option maxHeartbeats 400000 in
/-- `init`'s last step: the thread of the start function (no arguments, C calling convention,
returning a sized type compatible with `()`), whose return local is a fresh stack allocation. -/
theorem afterStepT_newThread {R : Machine BasicMemory → Prop}
    {Q : Outcome → Machine BasicMemory → Prop} (o : Oracle) (m : Machine BasicMemory) (f : Function)
    (rty : Ty) (sz al : Nat) (hconv : f.calling_convention = .C) (hargs : f.args = [])
    (hret : f.locals.get? f.ret = some rty) (hsz : ∀ msg, rty.expectSize msg = .ok sz)
    (hal : ∀ msg, rty.expectAlign msg = .ok al) (hvs : T.valid_size sz = true)
    (habi : check_abi_compatibility unit_type rty = true)
    (hk : ∀ a, AddrFit sz al a → R (addThread (allocStep .Stack sz al a m).1
      (initThread f (allocStep .Stack sz al a m).2))) :
    AfterStepT R Q (bindK ((Machine.new_thread f []).run' o m)
      fun _ m' => (pure () : MachineM BasicMemory Unit).run' o m') := by
  have hret' : List.lookup f.ret f.locals = some rty := hret
  simp only [Machine.new_thread, Machine.create_frame, Machine.storage_live, Machine.storage_dead,
    run'_bind, run'_get, run'_set, run'_pure, bindK_ok, unwrapOr, Map.get?, List.lookup_nil,
    hret', run'_liftResult, hsz, hal, MiniRust.run'_memAllocate_basic, hvs, Bool.true_eq_false,
    ↓reduceIte, MachineM.run'_pick, hargs, run'_forIn_nil, hconv, List.zip_nil_left,
    bne_self_eq_false, List.length_nil]
  generalize o.pick m.choices (BasicMemory.allocDistr T al) (m.mem.memory.allocHint al)
    (BasicMemory.allocPred T m.mem.memory sz al) = a
  by_cases hp : ((BasicMemory.allocDistr T al).contains a &&
      BasicMemory.allocPred T m.mem.memory sz al a) = true
  · rw [ite_eq_left hp]
    simp only [Bool.and_eq_true, allocPred_eq_true] at hp
    simp only [bindK_ok, Bool.false_eq_true, ↓reduceIte, run'_pure,
      Bool.not_true, afterStepT_ok, habi, List.forIn_nil, pure_bind]
    exact hk a ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · rw [ite_eq_right hp]
    simp only [bindK_error, afterStepT_error]
    exact outcomeOkT_noBehavior _ _ _

/-! ### Fields the loops do not touch -/

/-- A projection that neither `upd` nor the allocation changes survives the loop. -/
theorem allocLoop_proj {γ β : Type} (kind : AllocationKind) (sz al : γ → Nat)
    (upd : Machine BasicMemory → γ → ThinPointer BasicProvenance → Machine BasicMemory)
    (proj : Machine BasicMemory → β) (hu : ∀ m x p, proj (upd m x p) = proj m)
    (h0 : ∀ (m : Machine BasicMemory) c mem, proj { m with choices := c, mem := mem } = proj m) :
    ∀ (l : List γ) (addrs : List Int) (m : Machine BasicMemory),
    proj (allocLoop kind sz al upd l addrs m) = proj m := by
  intro l
  induction l with
  | nil => intro addrs m; cases addrs <;> rfl
  | cons x l ih =>
    intro addrs m
    cases addrs with
    | nil => rfl
    | cons a addrs => simp only [allocLoop]; rw [ih, hu, allocStep, h0]

/-- The fields of a machine that `init` sets once (`Machine.empty`) and its loops keep. -/
def shell (m : Machine BasicMemory) :=
  (m.prog, m.intptrcast.exposed, m.threads, m.active_thread, m.synchronized_threads, m.locks,
    m.stdout, m.stderr)

/-- A global's live allocation at `a`, aligned to `align`, holding `d`. -/
def globalAlloc (a : Int) (align : Nat) (d : Array (AbstractByte BasicProvenance)) : Allocation :=
  { addr := a, align, kind := .Global, live := true, data := d, extra := () }

/-- The machine after `init`: one thread running the start function `f`, whose return local is
at `p`; every function of the program at its pointer; every global's bytes, relocations written
in, in its allocation, whose address is a valid one for its size and alignment. -/
def InitPost (prog : Program) (m : Machine BasicMemory) : Prop :=
  ∃ (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation) (acc : List Access)
    (f : Function) (p : ThinPointer BasicProvenance) (c : Nat),
    m = soloMachine prog gp fp vp allocs acc [startFrame f p] "" c ∧
    prog.functions.get? prog.start = some f ∧
    (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) ∧
    ∀ x ∈ prog.globals, ∃ (a : Int) (k : Nat), List.lookup x.1 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧
      allocs[k]? = some (globalAlloc a x.2.align (globalBytes gp x.2).toArray) ∧
      AddrFit x.2.bytes.length x.2.align a

theorem shell_soloMachine (m : Machine BasicMemory) (prog : Program) (f : Function)
    (p : ThinPointer BasicProvenance) (h : shell m = (prog, [], [], 0, [], [], "", "")) :
    addThread m (initThread f p) = soloMachine prog m.global_ptrs m.fn_ptrs m.vtable_ptrs
      m.mem.memory.allocations.arr.toList m.mem.accesses [startFrame f p] "" m.choices := by
  obtain ⟨prog', mem, ipc, th, at', st, lk, gp, fp, vp, so, se, c⟩ := m
  obtain ⟨⟨⟨arr, top, ht⟩⟩, acc⟩ := mem
  obtain ⟨ex⟩ := ipc
  simp only [shell, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  subst ht
  rfl

/-- After the fill loop, global `x` (names distinct) has its bytes in its allocation `k`. -/
theorem global_contents (prog : Program) (params : Memory.Params BasicMemory) (addrs : List Int)
    (hl : addrs.length = prog.globals.length) (hnd : (prog.globals.map (·.1)).Nodup)
    (D : GlobalName × Global → Array (AbstractByte BasicProvenance)) (x : GlobalName × Global)
    (hx : x ∈ prog.globals) :
    ∃ (a : Int) (k : Nat), List.lookup x.1 (allocLoop .Global (fun x => x.2.bytes.length)
        (fun x => x.2.align) globUpd prog.globals addrs (Machine.empty prog params)).global_ptrs =
        some ⟨a, some (⟨k⟩, ())⟩ ∧ k < prog.globals.length ∧
      (prog.globals.foldl (fun arr y => setData arr (slotOf (allocLoop .Global
          (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd prog.globals addrs
          (Machine.empty prog params)).global_ptrs y) (D y))
        (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd prog.globals
          addrs (Machine.empty prog params)).mem.memory.allocations.arr)[k]? =
        some (globalAlloc a x.2.align (D x)) ∧
      (List.Forall₂ (fun x a => AddrFit x.2.bytes.length x.2.align a) prog.globals addrs →
        AddrFit x.2.bytes.length x.2.align a) := by
  have hlk : ∀ i (hi : i < prog.globals.length), List.lookup prog.globals[i].1
      (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd prog.globals
        addrs (Machine.empty prog params)).global_ptrs =
      some ⟨addrs[i]'(by omega), some (⟨i⟩, ())⟩ := fun i hi => by
    have := allocLoop_lookup .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
      (·.global_ptrs) (·.1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) prog.globals
      addrs (Machine.empty prog params) hl hnd i hi
    simpa [Machine.empty, ConcurrentMemory.new, Memory.new, BasicMemory.new] using this
  have hslot : ∀ i (hi : i < prog.globals.length), slotOf (allocLoop .Global
      (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd prog.globals addrs
      (Machine.empty prog params)).global_ptrs prog.globals[i] = i := fun i hi => by
    simp only [slotOf, hlk i hi]
  have hmap : prog.globals.map (slotOf (allocLoop .Global (fun x => x.2.bytes.length)
      (fun x => x.2.align) globUpd prog.globals addrs (Machine.empty prog params)).global_ptrs) =
      List.range prog.globals.length := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [List.getElem_map, List.getElem_range, hslot]
  have harr := allocLoop_arr .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
    (fun _ _ _ => rfl) prog.globals addrs (Machine.empty prog params) hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hai : i < addrs.length := by omega
  refine ⟨addrs[i], i, hlk i hi, hi, ?_, fun hF => forall₂_getElem hF i hi hai⟩
  have key := (foldl_setData_get (slotOf (allocLoop .Global (fun x => x.2.bytes.length)
    (fun x => x.2.align) globUpd prog.globals addrs (Machine.empty prog params)).global_ptrs) D
    prog.globals (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd
      prog.globals addrs (Machine.empty prog params)).mem.memory.allocations.arr
    (by rw [hmap]; exact List.nodup_range)).1 _ hx
  rw [hslot i hi] at key
  rw [key, ← Array.getElem?_toList, harr]
  simp only [Machine.empty, ConcurrentMemory.new, Memory.new, BasicMemory.new,
    AllocList.ofArray_arr, List.nil_append, List.getElem?_map, Array.toList_empty]
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zip]
  rfl

set_option maxHeartbeats 400000 in
theorem init_spec (prog : Program) (params : Memory.Params BasicMemory) (o : Oracle)
    (Q : Outcome → Machine BasicMemory → Prop)
    (hwf : prog.check_wf = .ok ())
    (hgs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true)
    (hnd : (prog.globals.map (·.1)).Nodup)
    (hrel : ∀ x ∈ prog.globals, ∀ r ∈ x.2.relocations,
      r.2.name ∈ prog.globals.map (·.1) ∧ r.1 + 8 ≤ x.2.bytes.length)
    (f : Function) (hstart : prog.functions.get? prog.start = some f)
    (rty : Ty) (sz al : Nat) (hconv : f.calling_convention = .C) (hargs : f.args = [])
    (hret : f.locals.get? f.ret = some rty) (hsz : ∀ msg, rty.expectSize msg = .ok sz)
    (hal : ∀ msg, rty.expectAlign msg = .ok al) (hvs : T.valid_size sz = true)
    (habi : check_abi_compatibility unit_type rty = true) :
    AfterStepT (InitPost prog) Q (Machine.init.run' o (Machine.empty prog params)) := by
  unfold Machine.init
  simp only [run'_bind, run'_get, bindK_ok, run'_liftResult, Machine.empty, hwf]
  refine afterStepT_allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd _
    (fun x u o m => ?_) o _ hgs _ _ (fun addrs hl hF => ?_)
  · simp only [run'_bind, run'_modify, run'_pure]
    rfl
  · rw [bindK_ok]
    generalize hGP : (allocLoop .Global (fun x => x.2.bytes.length) (fun x => x.2.align) globUpd prog.globals addrs (Machine.empty prog params)).global_ptrs = GP
    refine afterStepT_fillLoop _ o (fun m x => m.global_ptrs = GP ∧
      GlobalSlot m.global_ptrs m.mem.memory.allocations.arr x ∧
      ∀ r ∈ x.2.relocations, (m.global_ptrs.get? r.2.name).isSome ∧ r.1 + 8 ≤ x.2.bytes.length)
      (slotOf GP) (fun x => (globalBytes GP x.2).toArray)
      (fun x m hP => ?_) (fun m acc' x y hy hx => ?_) _ _ (fun x hx => ?_) _ (fun acc' => ?_)
    · obtain ⟨hgp, ⟨a, k, al, hlk, hk, hlive, haddr, hsz, hal⟩, hr⟩ := hP
      have hslot : slotOf GP x = k := by rw [← hgp]; simp only [slotOf, hlk]
      simp only [run'_bind, run'_get, bindK_ok]
      generalize hb0 : List.map _ x.2.bytes = bs0
      have hl0 : bs0.length = x.2.bytes.length := by rw [← hb0, List.length_map]
      obtain ⟨bs', hl', hfold, hrun⟩ := run'_relocLoop m.global_ptrs o m x.2.relocations
        (fun r hr' => (hr r hr').1) bs0 (fun r hr' => by rw [hl0]; exact (hr r hr').2)
      have hD : globalBytes GP x.2 = bs' := by rw [← hgp, hfold, ← hb0]; rfl
      erw [hrun]; rw [bindK_ok]
      simp only [Map.get?, hlk, unwrapOr, run'_pure, bindK_ok, run'_tryCatch, Machine.run'_memStore,
        basicMemory_store]
      by_cases hz : bs'.length = 0
      · rw [List.length_eq_zero_iff] at hz
        subst hz
        erw [store_empty _ _ _ hal]
        simp only [MachineM.mapK_mk, catchK_ok, bindK_ok]
        rw [hslot, hD, setData_same _ k al _ hk (by
          show al.data = #[]; apply Array.eq_empty_of_size_eq_zero; simp at hl'; omega)]
        exact ⟨_, by rw [memUpd_accesses]⟩
      · rw [store_whole _ k a _ al _ hk hlive haddr (by simp; omega) (by simp; omega) hal]
        simp only [MachineM.mapK_mk, catchK_ok, bindK_ok]
        rw [hslot, hD]
        unfold setData
        rw [hk]
        exact ⟨_, rfl⟩
    · obtain ⟨hgy, ⟨ay, ky, aly, hlky, hky, -, -, hszy, -⟩, hry⟩ := hy
      refine ⟨hx.1, hx.2.1.of_shape (setData_shape _ _ _ (fun al' hk' => ?_)).symm, hx.2.2⟩
      have hs : slotOf GP y = ky := by rw [← hgy]; simp only [slotOf, hlky]
      rw [hs, hky] at hk'
      cases hk'
      rw [List.size_toArray, globalBytes_length _ _ (fun r h => hgy ▸ hry r h), hszy]
    · exact ⟨hGP, globalSlot_after_alloc prog params addrs hl hF hnd x hx, fun r hr' =>
        ⟨global_lookup_after_alloc prog params addrs hl hnd _ (hrel x hx r hr').1,
          (hrel x hx r hr').2⟩⟩
    · have hv00 : T.valid_size 0 = true := by decide
      have hv0 : ∀ {δ : Type} (l : List δ), ∀ x ∈ l, T.valid_size ((fun _ => 0) x) = true :=
        fun _ _ _ => hv00
      refine afterStepT_allocLoop .Function (fun _ => 0) (fun _ => 1) fnUpd _
        (fun x u o m => ?_) o _ (hv0 _) _ _ (fun faddrs hfl hfF => ?_)
      · simp only [run'_bind, run'_modify, run'_pure]
        rfl
      simp only [bindK_ok]
      refine afterStepT_allocLoop .VTable (fun _ => 0) (fun _ => 1) vtUpd _
        (fun x u o m => ?_) o _ (hv0 _) _ _ (fun vaddrs hvl hvF => ?_)
      · simp only [run'_bind, run'_modify, run'_pure]
        rfl
      simp only [bindK_ok, unwrapOr, hstart, run'_pure]
      refine afterStepT_newThread o _ f rty sz al hconv hargs hret hsz hal hvs habi (fun a _ => ?_)
      have hsh0 : ∀ (m : Machine BasicMemory) c mem, shell { m with choices := c, mem := mem } = shell m :=
        fun _ _ _ => rfl
      rw [shell_soloMachine _ prog f _ (by
        rw [allocStep, hsh0,
          allocLoop_proj .VTable (fun _ => 0) (fun _ => 1) vtUpd shell (fun _ _ _ => rfl) hsh0,
          allocLoop_proj .Function (fun _ => 0) (fun _ => 1) fnUpd shell (fun _ _ _ => rfl) hsh0,
          memUpd, hsh0, allocLoop_proj .Global (fun x => x.2.bytes.length) (fun x => x.2.align)
            globUpd shell (fun _ _ _ => rfl) hsh0]
        rfl)]
      refine ⟨_, _, _, _, _, f, _, _, rfl, hstart, fun x hx => ?_, fun x hx => ?_⟩
      swap
      · have hgp0 : ∀ (m : Machine BasicMemory) c mem,
            (fun m : Machine BasicMemory => m.global_ptrs) { m with choices := c, mem := mem } =
              m.global_ptrs := fun _ _ _ => rfl
        obtain ⟨a', k, hlk, -, hk, hfit⟩ := global_contents prog params addrs hl hnd
          (fun y => (globalBytes GP y.2).toArray) x hx
        rw [hGP] at hlk hk
        simp only [allocStep]
        rw [allocLoop_proj .VTable (fun _ => 0) (fun _ => 1) vtUpd (·.global_ptrs) (fun _ _ _ => rfl)
          hgp0, allocLoop_proj .Function (fun _ => 0) (fun _ => 1) fnUpd (·.global_ptrs)
          (fun _ _ _ => rfl) hgp0]
        simp only [Machine.empty] at hGP hlk hk
        rw [show ∀ (m : Machine BasicMemory) arr acc, (memUpd m arr acc).global_ptrs = m.global_ptrs
          from fun _ _ _ => rfl, hGP]
        refine ⟨a', k, hlk, ?_, hfit hF⟩
        have hkl := lt_of_getElem?_some hk
        simp only [AllocList.push, AllocList.ofArray_arr, Array.toList_push]
        rw [allocLoop_arr .VTable (fun _ => 0) (fun _ => 1) vtUpd (fun _ _ _ => rfl) _ _ _ hvl,
          allocLoop_arr .Function (fun _ => 0) (fun _ => 1) fnUpd (fun _ _ _ => rfl) _ _ _ hfl]
        simp only [memUpd, AllocList.ofArray_arr]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), Array.getElem?_toList]
        exact hk
      have hfp0 : ∀ (m : Machine BasicMemory) c mem,
          (fun m : Machine BasicMemory => m.fn_ptrs) { m with choices := c, mem := mem } = m.fn_ptrs :=
        fun _ _ _ => rfl
      simp only [allocStep]
      rw [allocLoop_proj .VTable (fun _ => 0) (fun _ => 1) vtUpd (·.fn_ptrs) (fun _ _ _ => rfl) hfp0]
      have h0 := allocLoop_proj .Global (fun x => x.2.bytes.length) (fun x => x.2.align)
        globUpd (·.fn_ptrs) (fun _ _ _ => rfl) hfp0 prog.globals addrs (Machine.empty prog params)
      exact fnLoop_fnAt _ _ _ hfl (by exact h0) x hx


/-! ### From a well-formed program -/

theorem wf_bind {α β : Type} {x : Except Outcome α} {f : α → Except Outcome β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem forM_ok {α : Type} {f : α → Except Outcome Unit} :
    ∀ {l : List α}, l.forM f = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, x, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    have h' : (f a >>= fun _ => l.forM f) = .ok () := h
    obtain ⟨u, ha, hl⟩ := wf_bind h'
    rcases List.mem_cons.mp hx with rfl | hx
    · cases u; exact ha
    · exact forM_ok hl x hx

theorem ensureWf_ok {b : Bool} {msg : String} (h : ensureWf b msg = .ok ()) : b = true := by
  cases b
  · cases h
  · rfl

theorem unwrapOr_ok {α : Type} {o : Option α} {msg : String} {a : α}
    (h : (unwrapOr msg o : Except Outcome α) = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

theorem key_mem_of_lookup {K V : Type} [BEq K] [LawfulBEq K] {k : K} {v : V} :
    ∀ {m : List (K × V)}, List.lookup k m = some v → k ∈ m.map (·.1)
  | [], h => by cases h
  | (k', v') :: m, h => by
    by_cases hk : k = k'
    · subst hk; exact List.mem_cons_self ..
    · have : (k == k') = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (key_mem_of_lookup h)

/-- What a well-formed program guarantees `init`: the start function exists, uses the C calling
convention, takes no arguments, and returns a 1-ZST; every relocation names a global and fits. -/
theorem check_wf_init (prog : Program) (h : prog.check_wf = .ok ()) :
    (∃ f, prog.functions.get? prog.start = some f ∧ f.calling_convention = .C ∧ f.args = [] ∧
      ∃ rty, f.locals.get? f.ret = some rty ∧ rty.layout T = .Sized 0 1) ∧
    ∀ x ∈ prog.globals, ∀ r ∈ x.2.relocations,
      r.2.name ∈ prog.globals.map (·.1) ∧ r.1 + 8 ≤ x.2.bytes.length := by
  unfold Program.check_wf at h
  obtain ⟨_, -, h⟩ := wf_bind h
  obtain ⟨_, -, h⟩ := wf_bind h
  split at h
  next f hf =>
    obtain ⟨_, h1, h⟩ := wf_bind h
    obtain ⟨rty, h2, h⟩ := wf_bind h
    obtain ⟨_, h3, h⟩ := wf_bind h
    obtain ⟨_, h4, h⟩ := wf_bind h
    refine ⟨⟨f, hf, by simpa using ensureWf_ok h1, by simpa using ensureWf_ok h4, rty,
      unwrapOr_ok h2, by simpa using ensureWf_ok h3⟩, fun x hx r hr => ?_⟩
    have hg := forM_ok h x hx
    obtain ⟨n, g⟩ := x
    obtain ⟨_, hr1, hr2⟩ := wf_bind (forM_ok hg r hr)
    obtain ⟨off, rel⟩ := r
    have hfit := ensureWf_ok hr1
    simp only [Relocation.check_wf] at hr2
    split at hr2
    next g' hg' =>
      refine ⟨key_mem_of_lookup hg', by
        simp only [T, x86_64] at hfit; exact of_decide_eq_true hfit⟩
    next => cases hr2
  next => cases h


/-- `init` of a well-formed program whose globals have distinct names and valid sizes, and whose
start function returns a type ABI-compatible with `()`: the run stops only without behaviour (an
invalid oracle answer), or `InitPost` holds. -/
theorem init_spec_wf (prog : Program) (params : Memory.Params BasicMemory) (o : Oracle)
    (Q : Outcome → Machine BasicMemory → Prop) (hwf : prog.check_wf = .ok ())
    (hgs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true)
    (hnd : (prog.globals.map (·.1)).Nodup)
    (habi : ∀ f, prog.functions.get? prog.start = some f → ∀ rty, f.locals.get? f.ret = some rty →
      check_abi_compatibility unit_type rty = true) :
    AfterStepT (InitPost prog) Q (Machine.init.run' o (Machine.empty prog params)) := by
  obtain ⟨⟨f, hf, hconv, hargs, rty, hret, hlay⟩, hrel⟩ := check_wf_init prog hwf
  exact init_spec prog params o Q hwf hgs hnd hrel f hf rty 0 1 hconv hargs hret
    (fun _ => by simp [Ty.expectSize, hlay, LayoutStrategy.size?, unwrapOr]; rfl)
    (fun _ => by simp [Ty.expectAlign, hlay, LayoutStrategy.align?, unwrapOr]; rfl)
    (by decide) (habi f hf rty hret)

end Init
end MiniRust
