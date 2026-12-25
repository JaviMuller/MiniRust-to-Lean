import MiniRustLean.Entry
import MiniRustCore.Logic.Total
import MiniRustCore.Start.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# `Entry.call` from a summary

VerificationGym's Rust adapter runs `Entry.call` (`Entry.lean`): it builds the machine right
after the `Call` of the entry function (`Entry.begin`), then steps until the function returns
(`Entry.runToReturn`). A proof about the entry function is a summary: `Reaches o I Q m` from that
machine, with `I` the machine right after the return (`MiniRustCore/Logic/Call.lean`, `CallExit`). This module
turns such a summary into a run of `runToReturn` that stops in `I`.

`runToReturn` stops at the first machine whose start thread has one frame left. The summary's
`I` is such a machine (`hI`), and the summary takes no step from a machine with fewer frames
than the machine it starts from (its floor, `ReachesF`), at least two: so the first machine with
one frame that the run meets is in `I`.
-/

namespace MiniRust
namespace Entry
variable {M : Type} [Memory M]

/-- One more unit of fuel: stop if only the start frame is left, else take a step and go on. -/
theorem runToReturn_succ (fuel : Nat) (o : Oracle) (m : Machine M) :
    (runToReturn fuel.succ).run' o m =
      if depth m ≤ 1 then (.ok (), m)
      else match Machine.step.run' o m with
        | (.ok (), m') => (runToReturn fuel).run' o m'
        | (.error e, m') => (.error e, m') := by
  simp only [runToReturn, MachineM.run'_bind, MachineM.run'_get, MachineM.run'_ite,
    MachineM.run'_pure, MachineM.bindK_ok]
  by_cases h : depth m ≤ 1
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rcases Machine.step.run' o m with ⟨⟨⟩ | ⟨⟩, m'⟩ <;>
      simp only [MachineM.bindK_ok, MachineM.bindK_error]

/-- **A summary gives a run of `runToReturn`.** If every run from `m` reaches `I` (or ends with
an outcome `Q` accepts), stepping only from machines with at least `d ≥ 2` frames, and `I` has
one frame left (`hI`), then some fuel makes `runToReturn` stop in `I`, or end with an outcome
accepted by `OutcomeOkT Q`. -/
theorem reaches_runToReturn {o : Oracle} {d : Nat} {I : Machine M → Prop}
    {Q : Outcome → Machine M → Prop} (hI : ∀ m, I m → depth m ≤ 1) (h2 : 2 ≤ d)
    {m : Machine M} (h : ReachesF o d I Q m) :
    ∃ fuel m', ((runToReturn fuel).run' o m = (.ok (), m') ∧ I m') ∨
      (∃ e, (runToReturn fuel).run' o m = (.error e, m') ∧ OutcomeOkT Q e m') := by
  induction h with
  | @here m hm =>
    refine ⟨1, m, Or.inl ⟨?_, hm⟩⟩
    simp only [runToReturn_succ, hI m hm, ite_true]
  | @next m m' hfl hs _ ih =>
    have hd : ¬ depth m ≤ 1 := by omega
    obtain ⟨fuel, m'', hr'⟩ := ih
    refine ⟨fuel + 1, m'', ?_⟩
    simp only [runToReturn_succ, hd, ite_false, hs]
    exact hr'
  | @stop m m' e hfl hs he =>
    have hd : ¬ depth m ≤ 1 := by omega
    refine ⟨1, m', Or.inr ⟨e, ?_, he⟩⟩
    simp only [runToReturn_succ, hd, ite_false, hs]

/-! ## Placing the image: the allocations -/

open Init (allocStep AddrFit) in
/-- The size of a cell of type `ty` (`0` if it has none: `run'_allocCells` asks for one). -/
def cellSize (ty : Ty) : Nat := match sizeAlign ty with | .ok (s, _) => s | .error _ => 0

/-- The alignment of a cell of type `ty`. -/
def cellAlign (ty : Ty) : Nat := match sizeAlign ty with | .ok (_, a) => a | .error _ => 0

open Init (allocStep) in
/-- The machine after `allocCells` placed the cells `cs` at the addresses `as` (the oracle's
answers), and the cells' pointers. -/
def allocCellsM : List (Ty × AllocationKind) → List Int → Machine BasicMemory →
    Machine BasicMemory × List (ThinPointer BasicProvenance)
  | (ty, kind) :: cs, a :: addrs, m =>
    let r := allocCellsM cs addrs (allocStep kind (cellSize ty) (cellAlign ty) a m).1
    (r.1, (allocStep kind (cellSize ty) (cellAlign ty) a m).2 :: r.2)
  | _, _, m => (m, [])

open Init (AddrFit) in
/-- **The addresses `addrs` fit the cells `cells`**: each its cell's size and
alignment, and no two cells overlap. -/
structure CellsFit (cells : List (Ty × AllocationKind)) (addrs : List Int) : Prop where
  fit : List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) cells addrs
  apart : (cells.zip addrs).Pairwise fun (p q : (Ty × AllocationKind) × Int) =>
    (p.2 + (cellSize p.1.1 : Int) ≤ q.2 ∨ q.2 + (cellSize q.1.1 : Int) ≤ p.2) ∧ p.2 ≠ q.2

theorem CellsFit.length_eq {cells : List (Ty × AllocationKind)} {addrs : List Int}
    (h : CellsFit cells addrs) : cells.length = addrs.length := h.fit.length_eq

theorem overlaps_false {al : Allocation} {a : Int} {s : Nat} (h : al.overlaps a s = false) :
    (al.addr + al.size ≤ a ∨ a + s ≤ al.addr) ∧ al.addr ≠ a := by
  unfold Allocation.overlaps at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  split at h
  · exact ⟨by assumption, by simpa using h⟩
  · cases h

open Init (allocStep AddrFit) in
/-- **`allocCells`**: every cell has a size and alignment (`hv`), so either an oracle answer is
not a valid address (`noBehavior`), or every cell is allocated at an address satisfying
`AddrFit`, in order, away from the live allocations and from each other, and the run ends in `allocCellsM`. -/
theorem run'_allocCells (o : Oracle) : ∀ (cs : List (Ty × AllocationKind)),
    (∀ c ∈ cs, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true) →
    ∀ m : Machine BasicMemory,
    (∃ msg m', (allocCells cs).run' o m = (.error (.noBehavior msg), m')) ∨
    ∃ addrs : List Int, addrs.length = cs.length ∧
      (CellsFit cs addrs ∧ ∀ al ∈ m.mem.memory.allocations.arr, al.live = true →
        List.Forall₂ (fun c a => al.overlaps a (cellSize c.1) = false) cs addrs) ∧
      (allocCells cs).run' o m = (.ok (allocCellsM cs addrs m).2, (allocCellsM cs addrs m).1)
  | [], _, m => Or.inr ⟨[], rfl, ⟨⟨.nil, .nil⟩, fun _ _ _ => .nil⟩, rfl⟩
  | (ty, kind) :: cs, hv, m => by
    obtain ⟨s, a, hsa, hvs⟩ := hv (ty, kind) (List.mem_cons_self ..)
    have hs : cellSize ty = s := by simp only [cellSize, hsa]
    have ha : cellAlign ty = a := by simp only [cellAlign, hsa]
    have ih := run'_allocCells o cs (fun c hc => hv c (List.mem_cons_of_mem _ hc))
    simp only [allocCells, MachineM.run'_bind, MachineM.run'_liftResult, hsa, MachineM.bindK_ok,
      MiniRust.run'_memAllocate_basic, hvs, Bool.true_eq_false, ↓reduceIte, MachineM.run'_pick]
    generalize o.pick m.choices (BasicMemory.allocDistr T a) (m.mem.memory.allocHint a)
      (BasicMemory.allocPred T m.mem.memory s a) = x
    split
    · rename_i hp
      simp only [Bool.and_eq_true, MiniRust.allocPred_eq_true] at hp
      have hfit : AddrFit s a x := ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
      simp only [MachineM.bindK_ok]
      rcases ih (allocStep kind s a x m).1 with ⟨msg, m', h⟩ | ⟨addrs, hl, ⟨hF, hO⟩, h⟩
      · refine Or.inl ⟨msg, m', ?_⟩
        simp only [allocStep] at h
        rw [h]; rfl
      · have hnew := hO ⟨Array.replicate s .Uninit, x, a, kind, true, ()⟩
          (by simp [allocStep, AllocList.push]) rfl
        refine Or.inr ⟨x :: addrs, by simp [hl],
          ⟨⟨List.Forall₂.cons (by rw [hs, ha]; exact hfit) hF.fit, ?_⟩,
            fun al hal hlive => .cons ?_ ?_⟩, ?_⟩
        · rw [List.zip_cons_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, hF.apart⟩
          have := overlaps_false ((List.forall₂_iff_zip.mp hnew).2 hq)
          simpa only [Allocation.size, Array.size_replicate, hs] using this
        · have hno := hp.2.2.2.2
          simp only [noOverlap, Bool.not_eq_true', Array.any_eq_false, Bool.and_eq_true, not_and,
            Bool.not_eq_true] at hno
          obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hal
          rw [hs]; exact hno i hi hlive
        · exact hO al (by simp [allocStep, AllocList.push, hal]) hlive
        simp only [allocStep] at h
        simp only [allocCellsM, hs, ha, allocStep, h, MachineM.bindK_ok, MachineM.run'_pure]
    · simp only [MachineM.bindK_error]
      exact Or.inl ⟨_, _, rfl⟩

/-! ## Placing the image: the stores -/

/-- The machine `m` after a store of `bytes` that fills the allocation `k` at `a` (`alloc`):
its data, and the store in the access log. -/
def storedM (m : Machine BasicMemory) (k : Nat) (a : Int) (alloc : Allocation)
    (bytes : List (AbstractByte BasicProvenance)) : Machine BasicMemory :=
  let allocs := m.mem.memory.allocations.set k { alloc with data := bytes.toArray }
  let acc : Access := { ty := .Store, atomicity := .None, addr := a, len := bytes.toArray.size }
  { m with mem := { memory := { allocations := allocs }, accesses := m.mem.accesses ++ [acc] } }

/-- Setting an allocation to itself changes nothing. -/
theorem AllocList.set_self (l : AllocList Unit Unit) (k : Nat) (alloc : Allocation)
    (hk : l.arr[k]? = some alloc) : l.set k alloc = l := by
  have hlt : k < l.arr.size := (Array.getElem?_eq_some_iff.mp hk).1
  have he : l.arr[k] = alloc := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
  have hs : l.arr.setIfInBounds k l.arr[k] = l.arr := by simp [Array.setIfInBounds, hlt]
  rw [AllocList.set, Array.set!_eq_setIfInBounds, ← he, hs, ← AllocList.eq_ofArray]

/-- **A typed store that fills a whole allocation**: a well-formed value (`check_value`) whose
encoding `bytes` is as long as the live allocation `k` it is stored at the start of (aligned)
becomes that allocation's data, and the store is logged. An empty encoding (a zero-sized type)
changes no data. -/
theorem run'_typed_store_whole (o : Oracle) (m : Machine BasicMemory) (k : Nat) (a : Int)
    (al : Nat) (alloc : Allocation) (v : Val BasicMemory) (ty : Ty)
    (bytes : List (AbstractByte BasicProvenance))
    (hk : m.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (haddr : alloc.addr = a) (hsz : alloc.data.size = bytes.length)
    (hal : Align.isAligned al a = true) (hc : m.check_value v ty = .ok ())
    (he : ty.encode v = .ok bytes) :
    (Machine.typed_store ⟨a, some (⟨k⟩, ())⟩ v ty al .None).run' o m =
      (.ok (), storedM m k a alloc bytes) := by
  simp only [Machine.typed_store, MachineM.run'_bind, MachineM.run'_get, MachineM.bindK_ok, hc,
    MachineM.run'_liftResult, he, Machine.run'_memStore, basicMemory_store]
  rcases Nat.eq_zero_or_pos bytes.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0
    subst h0
    erw [Init.store_empty _ _ _ hal]
    have hd : ({ alloc with data := #[] } : Allocation) = alloc := by
      have : alloc.data = #[] := Array.eq_empty_of_size_eq_zero (by simpa using hsz)
      cases alloc; simp_all
    simp only [storedM, List.toArray, hd, AllocList.set_self _ k alloc hk, MachineM.mapK_mk]
  · rw [Init.store_whole _ k a al alloc _ hk hlive haddr (by simp [hsz]) (by simp; omega) hal]
    rfl

/-! ## What `check_value` reads: stores that keep sizes do not change it -/

/-- A store that keeps an allocation's size does not change `check_ptr`: it reads only the
allocations' addresses, sizes and liveness. -/
theorem check_ptr_set_data (mem : BasicMemory) (k : Nat) (alloc : Allocation)
    (d : Array (AbstractByte BasicProvenance)) (hk : mem.allocations.arr[k]? = some alloc)
    (hd : d.size = alloc.data.size) (p : ThinPointer BasicProvenance) (n : Size) :
    BasicMemory.check_ptr { allocations := mem.allocations.set k { alloc with data := d } } p n =
      mem.check_ptr p n := by
  unfold BasicMemory.check_ptr
  rcases p with ⟨addr, _ | ⟨id, pe⟩⟩
  · rfl
  · simp only [AllocList.set, AllocList.ofArray_arr]
    by_cases hi : id.id = k
    · subst hi
      have hlt : id.id < mem.allocations.arr.size := (Array.getElem?_eq_some_iff.mp hk).1
      have hs : ({ alloc with data := d } : Allocation).size = alloc.size := hd
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt, hk, hs]
    · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hi)]

theorem dereferenceable_set_data (mem : BasicMemory) (k : Nat) (alloc : Allocation)
    (d : Array (AbstractByte BasicProvenance)) (hk : mem.allocations.arr[k]? = some alloc)
    (hd : d.size = alloc.data.size) :
    Memory.dereferenceable (M := BasicMemory)
        { allocations := mem.allocations.set k { alloc with data := d } } =
      Memory.dereferenceable (M := BasicMemory) mem := by
  funext p n
  simp only [basicMemory_dereferenceable, check_ptr_set_data mem k alloc d hk hd]

/-- `forIn` over a list with bodies that agree on its elements. -/
theorem forIn_congr_mem {m : Type → Type} [Monad m] {α β : Type} :
    ∀ (l : List α) (b : β) (f g : α → β → m (ForInStep β)), (∀ a ∈ l, f a = g a) →
      forIn l b f = forIn l b g
  | [], _, _, _, _ => rfl
  | a :: l, b, f, g, h => by
    simp only [List.forIn_cons, h a (List.mem_cons_self ..),
      forIn_congr_mem l _ f g (fun x hx => h x (List.mem_cons_of_mem _ hx))]

section congr
variable {M : Type} [Memory M] (m m' : Machine M) (hprog : m'.prog = m.prog)
  (hvt : m'.vtable_ptrs = m.vtable_ptrs)
  (hdr : Memory.dereferenceable m'.mem.memory = Memory.dereferenceable m.mem.memory)
include hprog hvt

theorem vtable_from_ptr_congr : m'.vtable_from_ptr = m.vtable_from_ptr := by
  funext p; simp only [Machine.vtable_from_ptr, hprog, hvt]

theorem vtable_lookup_congr : m'.vtable_lookup = m.vtable_lookup := by
  funext p; simp only [Machine.vtable_lookup, hprog, hvt]

theorem compute_size_and_align_congr :
    m'.compute_size_and_align = m.compute_size_and_align := by
  funext l md
  induction l generalizing md with
  | Tuple head tail ih =>
    cases md <;> simp only [Machine.compute_size_and_align, ih]
  | _ => cases md <;> (try cases ‹PointerMeta _›) <;>
      simp only [Machine.compute_size_and_align, vtable_lookup_congr m m' hprog hvt]

theorem check_ptr_metadata_congr : m'.check_ptr_metadata = m.check_ptr_metadata := by
  funext md k
  unfold Machine.check_ptr_metadata
  simp only [vtable_from_ptr_congr m m' hprog hvt]

include hdr in
theorem check_ptr_congr : m'.check_ptr = m.check_ptr := by
  funext p ty
  simp only [Machine.check_ptr, check_ptr_metadata_congr m m' hprog hvt, Machine.compute_size,
    Machine.compute_align, compute_size_and_align_congr m m' hprog hvt,
    vtable_from_ptr_congr m m' hprog hvt, ConcurrentMemory.dereferenceable, hdr]

include hdr in
/-- **`check_value` reads only the program, the vtable pointers and `dereferenceable`**: two
machines that agree on them agree on it (e.g. before and after a store that keeps sizes). -/
theorem check_value_congr : ∀ v ty, m'.check_value v ty = m.check_value v ty := by
  intro v ty
  induction v, ty using Machine.check_value.induct m with
  | case3 ptr pty => simp only [Machine.check_value, check_ptr_congr m m' hprog hvt hdr]
  | case5 vals fields hl uf hu ih =>
    simp only [Machine.check_value, hu]
    rw [forIn_congr_mem _ _ _ (fun x _ => do m.check_value x.1 x.2.1.2; pure (ForInStep.yield PUnit.unit))]
    rintro ⟨val, ⟨⟨o, ty⟩, hm⟩⟩ _
    funext _
    simp only [ih val o ty hm]
  | case6 vals elem count ih =>
    simp only [Machine.check_value]
    rw [forIn_congr_mem _ _ _ (fun val _ => do m.check_value val elem; pure (ForInStep.yield PUnit.unit))]
    intro val _; funext _
    simp only [ih val]
  | case8 d data variants dty dsc sz al ty tg hm hf ih =>
    simp only [Machine.check_value, hf, ih]
  | case4 vals fields hl uf hu ih => simp only [Machine.check_value, hu, ite_true]; rfl
  | _ => simp_all only [Machine.check_value]

end congr

/-! ## Placing the image: all stores -/

/-- One cell as `storeCells` stores it: its type and kind, the allocation `k` at address `a`
that holds it, its value, and the value's encoding. -/
structure CellStore where
  ty : Ty
  kind : AllocationKind
  k : Nat
  a : Int
  v : Val BasicMemory
  bytes : List (AbstractByte BasicProvenance)

/-- What `storeCells` needs of a cell in the machine `m`: its allocation is live at `a` and as
long as the encoding, `a` is aligned for the type, the value is well-formed and encodes to
`bytes`. -/
def CellStore.Ok (m : Machine BasicMemory) (c : CellStore) : Prop :=
  ∃ alloc, m.mem.memory.allocations.arr[c.k]? = some alloc ∧ alloc.live = true ∧
    alloc.addr = c.a ∧ alloc.data.size = c.bytes.length ∧
    (∃ s al, sizeAlign c.ty = .ok (s, al) ∧ Align.isAligned al c.a = true) ∧
    m.check_value c.v c.ty = .ok () ∧ c.ty.encode c.v = .ok c.bytes

/-- The machine `m` after storing `bytes` at the start of allocation `k` (at `a`). -/
def storedAt (m : Machine BasicMemory) (k : Nat) (a : Int)
    (bytes : List (AbstractByte BasicProvenance)) : Machine BasicMemory :=
  match m.mem.memory.allocations.arr[k]? with
  | some alloc => storedM m k a alloc bytes
  | none => m

/-- The machine after `storeCells` stored the cells `cs`, in order. -/
def storeCellsM : List CellStore → Machine BasicMemory → Machine BasicMemory
  | [], m => m
  | c :: cs, m => storeCellsM cs (storedAt m c.k c.a c.bytes)

/-- A store keeps every cell's requirements: the other allocations are unchanged, the stored one
keeps its size, and `check_value` does not read data (`check_value_congr`). -/
theorem CellStore.Ok.storedM {m : Machine BasicMemory} {k : Nat} {a : Int} {alloc : Allocation}
    {bytes : List (AbstractByte BasicProvenance)} (hk : m.mem.memory.allocations.arr[k]? = some alloc)
    (hsz : alloc.data.size = bytes.length) {c : CellStore} (hc : c.Ok m) (hne : c.k ≠ k) :
    c.Ok (storedM m k a alloc bytes) := by
  obtain ⟨al, hal, hlive, haddr, hs, hsa, hcv, he⟩ := hc
  have hlt : k < m.mem.memory.allocations.arr.size := (Array.getElem?_eq_some_iff.mp hk).1
  refine ⟨al, ?_, hlive, haddr, hs, hsa, ?_, he⟩
  · simp only [Entry.storedM, AllocList.set, AllocList.ofArray_arr, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_ne (Ne.symm hne), hal]
  · rw [check_value_congr m (Entry.storedM m k a alloc bytes) rfl rfl
      (dereferenceable_set_data _ k alloc _ hk (by simp [hsz]))]
    exact hcv

/-- **`storeCells`**: cells in distinct allocations (`hk`), each satisfying `CellStore.Ok`,
are stored in order, ending in `storeCellsM`. -/
theorem run'_storeCells (o : Oracle) : ∀ (cs : List CellStore) (m : Machine BasicMemory),
    (cs.map (·.k)).Nodup → (∀ c ∈ cs, c.Ok m) →
    (storeCells (cs.map fun c => (c.ty, c.kind)) (cs.map fun c => ⟨c.a, some (⟨c.k⟩, ())⟩)
        (cs.map (·.v))).run' o m = (.ok (), storeCellsM cs m)
  | [], m, _, _ => rfl
  | c :: cs, m, hnd, hok => by
    obtain ⟨alloc, hk, hlive, haddr, hsz, ⟨s, al, hsa, hal⟩, hcv, he⟩ := hok c (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.map_cons, storeCells, MachineM.run'_bind, MachineM.run'_liftResult, hsa,
      MachineM.bindK_ok]
    rw [run'_typed_store_whole o m c.k c.a al alloc c.v c.ty c.bytes hk hlive haddr hsz hal hcv he,
      MachineM.bindK_ok]
    rw [run'_storeCells o cs _ hnd.2 (fun c' hc' => (hok c' (List.mem_cons_of_mem _ hc')).storedM hk hsz
      (fun h => hnd.1 ⟨c', hc', h⟩))]
    simp only [storeCellsM, storedAt, hk]

/-! ## Placing the image: allocations, then stores -/

/-- The allocations `allocCells` appends for the cells `cs` at the addresses `addrs`. -/
def cellAllocs : List (Ty × AllocationKind) → List Int → List Allocation
  | (ty, kind) :: cs, a :: addrs =>
    { addr := a, align := cellAlign ty, kind, live := true,
      data := Array.replicate (cellSize ty) .Uninit, extra := () } :: cellAllocs cs addrs
  | _, _ => []

/-- The pointers `allocCells` returns: the address of each cell, with the provenance of its
allocation (numbered from `n`). -/
def cellPtrs (n : Nat) : List Int → List (ThinPointer BasicProvenance)
  | [] => []
  | a :: addrs => ⟨a, some (⟨n⟩, ())⟩ :: cellPtrs (n + 1) addrs

/-- The machine `m` with the cells' allocations appended, one oracle choice per cell. -/
def allocatedM (m : Machine BasicMemory) (cs : List (Ty × AllocationKind)) (addrs : List Int) :
    Machine BasicMemory :=
  let allocs := AllocList.ofArray (m.mem.memory.allocations.arr ++ (cellAllocs cs addrs).toArray)
  { m with choices := m.choices + cs.length, mem := { m.mem with memory := { allocations := allocs } } }

open Init (allocStep) in
/-- **`allocCellsM` in closed form**: the cells' allocations appended to the machine's, one oracle
choice per cell, and their pointers. -/
theorem allocCellsM_eq : ∀ (cs : List (Ty × AllocationKind)) (addrs : List Int)
    (m : Machine BasicMemory), addrs.length = cs.length →
    allocCellsM cs addrs m = (allocatedM m cs addrs, cellPtrs m.mem.memory.allocations.arr.size addrs)
  | [], [], m, _ => by
    simp only [allocCellsM, allocatedM, cellAllocs, cellPtrs, List.length_nil, Nat.add_zero,
      List.toArray, Array.append_empty, ← AllocList.eq_ofArray]
  | (ty, kind) :: cs, a :: addrs, m, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [allocCellsM, allocCellsM_eq cs addrs _ hl, allocatedM, allocStep, AllocList.push,
      AllocList.ofArray_arr, Array.size_push, cellAllocs, cellPtrs, List.length_cons]
    refine Prod.ext ?_ rfl
    have h : ∀ (arr : Array Allocation) (x : Allocation) (l : List Allocation),
        arr.push x ++ l.toArray = arr ++ (x :: l).toArray := by intros; simp
    simp only [h, Nat.add_assoc, Nat.add_comm 1 cs.length]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

/-- The encoding of `v` at `ty` (empty if it has none: `run'_place` asks for one). -/
def encBytes (ty : Ty) (v : Val BasicMemory) : List (AbstractByte BasicProvenance) :=
  match ty.encode v with | .ok bs => bs | .error _ => []

/-- The cells as `storeCells` stores them after `allocCells`: allocation `n + i` holds cell `i`. -/
def placedCells (n : Nat) : List (Ty × AllocationKind) → List Int → List (Val BasicMemory) →
    List CellStore
  | (ty, kind) :: cs, a :: addrs, v :: vs =>
    ⟨ty, kind, n, a, v, encBytes ty v⟩ :: placedCells (n + 1) cs addrs vs
  | _, _, _ => []

/-- What `run'_place` asks of the values: each is well-formed in the machine `M` and encodes to
as many bytes as its cell has. -/
def ValuesOk (M : Machine BasicMemory) (cells : List (Ty × AllocationKind))
    (vs : List (Val BasicMemory)) : Prop :=
  List.Forall₂ (fun c v => M.check_value v c.1 = .ok () ∧
    ∃ bs, c.1.encode v = .ok bs ∧ bs.length = cellSize c.1) cells vs

open Init (AddrFit) in
theorem placedCells_ok (M : Machine BasicMemory) : ∀ (cells : List (Ty × AllocationKind))
    (addrs : List Int) (vs : List (Val BasicMemory)) (n : Nat),
    (∀ i, M.mem.memory.allocations.arr[n + i]? = (cellAllocs cells addrs)[i]?) →
    (∀ c ∈ cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true) →
    List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) cells addrs →
    ValuesOk M cells vs → ∀ c ∈ placedCells n cells addrs vs, c.Ok M
  | (ty, kind) :: cs, a :: addrs, v :: vs, n, harr, hv, .cons hfit hF, .cons ⟨hcv, bs, he, hl⟩ hV => by
    intro c hc
    simp only [placedCells, List.mem_cons] at hc
    rcases hc with rfl | hc
    · obtain ⟨s, al, hsa, -⟩ := hv (ty, kind) (List.mem_cons_self ..)
      have hal : cellAlign ty = al := by simp only [cellAlign, hsa]
      have hs : cellSize ty = s := by simp only [cellSize, hsa]
      have h0 := harr 0
      simp only [Nat.add_zero, cellAllocs, List.getElem?_cons_zero] at h0
      refine ⟨_, h0, rfl, rfl, ?_, ⟨s, al, hsa, ?_⟩, hcv, ?_⟩
      · simp only [Array.size_replicate, encBytes, he, hl]
      · rw [← hal]; exact hfit.2.1
      · simp only [encBytes, he]
    · refine placedCells_ok M cs addrs vs (n + 1) (fun i => ?_)
        (fun c hc => hv c (List.mem_cons_of_mem _ hc)) hF hV c hc
      have := harr (i + 1)
      simp only [cellAllocs, List.getElem?_cons_succ] at this
      rw [← this, Nat.add_right_comm, Nat.add_assoc]
  | [], _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _ => by
    intro c hc; simp [placedCells] at hc

theorem placedCells_maps : ∀ (n : Nat) (cells : List (Ty × AllocationKind)) (addrs : List Int)
    (vs : List (Val BasicMemory)), addrs.length = cells.length → vs.length = cells.length →
    (placedCells n cells addrs vs).map (fun c => (c.ty, c.kind)) = cells ∧
    (placedCells n cells addrs vs).map (fun c => (⟨c.a, some (⟨c.k⟩, ())⟩ : ThinPointer BasicProvenance)) =
      cellPtrs n addrs ∧
    (placedCells n cells addrs vs).map (·.v) = vs ∧
    (placedCells n cells addrs vs).map (·.k) = List.range' n cells.length
  | _, [], [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n, (ty, kind) :: cs, a :: addrs, v :: vs, ha, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hv
    obtain ⟨h1, h2, h3, h4⟩ := placedCells_maps (n + 1) cs addrs vs ha hv
    simp only [placedCells, List.map_cons, h1, h2, h3, h4, cellPtrs, List.length_cons,
      List.range'_succ, and_self]
  | _, [], _ :: _, _, ha, _ | _, _ :: _, [], _, ha, _ => by simp at ha
  | _, [], [], _ :: _, _, hv | _, _ :: _, _ :: _, [], _, hv => by simp at hv

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length h]

open Init (AddrFit) in
/-- **`place`**: every cell has a size and alignment (`hv`). Either an oracle answer is not a
valid address (`noBehavior`), or the cells get addresses satisfying `AddrFit` and, provided the
image's values for those addresses are well-formed and as long as their cells (`hc`, asked for
every choice of addresses), `place` allocates them (`allocatedM`), stores the values in order
(`storeCellsM`) and returns the cells' pointers. -/
theorem run'_place (o : Oracle) (img : Image BasicMemory) (m : Machine BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hc : ∀ addrs : List Int, addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      ValuesOk (allocatedM m img.cells addrs) img.cells
        (img.contents (cellPtrs m.mem.memory.allocations.arr.size addrs))) :
    (∃ msg m', (place img).run' o m = (.error (.noBehavior msg), m')) ∨
    ∃ addrs : List Int, addrs.length = img.cells.length ∧
      CellsFit img.cells addrs ∧
      let n := m.mem.memory.allocations.arr.size
      (place img).run' o m = (.ok (cellPtrs n addrs),
        storeCellsM (placedCells n img.cells addrs (img.contents (cellPtrs n addrs)))
          (allocatedM m img.cells addrs)) := by
  simp only [place, MachineM.run'_bind]
  rcases run'_allocCells o img.cells hv m with ⟨msg, m', h⟩ | ⟨addrs, hl, ⟨hF, -⟩, h⟩
  · exact Or.inl ⟨msg, m', by rw [h]; rfl⟩
  refine Or.inr ⟨addrs, hl, hF, ?_⟩
  rw [h, MachineM.bindK_ok, allocCellsM_eq _ _ _ hl]
  simp only
  generalize hn : m.mem.memory.allocations.arr.size = n
  have hV := hc addrs hl hF
  rw [hn] at hV
  have hvl : (img.contents (cellPtrs n addrs)).length = img.cells.length :=
    (forall₂_length hV).symm
  obtain ⟨h1, h2, h3, h4⟩ := placedCells_maps n img.cells addrs _ hl hvl
  have hst := run'_storeCells o (placedCells n img.cells addrs (img.contents (cellPtrs n addrs)))
    (allocatedM m img.cells addrs) (by rw [h4]; exact List.nodup_range' ..)
    (placedCells_ok _ img.cells addrs _ n (fun i => by
      simp only [allocatedM, AllocList.ofArray_arr, ← hn]
      rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_toArray])
      hv hF.fit hV)
  rw [h1, h2, h3] at hst
  rw [hst, MachineM.bindK_ok]
  rfl

/-! ## The call: the callee's frame -/

/-- A type with a size and alignment has them whatever the message (`storage_live` and
`create_frame` use their own messages). -/
theorem sizeAlign_ok {ty : Ty} {s a : Nat} (h : sizeAlign ty = .ok (s, a)) :
    (∀ msg, ty.expectSize msg = .ok s) ∧ (∀ msg, ty.expectAlign msg = .ok a) := by
  unfold sizeAlign Ty.expectSize Ty.expectAlign unwrapOr at *
  revert h
  cases (ty.layout T).size? <;> cases (ty.layout T).align? <;> intro h <;>
    simp_all [bind, Except.bind, pure, Except.pure, specPanic, throwThe, MonadExceptOf.throw]

/-- `storage_live` of a local that is not live yet: one stack allocation of its type, added to the
frame's locals. -/
theorem run'_storage_live_fresh (o : Oracle) (m : Machine BasicMemory)
    (frame : StackFrame BasicMemory) (l : LocalName) (ty : Ty) {s a : Nat}
    (hty : frame.func.locals.get? l = some ty) (hsa : sizeAlign ty = .ok (s, a))
    (hnone : frame.locals.get? l = none) :
    (Machine.storage_live frame l).run' o m =
      MachineM.bindK ((Machine.memAllocate .Stack s a).run' o m)
        (fun p m' => (.ok { frame with locals := frame.locals.insert l p }, m')) := by
  obtain ⟨hs, ha⟩ := sizeAlign_ok hsa
  simp only [Machine.storage_live, Machine.storage_dead, MachineM.run'_bind, unwrapOr, hty,
    MachineM.run'_liftResult, hs, ha, hnone, MachineM.run'_pure, MachineM.bindK_ok]

/-- **`create_frame`'s loop of `storage_live` over fresh, distinct locals** with types `lts`:
it allocates as `allocCells` does for the locals' types, and adds each local with its pointer, in
order, to the frame. -/
theorem run'_storageLiveLoop (o : Oracle) : ∀ (lts : List (LocalName × Ty))
    (frame : StackFrame BasicMemory) (m : Machine BasicMemory),
    (∀ p ∈ lts, frame.func.locals.get? p.1 = some p.2 ∧ ∃ s a, sizeAlign p.2 = .ok (s, a)) →
    (lts.map Prod.fst).Nodup → (∀ p ∈ lts, frame.locals.get? p.1 = none) →
    (forIn (lts.map Prod.fst) frame fun l fr => do
        let x ← Machine.storage_live fr l
        pure (ForInStep.yield x)).run' o m =
      MachineM.bindK ((allocCells (lts.map fun p => (p.2, .Stack))).run' o m)
        (fun ps m' => (.ok { frame with locals := frame.locals ++ (lts.map Prod.fst).zip ps }, m'))
  | [], frame, m, _, _, _ => by
    simp only [List.map_nil, MachineM.run'_forIn_nil, allocCells, MachineM.run'_pure,
      MachineM.bindK_ok, List.zip_nil_left, List.append_nil]
  | (l, ty) :: lts, frame, m, hty, hnd, hnone => by
    obtain ⟨hl, s, a, hsa⟩ := hty (l, ty) (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hn := hnone (l, ty) (List.mem_cons_self ..)
    simp only [List.map_cons, MachineM.run'_forIn_cons, MachineM.run'_bind, MachineM.run'_pure,
      run'_storage_live_fresh o m frame l ty hl hsa hn, allocCells, MachineM.run'_liftResult, hsa,
      MachineM.bindK_ok]
    rcases hm : (Machine.memAllocate .Stack s a).run' o m with ⟨_ | p, m'⟩
    · rfl
    · simp only [MachineM.bindK_ok]
      have hins : frame.locals.insert l p = frame.locals ++ [(l, p)] := by
        simp only [Map.get?] at hn
        simp [Map.insert, Map.contains, hn]
      have hnone' : ∀ q ∈ lts, ({ frame with locals := frame.locals ++ [(l, p)] } :
          StackFrame BasicMemory).locals.get? q.1 = none := by
        intro q hq
        have hq' := hnone q (List.mem_cons_of_mem _ hq)
        have hne : q.1 ≠ l := fun h => hnd.1 ⟨q, hq, h⟩
        have hb : (q.1 == l) = false := by simp [hne]
        simp only [Map.get?] at hq' ⊢
        rw [List.lookup_append, hq']
        simp [List.lookup, hb]
      rw [hins, run'_storageLiveLoop o lts { frame with locals := frame.locals ++ [(l, p)] } m'
        (fun q hq => hty q (List.mem_cons_of_mem _ hq)) hnd.2 hnone']
      generalize (allocCells (lts.map fun p => (p.2, AllocationKind.Stack))).run' o m' = r
      rcases r with ⟨_ | ps, m''⟩
      · rfl
      · simp only [MachineM.bindK_ok, List.zip_cons_cons, List.append_assoc, List.singleton_append]

/-- **A loop of stores** (`create_frame`'s argument loop): each iteration stores the cell
`cell x` (`hf`, given its requirements), the cells' allocations are distinct, and every cell's
requirements hold at the start; the loop ends in `storeCellsM`. -/
theorem run'_storeLoop {γ : Type} (o : Oracle) (cell : γ → CellStore)
    (f : γ → PUnit → MachineM BasicMemory (ForInStep PUnit)) :
    ∀ (l : List γ) (m : Machine BasicMemory),
    (∀ x ∈ l, ∀ m, (cell x).Ok m →
      (f x PUnit.unit).run' o m =
        (.ok (.yield PUnit.unit), storedAt m (cell x).k (cell x).a (cell x).bytes)) →
    (l.map fun x => (cell x).k).Nodup → (∀ x ∈ l, (cell x).Ok m) →
    (forIn l PUnit.unit f).run' o m = (.ok PUnit.unit, storeCellsM (l.map cell) m)
  | [], _, _, _, _ => rfl
  | x :: l, m, hf, hnd, hok => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨alloc, hk, -, -, hsz, -⟩ := hok x (List.mem_cons_self ..)
    rw [MachineM.run'_forIn_cons, hf x (List.mem_cons_self ..) m (hok x (List.mem_cons_self ..)),
      MachineM.bindK_ok]
    simp only [storedAt, hk]
    rw [run'_storeLoop o cell f l _ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hnd.2
      (fun y hy => (hok y (List.mem_cons_of_mem _ hy)).storedM hk hsz
        (fun h => hnd.1 ⟨y, hy, h⟩))]
    simp only [List.map_cons, storeCellsM, storedAt, hk]


/-- In the locals `names` zipped with their pointers, each name finds the pointer of its cell. -/
theorem lookup_cellPtrs : ∀ (names : List LocalName) (n : Nat) (cells : List (Ty × AllocationKind))
    (addrs : List Int) (vs : List (Val BasicMemory)), names.Nodup →
    ∀ p ∈ names.zip (placedCells n cells addrs vs),
      List.lookup p.1 (names.zip (cellPtrs n addrs)) = some ⟨p.2.a, some (⟨p.2.k⟩, ())⟩
  | [], _, _, _, _, _, p, hp => by simp at hp
  | l :: names, n, (ty, kind) :: cs, a :: addrs, v :: vs, hnd, p, hp => by
    simp only [placedCells, List.zip_cons_cons, List.mem_cons] at hp
    simp only [List.nodup_cons] at hnd
    rcases hp with rfl | hp
    · simp [List.zip_cons_cons, cellPtrs]
    · have hne : p.1 ≠ l := fun h => hnd.1 (h ▸ (List.of_mem_zip hp).1)
      have hb : (p.1 == l) = false := by simp [hne]
      simp only [cellPtrs, List.zip_cons_cons, List.lookup, hb]
      exact lookup_cellPtrs names (n + 1) cs addrs vs hnd.2 p hp
  | _ :: _, _, [], _, _, _, p, hp | _ :: _, _, _ :: _, [], _, _, p, hp
  | _ :: _, _, _ :: _, _ :: _, [], _, p, hp => by simp [placedCells] at hp

/-- `forIn` over a mapped list, under `run'`. -/
theorem run'_forIn_map {α γ β : Type} (o : Oracle) (g : α → γ)
    (f : γ → β → MachineM BasicMemory (ForInStep β)) :
    ∀ (l : List α) (b : β) (m : Machine BasicMemory),
      (forIn (l.map g) b f).run' o m = (forIn l b fun a y => f (g a) y).run' o m
  | [], _, _ => rfl
  | a :: l, b, m => by
    simp only [List.map_cons, MachineM.run'_forIn_cons]
    rcases (f (g a) b).run' o m with ⟨_ | (_ | b'), m'⟩
    · rfl
    · rfl
    · simp only [MachineM.bindK_ok]; exact run'_forIn_map o g f l b' m'

/-- The argument list `create_frame` loops over, as the argument locals zipped with their
cells. -/
theorem argList_eq : ∀ (lts : List (LocalName × Ty)) (vs : List (Val BasicMemory)) (addrs : List Int)
    (n : Nat), vs.length = lts.length → addrs.length = lts.length →
    ((lts.map Prod.fst).zip (placedCells n (lts.map fun p => (p.2, .Stack)) addrs vs)).map
        (fun q => (q.1, (q.2.v, q.2.ty))) = (lts.map Prod.fst).zip (vs.zip (lts.map Prod.snd)) ∧
    ((lts.map Prod.fst).zip (placedCells n (lts.map fun p => (p.2, .Stack)) addrs vs)).map
        Prod.snd = placedCells n (lts.map fun p => (p.2, .Stack)) addrs vs
  | [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | p :: lts, v :: vs, a :: addrs, n, hv, ha => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hv ha
    obtain ⟨h1, h2⟩ := argList_eq lts vs addrs (n + 1) hv ha
    simp only [List.map_cons, placedCells, List.zip_cons_cons, h1, h2, and_self]
  | [], _ :: _, _, _, hv, _ | _ :: _, [], _, _, hv, _ => by simp at hv
  | [], [], _ :: _, _, _, ha | _ :: _, _ :: _, [], _, _, ha => by simp at ha

/-- Each argument local with its cell: the cell has the local's type. -/
theorem argList_mem : ∀ (lts : List (LocalName × Ty)) (vs : List (Val BasicMemory))
    (addrs : List Int) (n : Nat),
    ∀ q ∈ (lts.map Prod.fst).zip (placedCells n (lts.map fun p => (p.2, .Stack)) addrs vs),
      (q.1, q.2.ty) ∈ lts ∧ q.2.kind = .Stack ∧ q.2.bytes = encBytes q.2.ty q.2.v
  | p :: lts, v :: vs, a :: addrs, n, q, hq => by
    simp only [List.map_cons, placedCells, List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := argList_mem lts vs addrs (n + 1) q hq
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
  | [], _, _, _, q, hq | _ :: _, [], _, _, q, hq | _ :: _, _ :: _, [], _, q, hq => by
    simp [placedCells] at hq

/-- The cells of the callee's locals: the return local's, then the arguments'. -/
def localCells (rty : Ty) (lts : List (LocalName × Ty)) : List (Ty × AllocationKind) :=
  (rty, .Stack) :: lts.map fun p => (p.2, .Stack)

open Init (AddrFit) in
/-- **`create_frame`** for a callee with return local of type `rty` and argument locals `lts`
(distinct, sized, ABI-compatible with themselves), called with the values `vs` at the
arguments' own types: either an oracle answer is not a valid address (`noBehavior`), or its
locals get addresses satisfying `AddrFit` and, provided the values are well-formed for those
addresses (`hc`), the frame has every local live and each argument stored in its local. -/
theorem run'_create_frame (o : Oracle) (m : Machine BasicMemory) (func : Function)
    (spa : StackPopAction BasicMemory) (rty : Ty) (lts : List (LocalName × Ty))
    (vs : List (Val BasicMemory))
    (hargs : func.args = lts.map Prod.fst) (hret : func.locals.get? func.ret = some rty)
    (hnd : (func.ret :: lts.map Prod.fst).Nodup)
    (hv : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hlts : ∀ p ∈ lts, func.locals.get? p.1 = some p.2)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (hvl : vs.length = lts.length)
    (hc : ∀ addrs : List Int, addrs.length = lts.length + 1 →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs →
      ValuesOk (allocatedM m (localCells rty lts) addrs) (lts.map fun p => (p.2, .Stack)) vs) :
    (∃ msg m', (Machine.create_frame func spa func.calling_convention rty
        (vs.zip (lts.map Prod.snd))).run' o m = (.error (.noBehavior msg), m')) ∨
    ∃ addrs : List Int, addrs.length = lts.length + 1 ∧
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs ∧
      let n := m.mem.memory.allocations.arr.size
      (Machine.create_frame func spa func.calling_convention rty (vs.zip (lts.map Prod.snd))).run' o m =
        (.ok { func, locals := (func.ret :: lts.map Prod.fst).zip (cellPtrs n addrs),
               stack_pop_action := spa, next_block := func.start, next_stmt := 0,
               extra := Memory.new_call },
         storeCellsM (placedCells (n + 1) (lts.map fun p => (p.2, .Stack)) addrs.tail vs)
           (allocatedM m (localCells rty lts) addrs)) := by
  -- the return local and the argument locals: one `storage_live` loop
  have hloop := run'_storageLiveLoop o ((func.ret, rty) :: lts)
    { func, locals := [], stack_pop_action := spa, next_block := func.start, next_stmt := 0,
      extra := Memory.new_call } m
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hret, (hv _ (List.mem_cons_self ..)).imp fun _ ⟨a, h, _⟩ => ⟨a, h⟩⟩
      · exact ⟨hlts p hp, (hv (p.2, .Stack) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))).imp
          fun _ ⟨a, h, _⟩ => ⟨a, h⟩⟩)
    (by simpa using hnd) (fun p _ => rfl)
  simp only [List.map_cons, MachineM.run'_forIn_cons, MachineM.run'_bind, MachineM.run'_pure] at hloop
  have hv' : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true := hv
  unfold Machine.create_frame
  simp only [MachineM.run'_bind, hargs]
  rcases hsl : (Machine.storage_live
      { func, locals := [], stack_pop_action := spa, next_block := func.start, next_stmt := 0,
        extra := Memory.new_call } func.ret).run' o m with ⟨_ | fr1, m1⟩
  · -- the return local's allocation failed: so did `allocCells`'s first one
    simp only [hsl, MachineM.bindK_error] at hloop ⊢
    rcases run'_allocCells o (localCells rty lts) hv' m with ⟨msg, m', h⟩ | ⟨addrs, -, -, h⟩
    · simp only [localCells] at h
      rw [h, MachineM.bindK_error] at hloop
      cases hloop
      exact Or.inl ⟨msg, _, rfl⟩
    · simp only [localCells] at h
      rw [h, MachineM.bindK_ok] at hloop
      cases hloop
  simp only [hsl, MachineM.bindK_ok] at hloop ⊢
  rw [hloop]
  rcases run'_allocCells o (localCells rty lts) hv' m with ⟨msg, m', h⟩ | ⟨addrs, hl, ⟨⟨hF, -⟩, -⟩, h⟩
  · simp only [localCells] at h
    rw [h, MachineM.bindK_error]
    exact Or.inl ⟨msg, m', rfl⟩
  refine Or.inr ⟨addrs, by simpa [localCells] using hl, hF, ?_⟩
  simp only [localCells] at h
  rw [h, MachineM.bindK_ok, MachineM.bindK_ok]
  rw [show ((rty, AllocationKind.Stack) :: lts.map fun p => (p.2, AllocationKind.Stack)) =
    localCells rty lts from rfl, allocCellsM_eq _ _ _ hl]
  simp only [List.nil_append]
  have hra : check_abi_compatibility rty rty = true := habi _ (List.mem_cons_self ..)
  have hlen : ((lts.map Prod.fst).length != (vs.zip (lts.map Prod.snd)).length) = false := by
    simp [hvl]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, MachineM.run'_bind, unwrapOr, hret,
    MachineM.run'_pure, MachineM.bindK_ok, hra, Bool.not_true, hlen, MachineM.run'_ite]
  -- the argument loop: one store per argument, into its local
  obtain ⟨a0, addrs', rfl⟩ : ∃ a0 addrs', addrs = a0 :: addrs' := by
    cases addrs with
    | nil => simp [localCells] at hl
    | cons a0 addrs' => exact ⟨a0, addrs', rfl⟩
  simp only [localCells, List.length_cons, List.length_map, Nat.add_right_cancel_iff] at hl
  generalize hn : m.mem.memory.allocations.arr.size = n
  have hF' := hF
  simp only [localCells] at hF'
  obtain ⟨-, hFt⟩ := List.forall₂_cons.mp hF'
  have hV := hc (a0 :: addrs') (by simp [hl]) hF
  obtain ⟨hA1, hA2⟩ := argList_eq lts vs addrs' (n + 1) hvl hl
  rw [← hA1, run'_forIn_map]
  set M := allocatedM m (localCells rty lts) (a0 :: addrs')
  set placed := placedCells (n + 1) (lts.map fun p => (p.2, .Stack)) addrs' vs
  have hok : ∀ c ∈ placed, c.Ok M := placedCells_ok M _ addrs' vs (n + 1)
    (fun i => by
      simp only [M, allocatedM, AllocList.ofArray_arr, localCells, cellAllocs, ← hn]
      rw [Array.getElem?_append_right (by omega), show m.mem.memory.allocations.arr.size + 1 + i -
        m.mem.memory.allocations.arr.size = i + 1 by omega, List.getElem?_toArray,
        List.getElem?_cons_succ])
    (fun c hc' => hv c (List.mem_cons_of_mem _ hc')) hFt hV
  have hnd' : (lts.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
  rw [run'_storeLoop o Prod.snd _ _ M (fun q hq m' hq' => ?_)
    (by rw [show (fun x : LocalName × CellStore => x.2.k) = (·.k) ∘ Prod.snd from rfl,
          ← List.map_map, hA2, (placedCells_maps (n + 1) _ addrs' vs (by simpa using hl)
          (by simpa using hvl)).2.2.2]
        exact List.nodup_range' ..)
    (fun q hq => hok q.2 (List.of_mem_zip hq).2), MachineM.bindK_ok, hA2]
  · rfl
  -- one iteration
  obtain ⟨hmem, -, hbytes⟩ := argList_mem lts vs addrs' (n + 1) q hq
  have hlook := lookup_cellPtrs (lts.map Prod.fst) (n + 1) _ addrs' vs hnd' q hq
  have hne : q.1 ≠ func.ret := fun h =>
    (List.nodup_cons.mp hnd).1 (h ▸ List.mem_map_of_mem hmem)
  have hb : (q.1 == func.ret) = false := by simp [hne]
  obtain ⟨s, al, hsa, -⟩ := hv (q.2.ty, .Stack) (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
  have habq : check_abi_compatibility q.2.ty q.2.ty = true :=
    habi _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem))
  obtain ⟨alloc, hk, hlive, haddr, hsz, ⟨s', al', hsa', hal⟩, hcv, he⟩ := hq'
  rw [hsa] at hsa'
  cases hsa'
  have hty : List.lookup q.1 func.locals = some q.2.ty := hlts _ hmem
  simp only [hty, MachineM.run'_bind, MachineM.run'_pure, MachineM.bindK_ok, habq,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineM.run'_liftResult, (sizeAlign_ok hsa).2,
    Map.get?, cellPtrs, List.zip_cons_cons, List.lookup, hb, hlook, MachineM.run'_tryCatch]
  rw [run'_typed_store_whole o m' q.2.k q.2.a al alloc q.2.v q.2.ty q.2.bytes hk hlive haddr hsz hal
    hcv he, MachineM.catchK_ok, MachineM.bindK_ok]
  simp only [storedAt, hk]

/-! ## The placed cells on a `soloMachine` -/

/-- A cell's allocation after its store: its value's bytes. -/
def filledAlloc (c : CellStore) : Allocation :=
  { addr := c.a, align := cellAlign c.ty, kind := c.kind, live := true, data := c.bytes.toArray,
    extra := () }

/-- The accesses the stores of the cells `cs` log, in order. -/
def storeLog (cs : List CellStore) : List Access :=
  cs.map fun c => { ty := .Store, atomicity := .None, addr := c.a, len := c.bytes.toArray.size }

theorem toArray_set! {α : Type} (l : List α) (k : Nat) (x : α) :
    l.toArray.set! k x = (l.set k x).toArray := by
  simp [Array.set!_eq_setIfInBounds]

/-- **Allocating the cells** on a `soloMachine` appends their allocations. -/
theorem allocatedM_solo (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (allocs : List Allocation) (acc : List Access) (stack : List (StackFrame BasicMemory))
    (out : String) (c : Nat) (cells : List (Ty × AllocationKind)) (addrs : List Int) :
    allocatedM (soloMachine prog gp fp vp allocs acc stack out c) cells addrs =
      soloMachine prog gp fp vp (allocs ++ cellAllocs cells addrs) acc stack out (c + cells.length) := by
  simp only [allocatedM, soloMachine, AllocList.ofArray_arr, List.append_toArray]

/-- **Storing the cells** on a `soloMachine` whose last allocations are theirs (`cellAllocs`)
fills each with its value's bytes, and logs the stores. -/
theorem storeCellsM_solo (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (stack : List (StackFrame BasicMemory)) (out : String) (c : Nat) :
    ∀ (cells : List (Ty × AllocationKind)) (addrs : List Int) (vs : List (Val BasicMemory))
      (pre : List Allocation) (acc : List Access),
    addrs.length = cells.length → vs.length = cells.length →
    storeCellsM (placedCells pre.length cells addrs vs)
        (soloMachine prog gp fp vp (pre ++ cellAllocs cells addrs) acc stack out c) =
      soloMachine prog gp fp vp (pre ++ (placedCells pre.length cells addrs vs).map filledAlloc)
        (acc ++ storeLog (placedCells pre.length cells addrs vs)) stack out c
  | [], [], [], pre, acc, _, _ => by
    simp [placedCells, cellAllocs, storeCellsM, storeLog]
  | (ty, kind) :: cs, a :: addrs, v :: vs, pre, acc, ha, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hv
    let A0 : Allocation := { addr := a, align := cellAlign ty, kind, live := true,
                             data := Array.replicate (cellSize ty) .Uninit, extra := () }
    let C0 : CellStore := ⟨ty, kind, pre.length, a, v, encBytes ty v⟩
    have hk : (soloMachine prog gp fp vp (pre ++ cellAllocs ((ty, kind) :: cs) (a :: addrs)) acc
        stack out c).mem.memory.allocations.arr[pre.length]? = some A0 := by
      simp [soloMachine, cellAllocs, A0]
    have hst : storedM (soloMachine prog gp fp vp (pre ++ cellAllocs ((ty, kind) :: cs) (a :: addrs))
          acc stack out c) pre.length a A0 (encBytes ty v) =
        soloMachine prog gp fp vp ((pre ++ [filledAlloc C0]) ++ cellAllocs cs addrs)
          (acc ++ storeLog [C0]) stack out c := by
      simp only [storedM, soloMachine, cellAllocs, AllocList.set, AllocList.ofArray_arr, toArray_set!,
        List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc,
        List.singleton_append]
      rfl
    have := storeCellsM_solo prog gp fp vp stack out c cs addrs vs (pre ++ [filledAlloc C0])
      (acc ++ storeLog [C0]) ha hv
    simp only [List.length_append, List.length_singleton] at this
    simp only [placedCells, storeCellsM, storedAt, hk]
    rw [hst, this]
    simp only [storeLog, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, C0]
  | [], _ :: _, _, _, _, ha, _ | _ :: _, [], _, _, _, ha, _ => by simp at ha
  | [], [], _ :: _, _, _, _, hv | _ :: _, _ :: _, [], _, _, _, hv => by simp at hv

/-! ## The call of the entry function -/

/-- The argument types `begin` reads: those of the argument locals. -/
theorem run'_argTys (o : Oracle) (fe : Function) (msg : String) :
    ∀ (lts : List (LocalName × Ty)), (∀ p ∈ lts, fe.locals.get? p.1 = some p.2) →
    ∀ m : Machine BasicMemory,
    (((lts.map Prod.fst).mapM fun a => unwrapOr msg (fe.locals.get? a)) :
        MachineM BasicMemory (List Ty)).run' o m = (.ok (lts.map Prod.snd), m)
  | [], _, _ => rfl
  | p :: lts, h, m => by
    simp only [List.map_cons, MachineM.run'_mapM_cons,
      run'_argTys o fe msg lts (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [unwrapOr, h p (List.mem_cons_self ..)]
    rfl

/-- **`startCall`** on a single thread whose current frame is at a `Call`: that call's calling
convention, next block and unwind block. -/
theorem run'_startCall (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation) (acc : List Access)
    (fr : StackFrame BasicMemory) (frs : List (StackFrame BasicMemory)) (out : String) (c : Nat)
    (blk : BasicBlock) (hb : fr.func.blocks.get? fr.next_block = some blk)
    (callee : ValueExpr) (conv : CallingConvention) (args : List ArgumentExpr) (ret : PlaceExpr)
    (next unwind : Option BbName) (ht : blk.terminator = .Call callee conv args ret next unwind) :
    (startCall (M := BasicMemory)).run' o (soloMachine prog gp fp vp allocs acc (fr :: frs) out c) =
      (.ok (conv, next, unwind), soloMachine prog gp fp vp allocs acc (fr :: frs) out c) := by
  simp only [startCall, Machine.getCurFrame, Machine.curFrame, MachineM.run'_bind, MachineM.run'_get,
    MachineM.bindK_ok, MachineM.run'_liftResult, soloMachine, Machine.activeThread]
  simp only [List.getElem?_cons_zero, Thread.curFrame, bind, Except.bind, pure, Except.pure,
    MachineM.bindK_ok, unwrapOr, hb]
  rw [show ∀ mm, MachineM.run' (M := BasicMemory) (ReaderT.pure blk) o mm = (.ok blk, mm) from
    fun _ => rfl, MachineM.bindK_ok]
  simp only [ht]
  rfl

/-- **`pushFrame`** on a single thread. -/
theorem run'_pushFrame_solo (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation) (acc : List Access)
    (frs : List (StackFrame BasicMemory)) (out : String) (c : Nat) (fr : StackFrame BasicMemory) :
    (Machine.pushFrame fr).run' o (soloMachine prog gp fp vp allocs acc frs out c) =
      (.ok (), soloMachine prog gp fp vp allocs acc (fr :: frs) out c) := by
  simp only [Machine.pushFrame, Machine.mutateActiveThread, MachineM.run'_bind, MachineM.run'_get,
    MachineM.bindK_ok, MachineM.run'_liftResult, soloMachine, Machine.activeThread,
    List.getElem?_cons_zero, MachineM.run'_set]
  rfl

/-- One `memAllocate` is `allocCells` of one cell. -/
theorem run'_memAllocate_cell (o : Oracle) (m : Machine BasicMemory) (ty : Ty) (kind : AllocationKind)
    {s a : Nat} (hsa : sizeAlign ty = .ok (s, a)) :
    (Machine.memAllocate kind s a).run' o m =
      MachineM.bindK ((allocCells [(ty, kind)]).run' o m) (fun ps m' => (.ok ps.head!, m')) := by
  simp only [allocCells, MachineM.run'_bind, MachineM.run'_liftResult, hsa, MachineM.bindK_ok,
    MachineM.run'_pure]
  rcases (Machine.memAllocate kind s a).run' o m with ⟨_ | p, m'⟩ <;> rfl

/-- The entry function's frame, right after the call: its locals at their pointers, returning to
the start function's `next`/`unwind` blocks with the return value at `ret`. -/
def entryFrame (fe : Function) (lts : List (LocalName × Ty)) (n : Nat) (addrs : List Int)
    (next unwind : Option BbName) (ret : ThinPointer BasicProvenance) : StackFrame BasicMemory :=
  { func := fe, locals := (fe.ret :: lts.map Prod.fst).zip (cellPtrs n addrs),
    stack_pop_action := .BackToCaller next unwind ret, next_block := fe.start, next_stmt := 0,
    extra := Memory.new_call }

open Init (AddrFit startFrame) in
/-- **`begin`**, after `Machine.init` left the machine `InitPost` describes (`hinit`): the start
function `f` at a `Call` (`hb`, `ht`) with the entry function's calling convention. Either an
oracle answer is not a valid address (`noBehavior`), or the image's cells, the return value and
the entry function's locals get addresses satisfying `AddrFit` and, provided the values are
well-formed for them (`hc₁`, `hc₂`), the machine is a `soloMachine`: the cells hold their
values, the return value's allocation and the entry function's locals follow, its arguments
stored in them, and the entry function's frame is on top of the start function's. -/
theorem run'_begin (o : Oracle) (prog : Program) (params : Memory.Params BasicMemory)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation) (acc : List Access)
    (f : Function) (p : ThinPointer BasicProvenance) (c : Nat)
    (hinit : Machine.init.run' o (Machine.empty prog params) =
      (.ok (), soloMachine prog gp fp vp allocs acc [startFrame f p] "" c))
    (blk : BasicBlock) (hb : f.blocks.get? f.start = some blk)
    (callee : ValueExpr) (conv : CallingConvention) (cargs : List ArgumentExpr) (cret : PlaceExpr)
    (next unwind : Option BbName) (ht : blk.terminator = .Call callee conv cargs cret next unwind)
    (entry : FnName) (fe : Function) (hfe : prog.functions.get? entry = some fe)
    (hconv : conv = fe.calling_convention)
    (rty : Ty) (hret : fe.locals.get? fe.ret = some rty) (lts : List (LocalName × Ty))
    (hargs : fe.args = lts.map Prod.fst) (hlts : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2)
    (hnd : (fe.ret :: lts.map Prod.fst).Nodup)
    (hloc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (img : Image BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hal : ∀ ps, (img.args ps).length = lts.length)
    (hc₁ : ∀ addrs : List Int, addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame f p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs)))
    (hc₂ : ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame f p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs))) :
    (∃ msg m', (begin entry img).run' o (Machine.empty prog params) = (.error (.noBehavior msg), m')) ∨
    ∃ (addrs : List Int) (ra : Int) (addrs' : List Int),
      CellsFit img.cells addrs ∧
      AddrFit (cellSize rty) (cellAlign rty) ra ∧
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' ∧
      let ps := cellPtrs allocs.length addrs
      let P := placedCells allocs.length img.cells addrs (img.contents ps)
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      let retp : ThinPointer BasicProvenance := ⟨ra, some (⟨allocs₁.length - 1⟩, ())⟩
      let P' := placedCells (allocs₁.length + 1) (lts.map fun q => (q.2, .Stack)) addrs'.tail
        (img.args ps)
      (begin entry img).run' o (Machine.empty prog params) =
        (.ok (ps, retp),
         soloMachine prog gp fp vp
           (allocs₁ ++ cellAllocs [(rty, .Stack)] (addrs'.take 1) ++ P'.map filledAlloc)
           (acc ++ storeLog P ++ storeLog P')
           [entryFrame fe lts allocs₁.length addrs' next unwind retp, startFrame f p] ""
           (c + img.cells.length + 1 + (lts.length + 1))) := by
  unfold begin
  simp only [MachineM.run'_bind, hinit, MachineM.bindK_ok]
  have hsz : (soloMachine prog gp fp vp allocs acc [startFrame f p] "" c).mem.memory.allocations.arr.size =
      allocs.length := by simp [soloMachine]
  -- the image's cells
  rcases run'_place o img (soloMachine prog gp fp vp allocs acc [startFrame f p] "" c) hv
      (fun addrs hl hF => by rw [allocatedM_solo, hsz]; exact hc₁ addrs hl hF)
    with ⟨msg, m', h⟩ | ⟨addrs, hl, hF, h⟩
  · left; refine ⟨msg, m', ?_⟩; rw [h, MachineM.bindK_error]
  simp only [hsz] at h
  rw [allocatedM_solo, storeCellsM_solo _ _ _ _ _ _ _ _ _ _ _ _ hl
    (by rw [forall₂_length (hc₁ addrs hl hF)]) ] at h
  rw [h, MachineM.bindK_ok]
  simp only [MachineM.run'_get, MachineM.bindK_ok]
  have hprog : ∀ al ac st out ch, (soloMachine prog gp fp vp al ac st out ch).prog = prog :=
    fun _ _ _ _ _ => rfl
  obtain ⟨sr, ar, hsar, hvr⟩ := hloc (rty, .Stack) (List.mem_cons_self ..)
  have hus : ∀ {α : Type} (msg : String) (x : α),
      (unwrapOr msg (some x) : MachineM BasicMemory α) = pure x := fun _ _ => rfl
  simp only [hprog, hfe, hret, hus, MachineM.run'_pure, MachineM.bindK_ok,
    MachineM.run'_liftResult, hsar]
  -- the return value's allocation
  set M₁ := soloMachine prog gp fp vp
    (allocs ++ List.map filledAlloc (placedCells allocs.length img.cells addrs
      (img.contents (cellPtrs allocs.length addrs))))
    (acc ++ storeLog (placedCells allocs.length img.cells addrs
      (img.contents (cellPtrs allocs.length addrs)))) [startFrame f p] "" (c + img.cells.length)
    with hM₁
  rw [run'_memAllocate_cell o M₁ rty .Stack hsar]
  rcases run'_allocCells o [(rty, .Stack)] (fun c hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact ⟨sr, ar, hsar, hvr⟩) M₁
    with ⟨msg, m', h'⟩ | ⟨ras, hrl, ⟨⟨hrF, -⟩, -⟩, h'⟩
  · left; refine ⟨msg, m', ?_⟩; rw [h', MachineM.bindK_error, MachineM.bindK_error]
  obtain ⟨ra, rfl⟩ : ∃ ra, ras = [ra] := by
    cases ras with
    | nil => simp at hrl
    | cons ra t => cases t with
      | nil => exact ⟨ra, rfl⟩
      | cons _ _ => simp at hrl
  rw [h', MachineM.bindK_ok, MachineM.bindK_ok, allocCellsM_eq _ _ _ hrl, hM₁, allocatedM_solo]
  -- the argument types, their number, the start function's call
  rw [hargs, run'_argTys o fe _ lts hlts, MachineM.bindK_ok]
  have hn : ((img.args (cellPtrs allocs.length addrs)).length != (lts.map Prod.snd).length) = false := by
    simp [hal]
  simp only [hn, Bool.false_eq_true, ↓reduceIte, MachineM.run'_bind]
  rw [run'_startCall o prog gp fp vp _ _ (startFrame f p) [] "" _ blk hb callee conv cargs cret next
    unwind ht, MachineM.bindK_ok]
  -- the call: the entry function's frame, then pushed
  have hsz₁ : ∀ al ac st out ch, (soloMachine prog gp fp vp al ac st out ch).mem.memory.allocations.arr.size =
      al.length := by intros; simp [soloMachine]
  simp only [hsz₁, List.length_singleton, Machine.eval_call, MachineM.run'_bind, hconv]
  set P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
  set allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra] with hallocs₁
  have hlen₁ : (allocs ++ P.map filledAlloc).length + 1 = allocs₁.length := by
    simp [hallocs₁, cellAllocs]; omega
  set retp : ThinPointer BasicProvenance := ⟨ra, some (⟨allocs₁.length - 1⟩, ())⟩
  have hretp : (cellPtrs (allocs ++ P.map filledAlloc).length [ra]).head! = retp := by
    show (⟨ra, some (⟨(allocs ++ P.map filledAlloc).length⟩, ())⟩ : ThinPointer BasicProvenance) = retp
    simp only [retp, ← hlen₁, Nat.add_sub_cancel]
  rw [hretp]
  rcases run'_create_frame o (soloMachine prog gp fp vp allocs₁ (acc ++ storeLog P) [startFrame f p] ""
      (c + img.cells.length + 1)) fe (.BackToCaller next unwind retp) rty lts
      (img.args (cellPtrs allocs.length addrs)) hargs hret hnd hloc hlts habi (hal _)
      (fun addrs' hl' hF' => by
        rw [allocatedM_solo, show (localCells rty lts).length = lts.length + 1 by simp [localCells]]
        exact hc₂ addrs ra addrs' hl hF (List.forall₂_cons.mp hrF).1 hF')
    with ⟨msg, m', h''⟩ | ⟨addrs', hl', hF', h''⟩
  · left; refine ⟨msg, m', ?_⟩
    rw [h'', MachineM.bindK_error, MachineM.bindK_error]
  right
  refine ⟨addrs, ra, addrs', hF, (List.forall₂_cons.mp hrF).1, hF', ?_⟩
  obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, addrs' = a0 :: rest := by
    cases addrs' with
    | nil => simp at hl'
    | cons a0 rest => exact ⟨a0, rest, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl'
  simp only [hsz₁] at h''
  rw [h'', MachineM.bindK_ok, allocatedM_solo]
  have hsplit : allocs₁ ++ cellAllocs (localCells rty lts) (a0 :: rest) =
      (allocs₁ ++ cellAllocs [(rty, .Stack)] [a0]) ++
        cellAllocs (lts.map fun q => (q.2, .Stack)) rest := by
    simp [localCells, cellAllocs]
  have hlen₂ : (allocs₁ ++ cellAllocs [(rty, .Stack)] [a0]).length = allocs₁.length + 1 := by
    simp [cellAllocs]
  rw [hsplit, List.tail_cons, ← hlen₂, storeCellsM_solo _ _ _ _ _ _ _ _ _ _ _ _ (by simpa using hl')
    (by simp [hal]), run'_pushFrame_solo, MachineM.bindK_ok, MachineM.run'_pure]
  simp only [hlen₂, entryFrame, List.take_succ_cons, List.take_zero, List.append_assoc,
    localCells, List.length_cons, List.length_map]
  simp only [retp, hallocs₁, P, List.append_assoc]

open Init (startFrame) in
/-- What `begin` returns, and its machine, for the addresses `addrs` (the image's cells), `ra`
(the return value) and `addrs'` (the entry function's locals): `run'_begin`'s conclusion. -/
def beginResult (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (allocs : List Allocation) (acc : List Access) (f : Function) (p : ThinPointer BasicProvenance)
    (c : Nat) (next unwind : Option BbName) (fe : Function) (rty : Ty) (lts : List (LocalName × Ty))
    (img : Image BasicMemory) (addrs : List Int) (ra : Int) (addrs' : List Int) :
    (List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance) × Machine BasicMemory :=
  let ps := cellPtrs allocs.length addrs
  let P := placedCells allocs.length img.cells addrs (img.contents ps)
  let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
  let retp : ThinPointer BasicProvenance := ⟨ra, some (⟨allocs₁.length - 1⟩, ())⟩
  let P' := placedCells (allocs₁.length + 1) (lts.map fun q => (q.2, .Stack)) addrs'.tail (img.args ps)
  ((ps, retp),
   soloMachine prog gp fp vp (allocs₁ ++ cellAllocs [(rty, .Stack)] (addrs'.take 1) ++ P'.map filledAlloc)
     (acc ++ storeLog P ++ storeLog P')
     [entryFrame fe lts allocs₁.length addrs' next unwind retp, startFrame f p] ""
     (c + img.cells.length + 1 + (lts.length + 1)))

open Init (AddrFit startFrame) in
/-- **The call of the entry function** (`Entry.call`), from a summary of the entry function: under
`run'_begin`'s hypotheses, if from every machine `begin` may end in the run reaches `I r` (a
machine where the entry function has returned: `hI`) or stops with an outcome `Q r`
accepts, then for some fuel `call` either stops because an oracle answer is not a valid address,
returns `r` in a machine satisfying `I r`, or stops with an outcome `Q r` accepts. -/
theorem call_spec (o : Oracle) (prog : Program) (params : Memory.Params BasicMemory)
    (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (allocs : List Allocation) (acc : List Access)
    (f : Function) (p : ThinPointer BasicProvenance) (c : Nat)
    (hinit : Machine.init.run' o (Machine.empty prog params) =
      (.ok (), soloMachine prog gp fp vp allocs acc [startFrame f p] "" c))
    (blk : BasicBlock) (hb : f.blocks.get? f.start = some blk)
    (callee : ValueExpr) (conv : CallingConvention) (cargs : List ArgumentExpr) (cret : PlaceExpr)
    (next unwind : Option BbName) (ht : blk.terminator = .Call callee conv cargs cret next unwind)
    (entry : FnName) (fe : Function) (hfe : prog.functions.get? entry = some fe)
    (hconv : conv = fe.calling_convention)
    (rty : Ty) (hret : fe.locals.get? fe.ret = some rty) (lts : List (LocalName × Ty))
    (hargs : fe.args = lts.map Prod.fst) (hlts : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2)
    (hnd : (fe.ret :: lts.map Prod.fst).Nodup)
    (hloc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (img : Image BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hal : ∀ ps, (img.args ps).length = lts.length)
    (hc₁ : ∀ addrs : List Int, addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame f p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs)))
    (hc₂ : ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame f p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs)))
    (I : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance → Machine BasicMemory → Prop)
    (Q : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance → Outcome →
      Machine BasicMemory → Prop)
    (hI : ∀ r m, I r m → depth m ≤ 1)
    (hsum : ∀ (addrs : List Int) (ra : Int) (addrs' : List Int),
      CellsFit img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let r := beginResult prog gp fp vp allocs acc f p c next unwind fe rty lts img addrs ra addrs'
      Reaches o (I r.1) (Q r.1) r.2) :
    ∃ fuel, (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧ I r m') ∨
      (∃ r e m', call BasicMemory params prog entry img o fuel = (.error e, m') ∧ OutcomeOkT (Q r) e m') := by
  have hcall : ∀ fuel, call BasicMemory params prog entry img o fuel =
      MachineM.bindK ((begin entry img).run' o (Machine.empty prog params)) (fun r m =>
        MachineM.bindK ((runToReturn fuel).run' o m) (fun _ m' => (.ok r, m'))) := by
    intro fuel
    show MachineM.run' _ o _ = _
    simp only [MachineM.run'_bind, MachineM.run'_pure]
  rcases run'_begin o prog params gp fp vp allocs acc f p c hinit blk hb callee conv cargs cret next
      unwind ht entry fe hfe hconv rty hret lts hargs hlts hnd hloc habi img hv hal hc₁ hc₂
    with ⟨msg, m', h⟩ | ⟨addrs, ra, addrs', hF, hra, hF', h⟩
  · exact ⟨0, Or.inl ⟨msg, m', by rw [hcall, h, MachineM.bindK_error]⟩⟩
  have hR := hsum addrs ra addrs' hF hra hF'
  simp only [beginResult] at hR
  obtain ⟨fuel, m'', hok | ⟨e, herr, hQ⟩⟩ :=
    reaches_runToReturn (hI _) (by rw [depth_soloMachine]; simp) hR
  · exact ⟨fuel, Or.inr (Or.inl ⟨_, m'', by rw [hcall, h, MachineM.bindK_ok, hok.1, MachineM.bindK_ok],
      hok.2⟩)⟩
  · exact ⟨fuel, Or.inr (Or.inr ⟨_, e, m'', by rw [hcall, h, MachineM.bindK_ok, herr,
      MachineM.bindK_error], hQ⟩)⟩

/-! ## Scalar values (the adapter's `int` and `bool` layouts) -/

theorem Endianness.encode_length {e : Endianness} {s : Signedness} {size : Size} {i : Int}
    {data : List UInt8} (h : e.encode s size i = some data) : data.length = size := by
  unfold Endianness.encode at h
  split at h
  · simp at h
  · cases e <;> simp only [Option.some.injEq] at h <;> subst h <;> simp

theorem cellSize_int (it : IntType) : cellSize (.Int it) = it.size := by
  simp [cellSize, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

theorem cellSize_bool : cellSize .Bool = 1 := by
  simp [cellSize, sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
    LayoutStrategy.align?, unwrapOr]
  rfl

/-- An integer value its type can represent is well-formed, and encodes to its type's size. -/
theorem valueOk_int (M : Machine BasicMemory) (it : IntType) (i : Int)
    (h : it.can_represent i = true) :
    M.check_value (.Int i) (.Int it) = .ok () ∧
      ∃ bs, (Ty.Int it).encode (P := BasicProvenance) (.Int i) = .ok bs ∧ bs.length = cellSize (.Int it) := by
  refine ⟨by simp [Machine.check_value, h, ensureElseUB]; rfl, ?_⟩
  have hb : Int.inBounds i it.signed it.size = true := h
  obtain ⟨data, hd⟩ : ∃ data, T.ENDIANNESS.encode it.signed it.size i = some data := by
    unfold Endianness.encode; simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false]; exact ⟨_, rfl⟩
  refine ⟨data.map (AbstractByte.Init · none), ?_, ?_⟩
  · simp [Ty.encode, encodeInt, hd, unwrapOr]; rfl
  · rw [List.length_map, Endianness.encode_length hd, cellSize_int]

/-- A boolean value is well-formed and encodes to one byte. -/
theorem valueOk_bool (M : Machine BasicMemory) (b : Bool) :
    M.check_value (.Bool b) .Bool = .ok () ∧
      ∃ bs, Ty.Bool.encode (P := BasicProvenance) (.Bool b) = .ok bs ∧ bs.length = cellSize .Bool := by
  refine ⟨by simp [Machine.check_value]; rfl, [.Init (if b then 1 else 0) none], by simp [Ty.encode]; rfl, ?_⟩
  rw [cellSize_bool]; rfl

/-! ## Reading the results -/

/-- The big-endian bytes of `x` in `k` bytes, folded back as `decode` does: `a` shifted in front. -/
theorem foldl_beBytes (x : Nat) : ∀ (k : Nat) (a : Int),
    ((List.range k).reverse.map (fun j => UInt8.ofNat ((x >>> (j * 8)) % 256))).foldl
      (fun acc b => acc * 256 + (b.toNat : Int)) a = a * 256 ^ k + ((x % 256 ^ k : Nat) : Int)
  | 0, a => by simp
  | k + 1, a => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons, foldl_beBytes x k]
    have hb : (UInt8.ofNat ((x >>> (k * 8)) % 256)).toNat = x / 256 ^ k % 256 := by
      rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide),
        show 2 ^ (k * 8) = 256 ^ k by rw [Nat.mul_comm, Nat.pow_mul]]
    rw [hb]
    have hmod : x % 256 ^ (k + 1) = x / 256 ^ k % 256 * 256 ^ k + x % 256 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm]
      omega
    rw [hmod]; push_cast; rw [Int.pow_succ]; ring

/-- **Decoding an encoded integer gives it back** (little endian, as on the target), for every
integer type of non-zero size. -/
theorem decode_encode {s : Signedness} {n : Size} {v : Int} {data : List UInt8} (hn : 0 < n)
    (h : Endianness.LittleEndian.encode s n v = some data) :
    Endianness.LittleEndian.decode s data = v := by
  unfold Endianness.encode at h
  split at h
  · simp at h
  rename_i hb
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have hm : (2 : Int) ^ Size.bits (k + 1) = 256 ^ (k + 1) := by
    simp only [Size.bits]; rw [Nat.mul_comm, pow_mul]; norm_num
  have hm0 : (0 : Int) < 256 ^ (k + 1) := by positivity
  set u : Nat := (v % (2 : Int) ^ Size.bits (k + 1)).toNat with hu
  have hu' : (u : Int) = v % 256 ^ (k + 1) := by
    rw [hu, hm, Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')]
  have hult : (u : Int) < 256 ^ (k + 1) := by rw [hu']; exact Int.emod_lt_of_pos _ hm0
  have hpk : (0 : Int) < 256 ^ k := by positivity
  have hpk' : (256 : Int) ^ (k + 1) = 256 * 256 ^ k := by rw [pow_succ]; ring
  have hb' : (UInt8.ofNat ((u >>> (k * 8)) % 256)).toNat = u / 256 ^ k % 256 := by
    rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (by decide),
      show 2 ^ (k * 8) = 256 ^ k by rw [Nat.mul_comm, Nat.pow_mul]]
  have hcast : ((u / 256 ^ k : Nat) : Int) = (u : Int) / 256 ^ k := by push_cast; rfl
  have hlt : u / 256 ^ k < 256 := by
    have h1 : (u : Int) / 256 ^ k < 256 := by
      rw [Int.ediv_lt_iff_lt_mul hpk]; linarith
    omega
  have hfold := foldl_beBytes u k
  simp only [Endianness.decode, List.reverse_reverse, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons]
  rw [hfold, hb', Nat.mod_eq_of_lt hlt]
  have hmodk : ((u % 256 ^ k : Nat) : Int) = (u : Int) % 256 ^ k := by push_cast; rfl
  have hsplit : (u : Int) = (u : Int) / 256 ^ k * 256 ^ k + (u : Int) % 256 ^ k := by
    have := Int.emod_add_ediv_mul (u : Int) (256 ^ k); linarith
  simp only [Int.inBounds, Int.bringInBounds, beq_iff_eq] at hb
  rw [hm, ← hu'] at hb
  rw [hmodk]
  cases s with
  | Unsigned =>
    simp only at hb ⊢
    rw [hcast]; linarith
  | Signed =>
    simp only at hb ⊢
    have h2 : (256 : Int) ^ (k + 1) / 2 = 128 * 256 ^ k := by rw [hpk']; omega
    rw [h2] at hb
    have hq : (128 ≤ u / 256 ^ k) ↔ (128 * 256 ^ k ≤ (u : Int)) := by
      constructor
      · intro hq
        have h3 : (128 : Int) ≤ (u : Int) / 256 ^ k := by omega
        have := Int.ediv_mul_le (u : Int) hpk.ne'
        nlinarith
      · intro hq
        have : (128 : Int) ≤ (u : Int) / 256 ^ k := by
          rw [Int.le_ediv_iff_mul_le hpk]; linarith
        omega
    by_cases hc : 128 * 256 ^ k ≤ (u : Int)
    · have hc' : u / 256 ^ k ≥ 128 := hq.mpr hc
      simp only [hc', hc, ite_true] at hb ⊢
      rw [hcast]; rw [hpk'] at hb; linarith
    · have hc' : ¬ (u / 256 ^ k ≥ 128) := fun h => hc (hq.mp h)
      simp only [hc', hc, ite_false] at hb ⊢
      rw [hcast]; linarith

/-- `read` of an integer at the start of a live allocation holding its encoding. -/
theorem read_int (m : Machine BasicMemory) (o : Oracle) (k : Nat) (alloc : Allocation)
    (it : IntType) (v : Int) (bs : List (AbstractByte BasicProvenance))
    (hk : m.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hal : Align.isAligned (it.align T) alloc.addr = true)
    (henc : encodeInt it v = .ok bs) (hdata : alloc.data = bs.toArray) (hsz : 0 < it.size) :
    read m o ⟨alloc.addr, some (⟨k⟩, ())⟩ (.Int it) = .ok (.Int v) := by
  have hsa : sizeAlign (.Int it) = .ok (it.size, it.align T) := by
    simp [sizeAlign, Ty.expectSize, Ty.expectAlign, Ty.layout, LayoutStrategy.size?,
      LayoutStrategy.align?, unwrapOr]; rfl
  simp only [read, hsa, bind, Except.bind]
  show ((Machine.typed_load _ _ _ _).run' o m).1 = _
  -- the bytes of the encoding
  obtain ⟨data, hd, rfl⟩ : ∃ data, T.ENDIANNESS.encode it.signed it.size v = some data ∧
      bs = data.map (AbstractByte.Init · none) := by
    simp only [encodeInt, unwrapOr] at henc
    cases hd : T.ENDIANNESS.encode it.signed it.size v with
    | none => simp [hd, specPanic] at henc
    | some data => simp only [hd] at henc; cases henc; exact ⟨data, rfl, rfl⟩
  have hlen : data.length = it.size := Endianness.encode_length hd
  have hsize : alloc.size = it.size := by
    simp only [Allocation.size, hdata, List.size_toArray, List.length_map, hlen]
  have hes : (Ty.Int it).expectSize "the callers ensure `ty` is sized" = .ok it.size := by
    simp [Ty.expectSize, Ty.layout, LayoutStrategy.size?, unwrapOr]; rfl
  have hsz' : (it.size == 0) = false := by simp [Nat.pos_iff_ne_zero.mp hsz]
  simp only [Machine.typed_load, MachineM.run'_bind, MachineM.run'_liftResult, hes,
    MachineM.bindK_ok, Machine.run'_memLoad, basicMemory_load, BasicMemory.load, hal,
    Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind, BasicMemory.check_ptr]
  have hne : ¬ (it.size = 0) := Nat.pos_iff_ne_zero.mp hsz
  have hsize' : ((alloc.size : Nat) : Int) = (it.size : Int) := by rw [hsize]
  simp only [MemM.run'_get, MachineM.bindK_ok, hne, ite_false, hk, hlive, Bool.not_true,
    Bool.false_eq_true, ite_false, sub_self, hsize', lt_self_iff_false, decide_false, zero_add,
    gt_iff_lt, Bool.or_self, MemM.run'_ofResult, Int.toNat_zero, MachineM.mapK]
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = .ok x := fun _ => rfl
  simp only [hpure, MachineM.bindK_ok, MemM.run'_get, hk, MemM.run'_ofResult, MemM.run'_modify,
    MemM.run'_pure, MemM.run'_bind, hdata, Nat.zero_add]
  have hext : (List.map (fun x => (AbstractByte.Init x none : AbstractByte BasicProvenance)) data).toArray.extract 0 it.size =
      (List.map (fun x => (AbstractByte.Init x none : AbstractByte BasicProvenance)) data).toArray := by
    rw [← hlen]; simp
  simp only [hext, List.toList_toArray]
  have hmapM : ∀ l : List UInt8,
      (List.map (fun x => (AbstractByte.Init x none : AbstractByte BasicProvenance)) l).mapM
        AbstractByte.data = some l := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih => simp [List.mapM_cons, AbstractByte.data] at ih ⊢; simp [ih]
  have hdec : T.ENDIANNESS.decode it.signed data = v := decode_encode hsz hd
  have hrep : it.can_represent v = true := by
    unfold IntType.can_represent
    cases hb : Int.inBounds v it.signed it.size
    · simp [Endianness.encode, hb] at hd
    · rfl
  simp only [Ty.decode, decodeInt, List.length_map, hlen, bne_self_eq_false, Bool.false_eq_true,
    ite_false, hmapM, Option.map_some, hdec, hpure, MachineM.bindK_ok]
  simp [Machine.check_value, hrep, ensureElseUB]
  rfl


/-- `read` of a `bool` from a live one-byte allocation holding its encoding. -/
theorem read_bool (m : Machine BasicMemory) (o : Oracle) (k : Nat) (alloc : Allocation) (b : Bool)
    (hk : m.mem.memory.allocations.arr[k]? = some alloc) (hlive : alloc.live = true)
    (hdata : alloc.data = #[.Init (if b then 1 else 0) none]) :
    Entry.read m o ⟨alloc.addr, some (⟨k⟩, ())⟩ .Bool = .ok (.Bool b) := by
  have hsa : sizeAlign .Bool = .ok (1, 1) := rfl
  simp only [Entry.read, hsa, bind, Except.bind]
  show ((Machine.typed_load _ _ _ _).run' o m).1 = _
  have hes : Ty.Bool.expectSize "the callers ensure `ty` is sized" = .ok 1 := rfl
  have hal : Align.isAligned 1 alloc.addr = true := by simp [Align.isAligned]
  have hsize : ((alloc.size : Nat) : Int) = 1 := by simp [Allocation.size, hdata]
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = .ok x := fun _ => rfl
  simp only [Machine.typed_load, MachineM.run'_bind, MachineM.run'_liftResult, hes,
    MachineM.bindK_ok, Machine.run'_memLoad, basicMemory_load, BasicMemory.load, hal,
    Bool.not_true, Bool.false_eq_true, ite_false, MemM.run'_bind, BasicMemory.check_ptr]
  simp only [MemM.run'_get, MachineM.bindK_ok, Nat.one_ne_zero, ite_false, hk, hlive, Bool.not_true,
    Bool.false_eq_true, sub_self, hsize, lt_self_iff_false, decide_false, zero_add, gt_iff_lt,
    MemM.run'_ofResult, Int.toNat_zero, MachineM.mapK]
  simp only [hpure]
  cases b <;> simp [hk, hdata, MemM.run'_bind, MemM.run'_ofResult, MemM.run'_modify,
    MachineM.bindK_ok, Ty.decode, decodeBool, hpure, Machine.check_value]

open Init (globalAlloc globalBytes AddrFit) in
/-- What `InitPost` says of its `soloMachine` besides its shape: the start function is `f`, every
function of the program is at its pointer, every global's bytes are in its allocation, at a valid
address for its size and alignment. -/
def InitAt (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (allocs : List Allocation) (f : Function) : Prop :=
  prog.functions.get? prog.start = some f ∧
    (∀ x ∈ prog.functions, ∃ q, FnAt fp x.1 q) ∧
    ∀ x ∈ prog.globals, ∃ (a : Int) (k : Nat), List.lookup x.1 gp = some ⟨a, some (⟨k⟩, ())⟩ ∧
      allocs[k]? = some (globalAlloc a x.2.align (globalBytes gp x.2).toArray) ∧
      AddrFit x.2.bytes.length x.2.align a

open Init (AddrFit startFrame InitPost) in
/-- **The entry lemma** (`Entry.call` for every oracle): for a well-formed program (`init_spec_wf`'s
hypotheses) whose start function `fs` begins with a `Call` of the entry function's calling
convention, `call_spec`'s hypotheses for every machine `init` may leave (`InitAt`) give, for every
oracle and some fuel: `call` stops because an oracle answer is not a valid address, returns `r` in
a machine satisfying `I r`, or stops with an outcome `Q r` accepts. -/
theorem entry_spec (prog : Program) (params : Memory.Params BasicMemory)
    (hwf : prog.check_wf = .ok ())
    (hgs : ∀ x ∈ prog.globals, T.valid_size x.2.bytes.length = true)
    (hng : (prog.globals.map (·.1)).Nodup)
    (habiS : ∀ f, prog.functions.get? prog.start = some f → ∀ rty, f.locals.get? f.ret = some rty →
      check_abi_compatibility unit_type rty = true)
    (fs : Function) (hfs : prog.functions.get? prog.start = some fs)
    (blk : BasicBlock) (hb : fs.blocks.get? fs.start = some blk)
    (callee : ValueExpr) (cargs : List ArgumentExpr) (cret : PlaceExpr) (next unwind : Option BbName)
    (entry : FnName) (fe : Function) (hfe : prog.functions.get? entry = some fe)
    (ht : blk.terminator = .Call callee fe.calling_convention cargs cret next unwind)
    (rty : Ty) (hret : fe.locals.get? fe.ret = some rty) (lts : List (LocalName × Ty))
    (hargs : fe.args = lts.map Prod.fst) (hlts : ∀ q ∈ lts, fe.locals.get? q.1 = some q.2)
    (hnd : (fe.ret :: lts.map Prod.fst).Nodup)
    (hloc : ∀ c ∈ localCells rty lts, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (habi : ∀ c ∈ localCells rty lts, check_abi_compatibility c.1 c.1 = true)
    (img : Image BasicMemory)
    (hv : ∀ c ∈ img.cells, ∃ s a, sizeAlign c.1 = .ok (s, a) ∧ T.valid_size s = true)
    (hal : ∀ ps, (img.args ps).length = lts.length)
    (hc₁ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ addrs : List Int, addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      ValuesOk (soloMachine prog gp fp vp (allocs ++ cellAllocs img.cells addrs) acc [startFrame fs p] ""
        (c + img.cells.length)) img.cells (img.contents (cellPtrs allocs.length addrs)))
    (hc₂ : ∀ gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ (addrs : List Int) (ra : Int) (addrs' : List Int), addrs.length = img.cells.length →
      CellsFit img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let P := placedCells allocs.length img.cells addrs (img.contents (cellPtrs allocs.length addrs))
      let allocs₁ := allocs ++ P.map filledAlloc ++ cellAllocs [(rty, .Stack)] [ra]
      ValuesOk (soloMachine prog gp fp vp (allocs₁ ++ cellAllocs (localCells rty lts) addrs')
          (acc ++ storeLog P) [startFrame fs p] "" (c + img.cells.length + 1 + (lts.length + 1)))
        (lts.map fun q => (q.2, .Stack)) (img.args (cellPtrs allocs.length addrs)))
    (I : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance → Machine BasicMemory → Prop)
    (Q : List (ThinPointer BasicProvenance) × ThinPointer BasicProvenance → Outcome →
      Machine BasicMemory → Prop)
    (hI : ∀ r m, I r m → depth m ≤ 1)
    (hsum : ∀ o gp fp vp allocs acc p c, InitAt prog gp fp allocs fs →
      ∀ (addrs : List Int) (ra : Int) (addrs' : List Int),
      CellsFit img.cells addrs →
      AddrFit (cellSize rty) (cellAlign rty) ra →
      List.Forall₂ (fun c a => AddrFit (cellSize c.1) (cellAlign c.1) a) (localCells rty lts) addrs' →
      let r := beginResult prog gp fp vp allocs acc fs p c next unwind fe rty lts img addrs ra addrs'
      Reaches o (I r.1) (Q r.1) r.2)
    (o : Oracle) :
    ∃ fuel, (∃ msg m', call BasicMemory params prog entry img o fuel = (.error (.noBehavior msg), m')) ∨
      (∃ r m', call BasicMemory params prog entry img o fuel = (.ok r, m') ∧ I r m') ∨
      (∃ r e m', call BasicMemory params prog entry img o fuel = (.error e, m') ∧ OutcomeOkT (Q r) e m') := by
  have hi := Init.init_spec_wf prog params o (fun _ _ => False) hwf hgs hng habiS
  generalize hm : Machine.init.run' o (Machine.empty prog params) = res at hi
  rcases res with ⟨_ | ⟨⟩, m₀⟩
  · -- `init` stopped: only without behaviour
    obtain ⟨-, ⟨msg, rfl⟩ | h⟩ := hi
    · refine ⟨0, Or.inl ⟨msg, m₀, ?_⟩⟩
      show MachineM.run' _ o _ = _
      simp only [MachineM.run'_bind, begin, hm, MachineM.bindK_error]
    · exact h.elim
  obtain ⟨gp, fp, vp, allocs, acc, f, p, c, rfl, hf, hfn, hgl⟩ := hi
  obtain rfl : f = fs := Option.some.inj (hf.symm.trans hfs)
  have hat : InitAt prog gp fp allocs f := ⟨hf, hfn, hgl⟩
  exact call_spec o prog params gp fp vp allocs acc f p c hm blk hb callee _ cargs cret next unwind ht
    entry fe hfe rfl rty hret lts hargs hlts hnd hloc habi img hv hal (hc₁ gp fp vp allocs acc p c hat)
    (hc₂ gp fp vp allocs acc p c hat) I Q hI (hsum o gp fp vp allocs acc p c hat)

end Entry
end MiniRust
