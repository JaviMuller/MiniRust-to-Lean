import MiniRustLean.Lang.Syntax

/-!
# The MiniRust memory interface (`trait Memory`)

Port of the `Memory` trait of `upstream/minirust/spec/mem/interface.md`, as a typeclass with the
trait's associated types (`Provenance`, `FrameExtra`, `Params`). The data types of the same spec
file are in `MiniRustLean.Mem.Interface`; the trait is separate because `retag_ptr` takes a
vtable lookup returning the language's `VTable` (`crate::lang::VTable` in the spec), which is
defined after the pointer types (`docs/DEVIATIONS.md`).

The spec's `&mut self` methods returning `Result` run in `MemM M` (the memory is returned also
when they fail, as a mutation before a failure persists in Rust), `allocate` (`NdResult`) in
`NdMemM M m` for a monad `m` answering `pick`, and the `&self` methods are functions of the
memory returning `Result`. The associated `type T: Target` is the fixed target `T` (`x86_64`),
as everywhere in this port.
-/

namespace MiniRust

/-- `trait Memory` (spec/mem/interface.md). -/
class Memory (M : Type) where
  /-- The type of pointer provenance. -/
  Provenance : Type
  /-- Extra information for each stack frame. -/
  FrameExtra : Type
  /-- Parameters controlling memory model behavior, passed at construction time (`Default`:
  `Inhabited`). -/
  Params : Type
  [decEqProvenance : DecidableEq Provenance]
  [reprProvenance : Repr Provenance]
  [reprFrameExtra : Repr FrameExtra]
  [inhabitedFrameExtra : Inhabited FrameExtra]
  [inhabitedParams : Inhabited Params]
  [reprM : Repr M]
  [inhabitedM : Inhabited M]
  /-- Create a new instance of the memory model with the given parameters. -/
  new : Params → M
  /-- Create a new allocation. The initial contents of the allocation are
  `AbstractByte::Uninit`. This is the only non-deterministic operation in the memory
  interface. -/
  allocate {m : Type → Type} [Monad m] [MonadPick m] :
    AllocationKind → Size → Align → NdMemM M m (ThinPointer Provenance)
  /-- Remove an allocation. -/
  deallocate : ThinPointer Provenance → AllocationKind → Size → Align → MemM M Unit
  /-- Write some bytes to memory. -/
  store : ThinPointer Provenance → Array (AbstractByte Provenance) → Align → MemM M Unit
  /-- Read some bytes from memory. Needs `&mut self` because in the aliasing model, reading
  changes the machine state. -/
  load : ThinPointer Provenance → Size → Align → MemM M (Array (AbstractByte Provenance))
  /-- Test whether the given pointer is dereferenceable for the given size. -/
  dereferenceable : M → ThinPointer Provenance → Size → Result Unit
  /-- Retag the given pointer, which has the given type. `fn_entry` indicates whether this is one
  of the special retags that happen right at the top of each function. The frame's extra state
  (`&mut Self::FrameExtra`) is returned with the retagged pointer. The default method returns
  the pointer as it is. The vtable lookup returns `Result VTable`: the spec's
  `Machine::vtable_lookup` panics on an invalid pointer (a spec bug), which is
  `Outcome.specPanic` here. -/
  retag_ptr : FrameExtra → Pointer Provenance → PtrType → (fn_entry : Bool) →
      (fn_implicit_writes : Bool) → (ThinPointer Provenance → Result VTable) →
      MemM M (Pointer Provenance × FrameExtra) :=
    fun frame_extra ptr _ _ _ _ => pure (ptr, frame_extra)
  /-- Create the extra information for a stack frame. -/
  new_call : FrameExtra
  /-- Memory model hook invoked at the end of each function call. Default: nothing. -/
  end_call : FrameExtra → MemM M Unit := fun _ => pure ()
  /-- Check if there are any memory leaks. -/
  leak_check : M → Result Unit

attribute [instance_reducible, instance] Memory.decEqProvenance Memory.reprProvenance
  Memory.reprFrameExtra Memory.inhabitedFrameExtra Memory.inhabitedParams Memory.reprM
  Memory.inhabitedM

namespace Memory
variable {M : Type} [Memory M]

/-- `Memory::signed_dereferenceable` (spec/mem/interface.md, a default method of the trait that
no memory model overrides): a derived form of `dereferenceable` with a signed "length". -/
def signed_dereferenceable (mem : M) (ptr : ThinPointer (Provenance M)) (len : Int) :
    Result Unit :=
  if len > 0 then
    dereferenceable mem ptr len.toNat
  else
    -- Compute a pointer to the beginning of the range, and check `dereferenceable` from there.
    -- `ptr.addr + len` might be negative, but then `dereferenceable` will surely fail.
    let begin_ptr := { ptr with addr := ptr.addr + len }
    dereferenceable mem begin_ptr (-len).toNat

end Memory

end MiniRust
