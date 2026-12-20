import MiniRustLean.Proof.LayoutRc
import MiniRustLean.Proof.TypedCopy

/-!
# The bytes of the shared chains' payloads

For the node types of `Library/rust/rc.rs` and `rc2.rs` with one `Option<Rc<RefCell<_>>>` link, the
bytes of a node are those of a valid value of its type (`TypedBytes`, `Proof/TypedCopy.lean`): what
`RefCell::new`, `Box::new` and `Rc::new` ask about the payload they move
(`Library/RefCellNew.lean`, `Library/RcNew.lean`). Another layout is one more field list and the
same proof.
-/

namespace MiniRust
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The type of a node's `next` link, `Option<Rc<RefCell<_>>>` (the same for every payload). -/
def optRcTy : Ty :=
  Ty.Enum
    [(0, Variant.mk (Ty.Tuple [] { «end» := 8, align := 8, packed_align := none } none)
        [(0, { signed := Signedness.Unsigned, size := 8 }, 0)]),
     (1, Variant.mk
        (Ty.Tuple
          [(0, Ty.Tuple
              [(0, Ty.Tuple [(0, Ty.Ptr (PtrType.Raw PointerMetaKind.None))]
                  { «end» := 8, align := 8, packed_align := none } none),
               (8, Ty.Tuple [] { «end» := 0, align := 1, packed_align := none } none),
               (8, Ty.Tuple [] { «end» := 0, align := 1, packed_align := none } none)]
              { «end» := 8, align := 8, packed_align := none } none)]
          { «end» := 8, align := 8, packed_align := none } none)
        [])]
    { signed := Signedness.Signed, size := 8 }
    (Discriminator.Branch 0 { signed := Signedness.Unsigned, size := 8 } (Discriminator.Known 1)
      [((0, 1), Discriminator.Known 0)])
    8 8

/-- The value of a link: `None`, or `Some` of an `Rc` pointing to allocation `k` at address `a`. -/
def optRcVal : Option (Nat × Int) → Val BasicMemory
  | none => .Variant 0 (.Tuple [])
  | some (k, a) => .Variant 1 (.Tuple [.Tuple [.Tuple [.Ptr ⟨⟨a, some (⟨k⟩, ())⟩, none⟩], .Tuple [], .Tuple []]])

/-- The fields of `struct Node { val: i64, next: Option<Rc<RefCell<Node>>> }` (`rc.rs`). -/
def nodeFields : List (Offset × Ty) := [(0, .Int ⟨.Signed, 8⟩), (8, optRcTy)]

theorem typedBytes_node (v : Int) (h0 : -9223372036854775808 ≤ v) (h1 : v < 9223372036854775808)
    (nx : Option (Nat × Int)) (h : ∀ p ∈ nx, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedBytes (.Tuple nodeFields ⟨16, 8, none⟩ none) (.Tuple [.Int v, optRcVal nx])
      (i64Bytes v ++ optPtrBytes nx) := by
  rcases nx with _ | ⟨k, a⟩
  all_goals try (obtain ⟨h0, h1⟩ := h _ rfl; simp only at h0 h1)
  all_goals minirust_typed_bytes [nodeFields, optRcTy, optRcVal]

/-- The fields of `struct INode { val: i32, next: Option<Rc<RefCell<INode>>> }` (`rc.rs`; rustc puts
`next` first). -/
def iNodeFields : List (Offset × Ty) := [(8, .Int ⟨.Signed, 4⟩), (0, optRcTy)]

theorem typedBytes_iNode (v : Int) (h0 : -2147483648 ≤ v) (h1 : v < 2147483648)
    (nx : Option (Nat × Int)) (h : ∀ p ∈ nx, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedBytes (.Tuple iNodeFields ⟨16, 8, none⟩ none) (.Tuple [.Int v, optRcVal nx])
      (optPtrBytes nx ++ ((i32Bytes v).toList ++ List.replicate 4 .Uninit)) := by
  rcases nx with _ | ⟨k, a⟩
  all_goals try (obtain ⟨h0, h1⟩ := h _ rfl; simp only at h0 h1)
  all_goals minirust_typed_bytes [iNodeFields, optRcTy, optRcVal]

/-- The fields of `struct NNode`, the link and then an `i32` (`rc2.rs`). -/
def nNodeFields : List (Offset × Ty) := [(0, optRcTy), (8, .Int ⟨.Signed, 4⟩)]

theorem typedBytes_nNode (v : Int) (h0 : -2147483648 ≤ v) (h1 : v < 2147483648)
    (nx : Option (Nat × Int)) (h : ∀ p ∈ nx, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedBytes (.Tuple nNodeFields ⟨16, 8, none⟩ none) (.Tuple [optRcVal nx, .Int v])
      (optPtrBytes nx ++ ((i32Bytes v).toList ++ List.replicate 4 .Uninit)) := by
  rcases nx with _ | ⟨k, a⟩
  all_goals try (obtain ⟨h0, h1⟩ := h _ rfl; simp only at h0 h1)
  all_goals minirust_typed_bytes [nNodeFields, optRcTy, optRcVal]

/-- The fields of `struct UNode`, a `u64` and then the link (`rc2.rs`). -/
def uNodeFields : List (Offset × Ty) := [(0, .Int ⟨.Unsigned, 8⟩), (8, optRcTy)]

theorem typedBytes_uNode (v : Int) (h0 : 0 ≤ v) (h1 : v < 18446744073709551616)
    (nx : Option (Nat × Int)) (h : ∀ p ∈ nx, 0 < p.2 ∧ p.2 < 18446744073709551616) :
    TypedBytes (.Tuple uNodeFields ⟨16, 8, none⟩ none) (.Tuple [.Int v, optRcVal nx])
      ((u64Bytes v).toList ++ optPtrBytes nx) := by
  rcases nx with _ | ⟨k, a⟩
  all_goals try (obtain ⟨h0, h1⟩ := h _ rfl; simp only at h0 h1)
  all_goals minirust_typed_bytes [uNodeFields, optRcTy, optRcVal]

end MiniRust
