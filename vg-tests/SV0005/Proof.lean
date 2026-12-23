import Problems.SV0005.Problem
import Problems.SV0005.rust.Impl
import MiniRustLean.Library.Option
import MiniRustLean.Library.Replace
import MiniRustLean.Library.RcWeakCounts
import MiniRustLean.Proof.EntryCall
import MiniRustLean.Proof.EntryOwned
import MiniRustLean.Proof.Return
import MiniRustLean.Proof.Tidy
import MiniRustLean.Proof.BoxSide
import MiniRustLean.Library.MemSwap
import VGRustAdapterEntry.OwnedUse
import MiniRustLean.Frontend.TypesElab
import Mathlib.Tactic.Tauto

/-! SV-0005's `Impl.Correct` for `rust/balance.rs` (plan A8, a test of the proof tools, as `vg-tests/CL0159/Proof.lean`,
which says how to check it; 62 min, 4.6 GB: use `MEM=6G` and `-DElab.async=false`): one balancing step of a red-black tree
of `Option<Box<Node>>`, the node changed in place through `&mut Node`.

* A node in memory (`nodeB`, `NodeAt`, `TreeAt`), and a call of `mem::swap` at the three types the program swaps.
* `is_red`, `flip`, `rotate_left`, `rotate_right`: summaries for any program, caller and tree, in call form.
* `balance`: its three steps (`run1`, `run2`, `run3`), each a run from one block to the next that keeps the invariant `Inv`,
  and its end (`run_end`), over those summaries.
* The entry function on the adapter's arguments, the specification half, and `correct`. -/

namespace MiniRust.VGTest.SV0005
open MiniRust MiniRust.Entry MiniRust.Library Problems.SV0005
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! ## A node in memory -/

abbrev nPtr : PtrType := boxPtrTy 40 8
/-- `enum Color { Red, Black }`. -/
abbrev colorTy : Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 1 1) none) [(0, (⟨.Unsigned, 1⟩, 0))]), (1, .mk (.Tuple [] (headL 1 1) none) [(0, (⟨.Unsigned, 1⟩, 1))])]
    ⟨.Signed, 8⟩ (.Branch 0 ⟨.Unsigned, 1⟩ .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1)]) 1 1
/-- `struct Tree { node: Option<Box<Node>> }`. -/
abbrev treeTy : Ty := .Tuple [(0, optBoxTy 40 8)] (headL 8 8) none
/-- `struct Node { left: Tree, color: Color, key: i64, val: i64, right: Tree }`. -/
abbrev nodeTy : Ty := .Tuple [(0, treeTy), (32, colorTy), (8, .Int ⟨.Signed, 8⟩), (16, .Int ⟨.Signed, 8⟩), (24, treeTy)] (headL 40 8) none

def colorB : Color → AbstractByte BasicProvenance
  | .red => .Init 0 none
  | .black => .Init 1 none
def colorV : Color → Val BasicMemory
  | .red => .Variant 0 (.Tuple [])
  | .black => .Variant 1 (.Tuple [])

abbrev treeVal (p : Option (Nat × Int)) : Val BasicMemory := .Tuple [optBoxVal (childPtr p)]
abbrev nodeVal (l : Option (Nat × Int)) (c : Color) (k v : Int) (r : Option (Nat × Int)) : Val BasicMemory :=
  .Tuple [treeVal l, colorV c, .Int k, .Int v, treeVal r]

/-- The 40 bytes of a node, the last 7 of them padding. -/
def nodeB (l : Option (Nat × Int)) (c : Color) (k v : Int) (r : Option (Nat × Int)) (pad : Bytes) : Bytes :=
  optPtrBytes l ++ i64Bytes k ++ i64Bytes v ++ optPtrBytes r ++ [colorB c] ++ pad

theorem color_typed (pre : List Allocation) (c : Color) : TypedAt pre colorTy (colorV c) [colorB c] := by
  refine TypedBytes.at ?_ pre
  cases c <;> simp only [colorV, colorB, headL] <;> minirust_typed_bytes

theorem tree_typed {pre : List Allocation} {p : Option (Nat × Int)} (h : BoxTarget 40 pre p) :
    TypedAt pre treeTy (treeVal p) (optPtrBytes p) := by
  have := TypedAt.optBox (by decide) h
  refine TypedAt.tuple (by simp [optPtrBytes_length, TupleHeadLayout.head_size_and_align, Size.alignTo, headL])
    (FieldsAt.cons this rfl (by simp [optPtrBytes_length]) (by simp [optPtrBytes_length]) trivial) ?_
  intro i hi hf
  simp only [inField, List.any_cons, List.any_nil, Entry.sizeN_optPtrTy, Bool.or_false, inRange_false, optPtrBytes_length] at hf hi
  omega

theorem node_fields {pre : List Allocation} {l r : Option (Nat × Int)} (c : Color) {k v : Int} {pad : Bytes} (hp : pad.length = 7)
    (hk : MiniRust.I64 k) (hv : MiniRust.I64 v) (hl : BoxTarget 40 pre l) (hr : BoxTarget 40 pre r) :
    FieldsAt pre (nodeB l c k v r pad) [(0, treeTy), (32, colorTy), (8, .Int ⟨.Signed, 8⟩), (16, .Int ⟨.Signed, 8⟩), (24, treeTy)]
      [treeVal l, colorV c, .Int k, .Int v, treeVal r] := by
  have tl := tree_typed hl
  have tr := tree_typed hr
  have tk := TypedAt.int pre (it := ⟨.Signed, 8⟩) (encodeInt_i64 hk) (by decide)
  have tv := TypedAt.int pre (it := ⟨.Signed, 8⟩) (encodeInt_i64 hv) (by decide)
  have tc := color_typed pre c
  unfold nodeB
  refine FieldsAt.cons tl rfl ?_ ?_ (FieldsAt.cons tc rfl ?_ ?_ (FieldsAt.cons tk rfl ?_ ?_ (FieldsAt.cons tv rfl ?_ ?_ (FieldsAt.cons tr rfl ?_ ?_ trivial))))
  all_goals simp [i64Bytes_length, optPtrBytes_length, List.drop_append, List.take_append, drop_i64Bytes, drop_optPtrBytes, hp, show Size.alignTo 8 8 = 8 from rfl]

theorem node_length (l : Option (Nat × Int)) (c : Color) (k v : Int) (r : Option (Nat × Int)) {pad : Bytes} (hp : pad.length = 7) :
    (nodeB l c k v r pad).length = 40 := by simp [nodeB, i64Bytes_length, optPtrBytes_length, hp]

/-- The representation of a node (the padding uninitialised). -/
theorem node_typed {pre : List Allocation} {l r : Option (Nat × Int)} (c : Color) {k v : Int}
    (hk : MiniRust.I64 k) (hv : MiniRust.I64 v) (hl : BoxTarget 40 pre l) (hr : BoxTarget 40 pre r) :
    TypedAt pre nodeTy (nodeVal l c k v r) (nodeB l c k v r (List.replicate 7 .Uninit)) := by
  refine TypedAt.tuple (by rw [node_length _ _ _ _ _ (by simp)]; rfl) (node_fields c (by simp) hk hv hl hr) ?_
  intro i hi hf
  rw [node_length _ _ _ _ _ (by simp)] at hi
  have h32 : i ≥ 33 := by
    simp only [inField, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, inRange_false,
      show treeTy.sizeN = 8 from rfl, show colorTy.sizeN = 1 from rfl, show (Ty.Int ⟨.Signed, 8⟩).sizeN = 8 from rfl] at hf
    omega
  unfold nodeB
  rw [List.getElem?_append_right (by simp [i64Bytes_length, optPtrBytes_length]; omega)]
  exact List.getElem?_replicate_of_lt (by simp [i64Bytes_length, optPtrBytes_length]; omega)

/-- A node's value, whatever its padding. -/
theorem node_decode {pre : List Allocation} {l r : Option (Nat × Int)} (c : Color) {k v : Int} {pad : Bytes} (hp : pad.length = 7)
    (hk : MiniRust.I64 k) (hv : MiniRust.I64 v) (hl : BoxTarget 40 pre l) (hr : BoxTarget 40 pre r) :
    Ty.decode nodeTy (nodeB l c k v r pad) = .ok (some (nodeVal l c k v r)) := by
  have hf := node_fields c hp hk hv hl hr
  exact Entry.decode_tuple_of _ _ _ _ (by rw [node_length _ _ _ _ _ hp]; rfl) hf.length fun p hp =>
    ⟨(hf.zip p hp).1, (hf.zip p hp).2.2.decode⟩

/-! ## The functions the methods call -/

minirust_generic_library SwapTree from "program.json" fn 12
minirust_generic_library SwapNode from "program.json" fn 13
minirust_generic_library SwapColor from "program.json" fn 14

theorem SwapTree.Body.mem {prog : Program} {ns : SwapTree.Names} (h : SwapTree.Body prog ns) :
    MemSwap.Body prog ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Tree_⟩ treeTy 8 8 8 := ⟨h.1, h.2⟩
theorem SwapTree.Ptrs.mem {fp : Map FnName (ThinPointer BasicProvenance)} {ns : SwapTree.Names} (h : SwapTree.Ptrs fp ns) :
    MemSwap.Ptrs fp ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Tree_⟩ := ⟨h.1, h.2⟩
theorem SwapNode.Body.mem {prog : Program} {ns : SwapNode.Names} (h : SwapNode.Body prog ns) :
    MemSwap.Body prog ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Node_⟩ nodeTy 40 8 40 := ⟨h.1, h.2⟩
theorem SwapNode.Ptrs.mem {fp : Map FnName (ThinPointer BasicProvenance)} {ns : SwapNode.Names} (h : SwapNode.Ptrs fp ns) :
    MemSwap.Ptrs fp ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Node_⟩ := ⟨h.1, h.2⟩
theorem SwapColor.Body.mem {prog : Program} {ns : SwapColor.Names} (h : SwapColor.Body prog ns) :
    MemSwap.Body prog ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Color_⟩ colorTy 1 1 1 := ⟨h.1, h.2⟩
theorem SwapColor.Ptrs.mem {fp : Map FnName (ThinPointer BasicProvenance)} {ns : SwapColor.Names} (h : SwapColor.Ptrs fp ns) :
    MemSwap.Ptrs fp ⟨ns.mem_swap, ns.shim_TypedSwapNonoverlapping_translation_Color_⟩ := ⟨h.1, h.2⟩

abbrev pad0 : Bytes := List.replicate 7 .Uninit

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- `mem::swap::<Tree>`: two links. -/
theorem swapTree_summary (ns : SwapTree.Names) (hb : SwapTree.Body prog ns) (hp : SwapTree.Ptrs fp ns) (p q : Option (Nat × Int)) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kx ky : Nat) (ax ay : Int) (alx aly : Align) (kdx kdy : AllocationKind) (dx ex dy ey : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      BoxTarget 40 pre p → BoxTarget 40 pre q → (∀ i, p = some i → kx ≠ i.1) →
      pre[kx]? = some ⟨(dx ++ optPtrBytes p ++ ex).toArray, ax, alx, kdx, true, ()⟩ →
      pre[ky]? = some ⟨(dy ++ optPtrBytes q ++ ey).toArray, ay, aly, kdy, true, ()⟩ →
      LocalAddr (ax + dx.length) 8 8 → LocalAddr (ay + dy.length) 8 8 →
      (ax + dx.length + 8 ≤ ay + dy.length ∨ ay + dy.length + 8 ≤ ax + dx.length) →
      kx ≠ ky → kx ≠ r → ky ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(dx ++ optPtrBytes q ++ ex).toArray, ax, alx, kdx, true, ()⟩).set ky ⟨(dy ++ optPtrBytes p ++ ey).toArray, ay, aly, kdy, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dy.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SwapTree.mem_swap ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ky ax ay alx aly kdx kdy dx ex dy ey hk hslot hr h0 h1 h2 bp bq hne hX hY
  have tp := tree_typed bp
  have tq := tree_typed bq
  exact memSwap_summary o prog gp fp vp _ treeTy 8 8 hb.mem hp.mem rfl (by decide) (by unfold ElemAlign; decide) (treeVal p) (treeVal q)
    (optPtrBytes p) (optPtrBytes q) (optPtrBytes p) (optPtrBytes q) (optPtrBytes_length p) (optPtrBytes_length q) (optPtrBytes_length p)
    (optPtrBytes_length q) tp.decode tq.decode pre k r raddr x0 x1 x2 acc cf callers nb ub c out kx ky ax ay alx aly kdx kdy dx ex dy ey hk hslot hr h0 h1 h2
    tp tq (tree_typed (bp.set hne)) hX hY

/-- `mem::swap::<Node>`: two nodes, whose padding is not copied. -/
theorem swapNode_summary (ns : SwapNode.Names) (hb : SwapNode.Body prog ns) (hp : SwapNode.Ptrs fp ns)
    (l l' r₁ r₁' : Option (Nat × Int)) (c c' : Color) (key key' v v' : Int) (pd pd' : Bytes) (hd : pd.length = 7) (hd' : pd'.length = 7)
    (hk1 : MiniRust.I64 key) (hk1' : MiniRust.I64 key') (hv1 : MiniRust.I64 v) (hv1' : MiniRust.I64 v') :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx ky : Nat) (ax ay : Int) (alx aly : Align) (kdx kdy : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      BoxTarget 40 pre l → BoxTarget 40 pre r₁ → BoxTarget 40 pre l' → BoxTarget 40 pre r₁' →
      (∀ i, l = some i → kx ≠ i.1) → (∀ i, r₁ = some i → kx ≠ i.1) →
      pre[kx]? = some ⟨(nodeB l c key v r₁ pd).toArray, ax, alx, kdx, true, ()⟩ →
      pre[ky]? = some ⟨(nodeB l' c' key' v' r₁' pd').toArray, ay, aly, kdy, true, ()⟩ →
      LocalAddr ax 8 40 → LocalAddr ay 8 40 → (ax + 40 ≤ ay ∨ ay + 40 ≤ ax) →
      kx ≠ ky → kx ≠ r → ky ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(nodeB l' c' key' v' r₁' pad0).toArray, ax, alx, kdx, true, ()⟩).set ky ⟨(nodeB l c key v r₁ pad0).toArray, ay, aly, kdy, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky ay).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SwapNode.mem_swap ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub n out kx ky ax ay alx aly kdx kdy hk hslot hr h0 h1 h2 bl br bl' br' nl nr hX hY hax hay hdis h3 h4 h5
  have e := memSwap_summary o prog gp fp vp _ nodeTy 40 8 hb.mem hp.mem rfl (by decide) (by unfold ElemAlign; decide) (nodeVal l c key v r₁) (nodeVal l' c' key' v' r₁')
    (nodeB l c key v r₁ pad0) (nodeB l' c' key' v' r₁' pad0) (nodeB l c key v r₁ pd) (nodeB l' c' key' v' r₁' pd')
    (node_length _ _ _ _ _ (by simp)) (node_length _ _ _ _ _ (by simp)) (node_length _ _ _ _ _ hd) (node_length _ _ _ _ _ hd')
    (node_decode c hd hk1 hv1 bl br) (node_decode c' hd' hk1' hv1' bl' br')
    pre k r raddr x0 x1 x2 acc cf callers nb ub n out kx ky ax ay alx aly kdx kdy [] [] [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.cast_zero, Int.add_zero] at e
  exact e hk hslot hr h0 h1 h2 (node_typed c hk1 hv1 bl br) (node_typed c' hk1' hv1' bl' br') (node_typed c hk1 hv1 (bl.set nl) (br.set nr)) hX hY hax hay hdis h3 h4 h5

/-- `mem::swap::<Color>`. -/
theorem swapColor_summary (ns : SwapColor.Names) (hb : SwapColor.Body prog ns) (hp : SwapColor.Ptrs fp ns) (c c' : Color) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx ky : Nat) (ax ay : Int) (alx aly : Align) (kdx kdy : AllocationKind) (dx ex dy ey : Bytes),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 8 →
      pre[kx]? = some ⟨(dx ++ [colorB c] ++ ex).toArray, ax, alx, kdx, true, ()⟩ →
      pre[ky]? = some ⟨(dy ++ [colorB c'] ++ ey).toArray, ay, aly, kdy, true, ()⟩ →
      LocalAddr (ax + dx.length) 1 1 → LocalAddr (ay + dy.length) 1 1 →
      (ax + dx.length + 1 ≤ ay + dy.length ∨ ay + dy.length + 1 ≤ ax + dx.length) →
      kx ≠ ky → kx ≠ r → ky ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(dx ++ [colorB c'] ++ ex).toArray, ax, alx, kdx, true, ()⟩).set ky ⟨(dy ++ [colorB c] ++ ey).toArray, ay, aly, kdy, true, ()⟩)
          r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dx.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨(ptrBytes ky (ay + dy.length)).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (SwapColor.mem_swap ns) 2 k x0 x1 x2 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub n out kx ky ax ay alx aly kdx kdy dx ex dy ey hk hslot hr h0 h1 h2
  exact memSwap_summary o prog gp fp vp _ colorTy 1 1 hb.mem hp.mem rfl (by decide) (by unfold ElemAlign; decide) (colorV c) (colorV c')
    [colorB c] [colorB c'] [colorB c] [colorB c'] rfl rfl rfl rfl (color_typed [] c).decode (color_typed [] c').decode
    pre k r raddr x0 x1 x2 acc cf callers nb ub n out kx ky ax ay alx aly kdx kdy dx ex dy ey hk hslot hr h0 h1 h2
    (color_typed _ c) (color_typed _ c') (color_typed _ c)
end
/-! ## The algorithm on the specification's nodes -/

def isRed : Tree → Bool
  | .node _ .red _ _ _ => true
  | _ => false

def rotL : Node → Node
  | ⟨l, c, k, v, .node xl xc xk xv xr⟩ => ⟨.node l xc k v xl, c, xk, xv, xr⟩
  | n => n

def rotR : Node → Node
  | ⟨.node xl xc xk xv xr, c, k, v, r⟩ => ⟨xl, c, xk, xv, .node xr xc k v r⟩
  | n => n

def flip : Node → Node
  | ⟨.node ll _ lk lv lr, c, k, v, .node rl rc rk rv rr⟩ => ⟨.node ll c lk lv lr, rc, k, v, .node rl c rk rv rr⟩
  | n => n

def leftOf : Tree → Tree
  | .node l _ _ _ _ => l
  | .nil => .nil

/-! ## The methods -/

minirust_generic_library IsRed from "program.json" fn 4
minirust_generic_library RotL from "program.json" fn 5 uses OptBoxMemTake, OptBoxUnwrap, SwapTree, SwapNode, SwapColor leaving 16
minirust_generic_library RotR from "program.json" fn 8 uses OptBoxMemTake, OptBoxUnwrap, SwapTree, SwapNode, SwapColor leaving 16
minirust_generic_library Flip from "program.json" fn 9 uses OptBoxAsMut, OptRefMutUnwrap, SwapColor
minirust_generic_library Balance from "program.json" fn 3 uses IsRed, RotL, RotR, Flip, OptBoxAsRef, OptRefUnwrap

/-- A link that points to neither of the nodes `kx` and `ky`, or nowhere. -/
def Apart (kx ky : Nat) (p : Option (Nat × Int)) : Prop := ∀ i, p = some i → kx ≠ i.1 ∧ ky ≠ i.1

theorem optPtrBytes_eight (p : Option (Nat × Int)) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, optPtrBytes p = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases p with _ | ⟨k, a⟩ <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem seven {l : Bytes} (h : l.length = 7) : ∃ d0 d1 d2 d3 d4 d5 d6, l = [d0, d1, d2, d3, d4, d5, d6] := by
  match l, h with
  | [_, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- The return of `()` after calls: the exit's allocations are the caller's as the execution left them. The return place is looked up
through the writes to other allocations (`r ≠ k` in the context). -/
macro "minirust_return_zst" : tactic => `(tactic| (
  first | refine Leads.here (M := BasicMemory) ?_ | refine Reaches.here (M := BasicMemory) ?_
  refine CallExit.unit ?_ ?_
  · repeat (first | assumption | rw [List.getElem?_set_ne (by first | assumption | exact Ne.symm (by assumption))])
  · unfold CallExitZ
    refine ⟨_, _, _, ?_, rfl⟩
    first | minirust_junk_parts | minirust_junk_dead))

/-- The bytes of nodes as literals; `es`: the bytes of the links that are not taken apart. -/
macro "node_bytes " "[" es:term,* "]" " at " hs:(ppSpace colGt Lean.Parser.Tactic.locationHyp) : tactic => `(tactic|
  simp only [nodeB, i64Bytes, i64LE, List.map_cons, List.map_nil, $[$es:term],*, optPtrBytes_some, optPtrBytes_none, ptrBytes,
    List.replicate_succ, List.replicate_zero, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Int.add_zero] at $hs)

/-! ## Trees in memory -/

abbrev nodeA (l : Option (Nat × Int)) (c : Color) (k v : Int) (r : Option (Nat × Int)) (pd : Bytes) (a : Int) (kd : AllocationKind) : Allocation :=
  ⟨(nodeB l c k v r pd).toArray, a, 8, kd, true, ()⟩

/-- The tree `t` at the link `p`, its nodes the heap allocations `ids`; allocation `i` has the address `adr i`. -/
def TreeAt (adr : Nat → Int) (A : List Allocation) : Option (Nat × Int) → Tree → List Nat → Prop
  | none, .nil, ids => ids = []
  | some (k, a), .node l c key v r, ids => ∃ pl pr il ir pd, ids = k :: (il ++ ir) ∧ a = adr k ∧ pd.length = 7 ∧ A[k]? = some (nodeA pl c key v pr pd a .Heap) ∧
      MiniRust.I64 key ∧ MiniRust.I64 v ∧ TreeAt adr A pl l il ∧ TreeAt adr A pr r ir
  | _, _, _ => False

/-- The node `n` in the allocation `kx` (of any kind), the nodes of its subtrees the heap allocations `ids`. -/
def NodeAt (adr : Nat → Int) (kd : AllocationKind) (A : List Allocation) (kx : Nat) (n : Node) (ids : List Nat) : Prop :=
  ∃ pl pr il ir pd, ids = il ++ ir ∧ pd.length = 7 ∧ A[kx]? = some (nodeA pl n.color n.key n.val pr pd (adr kx) kd) ∧
    MiniRust.I64 n.key ∧ MiniRust.I64 n.val ∧ TreeAt adr A pl n.left il ∧ TreeAt adr A pr n.right ir

/-- The nodes `ks` have addresses and do not overlap. -/
def Sep (adr : Nat → Int) (ks : List Nat) : Prop :=
  ∀ i ∈ ks, BoxAddr (adr i) 40 ∧ ∀ j ∈ ks, i ≠ j → adr i + 40 ≤ adr j ∨ adr j + 40 ≤ adr i

/-- **What a method leaves**: the allocations `A` are those of `pre` but for the node `kx` and its subtrees' nodes `ids`, which hold `n`. -/
def Moved (adr : Nat → Int) (kd : AllocationKind) (kx : Nat) (pre : List Allocation) (ids : List Nat) (n : Node) (A : List Allocation) : Prop :=
  A.length = pre.length ∧ (∀ i, i ≠ kx → i ∉ ids → A[i]? = pre[i]?) ∧ ∃ ids', NodeAt adr kd A kx n ids' ∧ ids'.Perm ids

variable {adr : Nat → Int} {kd : AllocationKind}

theorem treeAt_nil {A : List Allocation} {p : Option (Nat × Int)} {ids : List Nat} (h : TreeAt adr A p .nil ids) : p = none ∧ ids = [] := by
  rcases p with _ | _ <;> simp only [TreeAt] at h
  exact ⟨rfl, h⟩

theorem treeAt_node {A : List Allocation} {p : Option (Nat × Int)} {l r : Tree} {c : Color} {key v : Int} {ids : List Nat} (h : TreeAt adr A p (.node l c key v r) ids) :
    ∃ k pl pr il ir pd, p = some (k, adr k) ∧ ids = k :: (il ++ ir) ∧ pd.length = 7 ∧ A[k]? = some (nodeA pl c key v pr pd (adr k) .Heap) ∧
      MiniRust.I64 key ∧ MiniRust.I64 v ∧ TreeAt adr A pl l il ∧ TreeAt adr A pr r ir := by
  rcases p with _ | ⟨k, a⟩ <;> simp only [TreeAt] at h
  obtain ⟨pl, pr, il, ir, pd, h1, rfl, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨k, pl, pr, il, ir, pd, rfl, h1, h2, h3, h4, h5, h6, h7⟩

theorem treeAt_mk {A : List Allocation} {k : Nat} {pl pr : Option (Nat × Int)} {l r : Tree} {c : Color} {key v : Int} {il ir : List Nat} {pd : Bytes} (h2 : pd.length = 7)
    (h3 : A[k]? = some (nodeA pl c key v pr pd (adr k) .Heap)) (h4 : MiniRust.I64 key) (h5 : MiniRust.I64 v) (h6 : TreeAt adr A pl l il) (h7 : TreeAt adr A pr r ir) :
    TreeAt adr A (some (k, adr k)) (.node l c key v r) (k :: (il ++ ir)) := by
  rw [TreeAt]; exact ⟨pl, pr, il, ir, pd, rfl, rfl, h2, h3, h4, h5, h6, h7⟩

/-- A tree depends on its nodes' allocations only. -/
theorem TreeAt.frame {A A' : List Allocation} : ∀ {t : Tree} {p : Option (Nat × Int)} {ids : List Nat},
    (∀ i ∈ ids, A'[i]? = A[i]?) → TreeAt adr A p t ids → TreeAt adr A' p t ids
  | .nil, _, _, _, h => by obtain ⟨rfl, rfl⟩ := treeAt_nil h; rw [TreeAt]
  | .node l c key v r, _, _, hf, h => by
    obtain ⟨k, pl, pr, il, ir, pd, rfl, rfl, h2, h3, h4, h5, h6, h7⟩ := treeAt_node h
    exact treeAt_mk h2 (by rw [hf k List.mem_cons_self]; exact h3) h4 h5
      (TreeAt.frame (fun i hi => hf i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))) h6)
      (TreeAt.frame (fun i hi => hf i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))) h7)

theorem root_mem {A : List Allocation} {p : Option (Nat × Int)} {t : Tree} {ids : List Nat} (h : TreeAt adr A p t ids) : ∀ q, p = some q → q.1 ∈ ids := by
  rintro q rfl
  cases t with
  | nil => exact absurd (treeAt_nil h).1 (by simp)
  | node => obtain ⟨k, _, _, _, _, _, hk, rfl, -⟩ := treeAt_node h; cases hk; exact List.mem_cons_self

theorem treeAt_target {A : List Allocation} {p : Option (Nat × Int)} {t : Tree} {ids : List Nat} (h : TreeAt adr A p t ids)
    (hs : ∀ i ∈ ids, BoxAddr (adr i) 40) : BoxTarget 40 A p := by
  cases t with
  | nil => obtain ⟨rfl, -⟩ := treeAt_nil h; trivial
  | node =>
    obtain ⟨k, pl, pr, _, _, pd, rfl, rfl, h2, h3, -⟩ := treeAt_node h
    exact ⟨hs k List.mem_cons_self, _, _, node_length _ _ _ _ _ h2, h3⟩

/-- The nodes of a tree are on the heap. -/
theorem treeAt_heap {A : List Allocation} : ∀ {t : Tree} {p : Option (Nat × Int)} {ids : List Nat},
    TreeAt adr A p t ids → ∀ k ∈ ids, ∃ al, A[k]? = some al ∧ al.kind = .Heap
  | .nil, _, _, h, k, hk => by obtain ⟨-, rfl⟩ := treeAt_nil h; cases hk
  | .node l c key v r, _, _, h, k, hk => by
    obtain ⟨j, _, _, il, ir, _, rfl, rfl, _, h3, _, _, h6, h7⟩ := treeAt_node h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, h3, rfl⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact treeAt_heap h6 k hk
      · exact treeAt_heap h7 k hk

theorem Sep.perm {ks js : List Nat} (h : Sep adr ks) (hp : js.Perm ks) : Sep adr js := fun i hi =>
  ⟨(h i (hp.subset hi)).1, fun j hj => (h i (hp.subset hi)).2 j (hp.subset hj)⟩

theorem Moved.refl {kx : Nat} {pre : List Allocation} {ids : List Nat} {n : Node} (h : NodeAt adr kd pre kx n ids) : Moved adr kd kx pre ids n pre :=
  ⟨rfl, fun _ _ _ => rfl, ids, h, List.Perm.refl _⟩

theorem Moved.trans {kx : Nat} {pre A B : List Allocation} {ids js : List Nat} {n m : Node} (h : Moved adr kd kx pre ids n A) (hj : js.Perm ids)
    (h' : Moved adr kd kx A js m B) : Moved adr kd kx pre ids m B := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨g1, g2, js', g3, g4⟩ := h'
  exact ⟨g1.trans h1, fun i hi hn => (g2 i hi (fun h => hn (hj.subset h))).trans (h2 i hi hn), js', g3, g4.trans hj⟩

/-! ## The rotations and the colour flip on trees -/

/-- `rotL` in memory: the two nodes are rewritten. -/
theorem moved_rotL {pre : List Allocation} {kx kr : Nat} {l rl rr : Tree} {c rc : Color} {key v rk rv : Int} {pl prl prr : Option (Nat × Int)} {il jl jr : List Nat}
    (hN : (kx :: (il ++ (kr :: (jl ++ jr)))).Nodup) (hx : kx < pre.length) (hr : kr < pre.length)
    (hk : MiniRust.I64 key) (hv : MiniRust.I64 v) (hk' : MiniRust.I64 rk) (hv' : MiniRust.I64 rv)
    (tl : TreeAt adr pre pl l il) (trl : TreeAt adr pre prl rl jl) (trr : TreeAt adr pre prr rr jr) :
    Moved adr kd kx pre (il ++ (kr :: (jl ++ jr))) (rotL ⟨l, c, key, v, .node rl rc rk rv rr⟩)
      ((pre.set kx (nodeA (some (kr, adr kr)) c rk rv prr pad0 (adr kx) kd)).set kr (nodeA pl rc key v prl pad0 (adr kr) .Heap)) := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or] at hN
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, ⟨⟨b2, b3⟩, b4, b5, b6⟩, b7⟩ := hN
  have fr : ∀ i, i ≠ kx → i ≠ kr → ∀ X Y, ((pre.set kx X).set kr Y)[i]? = pre[i]? := fun i h1 h2 X Y => by
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
  have nl : ∀ i ∈ il, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a1 hi, by rintro rfl; exact b7 _ hi _ (.inl rfl) rfl⟩
  have njl : ∀ i ∈ jl, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a3 hi, by rintro rfl; exact b2 hi⟩
  have njr : ∀ i ∈ jr, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a4 hi, by rintro rfl; exact b3 hi⟩
  refine ⟨by simp only [List.length_set], fun i h1 h2 => ?_, kr :: (il ++ jl) ++ jr,
    ⟨some (kr, adr kr), prr, kr :: (il ++ jl), jr, pad0, rfl, by simp, ?_, hk', hv', treeAt_mk (pl := pl) (pr := prl) (pd := pad0) (by simp) ?_ hk hv ?_ ?_, ?_⟩, ?_⟩
  · simp only [List.mem_append, List.mem_cons, not_or] at h2
    exact fr i h1 h2.2.1 _ _
  · rw [List.getElem?_set_ne (Ne.symm a2), List.getElem?_set_self hx]; rfl
  · exact List.getElem?_set_self (by rw [List.length_set]; exact hr)
  · exact tl.frame fun i hi => fr i (nl i hi).1 (nl i hi).2 _ _
  · exact trl.frame fun i hi => fr i (njl i hi).1 (njl i hi).2 _ _
  · exact trr.frame fun i hi => fr i (njr i hi).1 (njr i hi).2 _ _
  · simpa [List.append_assoc] using (List.perm_middle (a := kr) (l₁ := il) (l₂ := jl ++ jr)).symm

theorem moved_rotR {pre : List Allocation} {kx kr : Nat} {r rl rr : Tree} {c rc : Color} {key v rk rv : Int} {pr prl prr : Option (Nat × Int)} {ir jl jr : List Nat}
    (hN : (kx :: ((kr :: (jl ++ jr)) ++ ir)).Nodup) (hx : kx < pre.length) (hr : kr < pre.length)
    (hk : MiniRust.I64 key) (hv : MiniRust.I64 v) (hk' : MiniRust.I64 rk) (hv' : MiniRust.I64 rv)
    (tr : TreeAt adr pre pr r ir) (trl : TreeAt adr pre prl rl jl) (trr : TreeAt adr pre prr rr jr) :
    Moved adr kd kx pre ((kr :: (jl ++ jr)) ++ ir) (rotR ⟨.node rl rc rk rv rr, c, key, v, r⟩)
      ((pre.set kx (nodeA prl c rk rv (some (kr, adr kr)) pad0 (adr kx) kd)).set kr (nodeA prr rc key v pr pad0 (adr kr) .Heap)) := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or, List.cons_append] at hN
  obtain ⟨⟨a2, ⟨a3, a4⟩, a1⟩, ⟨⟨b2, b3⟩, b8⟩, ⟨b4, b5, b6⟩, b1, b7⟩ := hN
  have fr : ∀ i, i ≠ kx → i ≠ kr → ∀ X Y, ((pre.set kx X).set kr Y)[i]? = pre[i]? := fun i h1 h2 X Y => by
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
  have nr : ∀ i ∈ ir, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a1 hi, by rintro rfl; exact b8 hi⟩
  have njl : ∀ i ∈ jl, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a3 hi, by rintro rfl; exact b2 hi⟩
  have njr : ∀ i ∈ jr, i ≠ kx ∧ i ≠ kr := fun i hi => ⟨by rintro rfl; exact a4 hi, by rintro rfl; exact b3 hi⟩
  refine ⟨by simp only [List.length_set], fun i h1 h2 => ?_, jl ++ kr :: (jr ++ ir),
    ⟨prl, some (kr, adr kr), jl, kr :: (jr ++ ir), pad0, rfl, by simp, ?_, hk', hv', ?_, treeAt_mk (pl := prr) (pr := pr) (pd := pad0) (by simp) ?_ hk hv ?_ ?_⟩, ?_⟩
  · simp only [List.mem_append, List.mem_cons, not_or, List.cons_append] at h2
    exact fr i h1 h2.1 _ _
  · rw [List.getElem?_set_ne (Ne.symm a2), List.getElem?_set_self hx]; rfl
  · exact trl.frame fun i hi => fr i (njl i hi).1 (njl i hi).2 _ _
  · exact List.getElem?_set_self (by rw [List.length_set]; exact hr)
  · exact trr.frame fun i hi => fr i (njr i hi).1 (njr i hi).2 _ _
  · exact tr.frame fun i hi => fr i (nr i hi).1 (nr i hi).2 _ _
  · simpa [List.append_assoc] using (List.perm_middle (a := kr) (l₁ := jl) (l₂ := jr ++ ir))

theorem moved_flip {pre : List Allocation} {kx kl kr : Nat} {ll lr rl rr : Tree} {c lc rc : Color} {key v lk lv rk rv : Int} {pll plr prl prr : Option (Nat × Int)}
    {il jl ir jr : List Nat} {pd pdl pdr : Bytes} (hd : pd.length = 7) (hdl : pdl.length = 7) (hdr : pdr.length = 7)
    (hN : (kx :: ((kl :: (il ++ jl)) ++ (kr :: (ir ++ jr)))).Nodup) (hx : kx < pre.length) (hl : kl < pre.length) (hr : kr < pre.length)
    (hk : MiniRust.I64 key) (hv : MiniRust.I64 v) (hlk : MiniRust.I64 lk) (hlv : MiniRust.I64 lv) (hrk : MiniRust.I64 rk) (hrv : MiniRust.I64 rv)
    (t1 : TreeAt adr pre pll ll il) (t2 : TreeAt adr pre plr lr jl) (t3 : TreeAt adr pre prl rl ir) (t4 : TreeAt adr pre prr rr jr) :
    Moved adr kd kx pre ((kl :: (il ++ jl)) ++ (kr :: (ir ++ jr))) (flip ⟨.node ll lc lk lv lr, c, key, v, .node rl rc rk rv rr⟩)
      (((pre.set kl (nodeA pll c lk lv plr pdl (adr kl) .Heap)).set kx (nodeA (some (kl, adr kl)) rc key v (some (kr, adr kr)) pd (adr kx) kd)).set kr
        (nodeA prl c rk rv prr pdr (adr kr) .Heap)) := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, not_or, List.cons_append] at hN
  obtain ⟨⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩, ⟨⟨b1, b2⟩, b3, b4, b5⟩, -, ⟨⟨c1, c2⟩, -⟩, c3⟩ := hN
  have fr : ∀ i, i ≠ kx → i ≠ kl → i ≠ kr → ∀ X Y Z, (((pre.set kl X).set kx Y).set kr Z)[i]? = pre[i]? := fun i h1 h2 h3 X Y Z => by
    rw [List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h2)]
  refine ⟨by simp only [List.length_set], fun i h1 h2 => ?_, _,
    ⟨some (kl, adr kl), some (kr, adr kr), kl :: (il ++ jl), kr :: (ir ++ jr), pd, rfl, hd, ?_, hk, hv,
      treeAt_mk hdl ?_ hlk hlv (t1.frame fun i hi => ?_) (t2.frame fun i hi => ?_),
      treeAt_mk hdr ?_ hrk hrv (t3.frame fun i hi => ?_) (t4.frame fun i hi => ?_)⟩, List.Perm.refl _⟩
  · simp only [List.mem_append, List.mem_cons, not_or, List.cons_append] at h2
    exact fr i h1 h2.1 h2.2.2.1 _ _ _
  · rw [List.getElem?_set_ne (Ne.symm a4), List.getElem?_set_self (by rw [List.length_set]; exact hx)]; rfl
  · rw [List.getElem?_set_ne (Ne.symm b3), List.getElem?_set_ne a1, List.getElem?_set_self hl]
  · exact fr i (by rintro rfl; exact a2 hi) (by rintro rfl; exact b1 hi) (by rintro rfl; exact c3 _ (.inl hi) _ (.inl rfl) rfl) _ _ _
  · exact fr i (by rintro rfl; exact a3 hi) (by rintro rfl; exact b2 hi) (by rintro rfl; exact c3 _ (.inr hi) _ (.inl rfl) rfl) _ _ _
  · exact List.getElem?_set_self (by simp only [List.length_set]; exact hr)
  · exact fr i (by rintro rfl; exact a5 hi) (by rintro rfl; exact b4 hi) (by rintro rfl; exact c1 hi) _ _ _
  · exact fr i (by rintro rfl; exact a6 hi) (by rintro rfl; exact b5 hi) (by rintro rfl; exact c2 hi) _ _ _

/-! ## `is_red` and `flip_colors` -/

open scoped MiniRust.Simps.Sublist in
/-- **`Tree::is_red(&self)`** on the empty tree. -/
theorem isRed_nil_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsRed.Names) (hb : IsRed.Body prog ns) (hp : IsRed.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : Bytes),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes none ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init 0 none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IsRed.Tree_is_red ns) 8 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  minirust_run 40 then minirust_return_any

open scoped MiniRust.Simps.Sublist in
/-- **`Tree::is_red(&self)`** on a node of color `c`. -/
theorem isRed_node_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsRed.Names) (hb : IsRed.Body prog ns) (hp : IsRed.Ptrs fp ns) (l r' : Option (Nat × Int)) (c : Color) (key v : Int) (pd : Bytes) (hd : pd.length = 7) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : Bytes) (kn : Nat) (an : Int),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes (some (kn, an)) ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      pre[kn]? = some ⟨(nodeB l c key v r' pd).toArray, an, 8, .Heap, true, ()⟩ → BoxAddr an 40 →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (match c with | .red => 1 | .black => 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IsRed.Tree_is_red ns) 8 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx ax al kd dl dr kn an hk hslot hr h0 h1 hX hdl hax hrk hN han
  subst hk
  minirust_open hb hp
  obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := seven hd
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hl⟩ := optPtrBytes_eight l
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpr⟩ := optPtrBytes_eight r'
  node_bytes [hl, hpr] at hN
  minirust_facts
  simp only [soloMachine, callFrame1, ptrBytes, optPtrBytes, Array.replicate, List.replicate_succ, List.replicate_zero] at *
  cases c <;> simp only [colorB] at * <;> minirust_run 40 then minirust_return_any

/-- `is_red` at the link `p` of a tree. -/
theorem isRed_tree (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : IsRed.Names) (hb : IsRed.Body prog ns) (hp : IsRed.Ptrs fp ns) {adr : Nat → Int} (t : Tree) (p : Option (Nat × Int)) (ids : List Nat) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx : Nat) (ax : Int) (al : Align) (kd : AllocationKind) (dl dr : Bytes),
      pre.length = k → RetSlot pre r raddr 1 1 →
      LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(dl ++ optPtrBytes p ++ dr).toArray, ax, al, kd, true, ()⟩ →
      dl.length % 8 = 0 → BoxAddr ax (dl.length + 8 + dr.length) → kx ≠ r →
      TreeAt adr pre p t ids → (∀ i ∈ ids, BoxAddr (adr i) 40) →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if isRed t then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (IsRed.Tree_is_red ns) 8 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk hT hs
  cases t with
  | nil =>
    obtain ⟨rfl, -⟩ := treeAt_nil hT
    exact isRed_nil_summary o prog gp fp vp ns hb hp pre k r raddr x0 x1 acc cf callers nb ub n out kx ax al kd dl dr hk hslot hr h0 h1 hX hdl hax hrk
  | node l c key v r' =>
    obtain ⟨kn, pl, pr, il, ir, pd, rfl, rfl, h2, h3, -⟩ := treeAt_node hT
    have := isRed_node_summary o prog gp fp vp ns hb hp pl pr c key v pd h2 pre k r raddr x0 x1 acc cf callers nb ub n out kx ax al kd dl dr kn (adr kn)
      hk hslot hr h0 h1 hX hdl hax hrk h3 (hs kn List.mem_cons_self)
    cases c <;> exact this

/-- **Summary of `flip_colors(self)`**, `self` the node at `kx` with the children at `kl` and `kr`: the left child takes `self`'s color,
which `self` exchanges with the right child's. -/
theorem flip_summary (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : Flip.Names) (hb : Flip.Body prog ns) (hp : Flip.Ptrs fp ns)
    (ll lr rl rr : Option (Nat × Int)) (c lc rc : Color) (key v lk lv rk rv : Int) (pd pdl pdr : Bytes) (hd : pd.length = 7) (hdl : pdl.length = 7) (hdr : pdr.length = 7) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx kl kr : Nat) (ax al ar : Int) (kdx : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(nodeB (some (kl, al)) c key v (some (kr, ar)) pd).toArray, ax, 8, kdx, true, ()⟩ →
      pre[kl]? = some ⟨(nodeB ll lc lk lv lr pdl).toArray, al, 8, .Heap, true, ()⟩ →
      pre[kr]? = some ⟨(nodeB rl rc rk rv rr pdr).toArray, ar, 8, .Heap, true, ()⟩ →
      BoxAddr ax 40 → BoxAddr al 40 → BoxAddr ar 40 → (ax + 40 ≤ ar ∨ ar + 40 ≤ ax) →
      kx ≠ kl → kx ≠ kr → kl ≠ kr → kx ≠ r → kl ≠ r → kr ≠ r →
      Reaches o (CallExit prog gp fp vp
          (((pre.set kl ⟨(nodeB ll c lk lv lr pdl).toArray, al, 8, .Heap, true, ()⟩).set kx
            ⟨(nodeB (some (kl, al)) rc key v (some (kr, ar)) pd).toArray, ax, 8, kdx, true, ()⟩).set kr
            ⟨(nodeB rl c rk rv rr pdr).toArray, ar, 8, .Heap, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Flip.Node_flip_colors ns) 6 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx kl kr ax al ar kdx hk hslot hr h0 h1 hX hL hR hax hal har hdis hxl hxr hlr hx hl hrr
  subst hk
  minirust_open hb hp
  minirust_only [Flip.Node_flip_colors]
  obtain ⟨hrl, hS⟩ := hslot.elim0
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := seven hd
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, rfl⟩ := seven hdl
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, rfl⟩ := seven hdr
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, e1'⟩ := optPtrBytes_eight ll
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, e2'⟩ := optPtrBytes_eight lr
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, e3'⟩ := optPtrBytes_eight rl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, e4'⟩ := optPtrBytes_eight rr
  have s1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsMut_summary o prog gp fp vp ns.OptBoxAsMut _ h_OptBoxAsMut p_OptBoxAsMut (by decide) (some (kl, al))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kdx []
      (i64Bytes key ++ i64Bytes v ++ optPtrBytes (some (kr, ar)) ++ [colorB c] ++ [d0, d1, d2, d3, d4, d5, d6])
  have s2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefMutUnwrap_summary o prog gp fp vp ns.OptRefMutUnwrap _ h_OptRefMutUnwrap p_OptRefMutUnwrap (by decide) kx ax
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (nodeB (some (kl, al)) c key v (some (kr, ar)) [d0, d1, d2, d3, d4, d5, d6]) ax 8 kdx
  have s3 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxAsMut_summary o prog gp fp vp ns.OptBoxAsMut _ h_OptBoxAsMut p_OptBoxAsMut (by decide) (some (kr, ar))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kdx (optPtrBytes (some (kl, al)) ++ i64Bytes key ++ i64Bytes v)
      ([colorB c] ++ [d0, d1, d2, d3, d4, d5, d6])
  have s4 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optRefMutUnwrap_summary o prog gp fp vp ns.OptRefMutUnwrap _ h_OptRefMutUnwrap p_OptRefMutUnwrap (by decide) kx (ax + 24)
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (nodeB (some (kl, al)) c key v (some (kr, ar)) [d0, d1, d2, d3, d4, d5, d6]) ax 8 kdx
  have s5 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapColor_summary o prog gp fp vp ns.SwapColor h_SwapColor p_SwapColor c rc
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap
      (optPtrBytes (some (kl, al)) ++ i64Bytes key ++ i64Bytes v ++ optPtrBytes (some (kr, ar))) [d0, d1, d2, d3, d4, d5, d6]
      (optPtrBytes rl ++ i64Bytes rk ++ i64Bytes rv ++ optPtrBytes rr) [f0, f1, f2, f3, f4, f5, f6]
  clear hslot hd hdl hdr
  node_bytes [e1', e2', e3', e4'] at hX hL hR s1 s2 s3 s4 s5 ⊢
  simp only [Option.map_some, optPtrBytes_some, ptrBytes] at s1 s3
  have hc1 : Flip.c1 = 8 := rfl
  minirust_facts
  cases c
  all_goals
    simp only [soloMachine, callFrame1, colorB] at *
    minirust_walk_at [OptBoxAsMut.Option_as_mut] s1 entering 2
    minirust_walk_at [OptRefMutUnwrap.Option_unwrap] s2 entering 2
    minirust_walk_at [OptBoxAsMut.Option_as_mut] s3 entering 2
    minirust_walk_at [OptRefMutUnwrap.Option_unwrap] s4 entering 2
    minirust_walk_at [SwapColor.mem_swap] s5 entering 3
    minirust_walk_to []
    minirust_return_zst


section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- **Summary of `rotate_left(self)`**, `self` the node at `kx` whose right child is the node at `kr`: the two nodes exchange
their contents, so that `self` is the rotated tree's root. -/
theorem rotate_left_summary (ns : RotL.Names) (hb : RotL.Body prog ns) (hp : RotL.Ptrs fp ns)
    (l rl rr : Option (Nat × Int)) (c rc : Color) (key v rk rv : Int) (pd pd' : Bytes) (hd : pd.length = 7) (hd' : pd'.length = 7)
    (hk1 : MiniRust.I64 key) (hv1 : MiniRust.I64 v) (hrk : MiniRust.I64 rk) (hrv : MiniRust.I64 rv) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx kr : Nat) (ax ar : Int) (kdx : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(nodeB l c key v (some (kr, ar)) pd).toArray, ax, 8, kdx, true, ()⟩ →
      pre[kr]? = some ⟨(nodeB rl rc rk rv rr pd').toArray, ar, 8, .Heap, true, ()⟩ →
      BoxAddr ax 40 → BoxAddr ar 40 → (ax + 40 ≤ ar ∨ ar + 40 ≤ ax) →
      BoxTarget 40 pre l → BoxTarget 40 pre rl → BoxTarget 40 pre rr →
      Apart kx kr l → Apart kx kr rl → Apart kx kr rr → kx ≠ kr → kx ≠ r → kr ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(nodeB (some (kr, ar)) c rk rv rr pad0).toArray, ax, 8, kdx, true, ()⟩).set kr
            ⟨(nodeB l rc key v rl pad0).toArray, ar, 8, .Heap, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotL.Node_rotate_left ns) 11 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx kr ax ar kdx hk hslot hr h0 h1 hX hR hax har hdis bl brl brr nl nrl nrr hxr hx hrr
  subst hk
  minirust_open hb hp
  minirust_only [RotL.Node_rotate_left, RotL.ptr_drop_in_place]
  obtain ⟨hrl, hS⟩ := hslot.elim0
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := seven hd
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, rfl⟩ := seven hd'
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hl⟩ := optPtrBytes_eight l
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpl⟩ := optPtrBytes_eight rl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hpr⟩ := optPtrBytes_eight rr
  have n1 : ∀ i, l = some i → kx ≠ i.1 := fun i h => (nl i h).1
  have n2 : ∀ i, rl = some i → kx ≠ i.1 := fun i h => (nrl i h).1
  have n3 : ∀ i, rr = some i → kx ≠ i.1 := fun i h => (nrr i h).1
  have m1 : ∀ i, l = some i → kr ≠ i.1 := fun i h => (nl i h).2
  have m2 : ∀ i, rl = some i → kr ≠ i.1 := fun i h => (nrl i h).2
  have m3 : ∀ i, rr = some i → kr ≠ i.1 := fun i h => (nrr i h).2
  have n0 : ∀ i, (none : Option (Nat × Int)) = some i → kx ≠ i.1 := fun i h => by cases h
  have s1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxMemTake_summary o prog gp fp vp ns.OptBoxMemTake _ h_OptBoxMemTake p_OptBoxMemTake (by decide) (some (kr, ar))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kdx (optPtrBytes l ++ i64Bytes key ++ i64Bytes v)
      ([colorB c] ++ [d0, d1, d2, d3, d4, d5, d6])
  have s2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxUnwrap_summary o prog gp fp vp ns.OptBoxUnwrap _ h_OptBoxUnwrap p_OptBoxUnwrap (by decide) kr ar
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have s3 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapTree_summary o prog gp fp vp ns.SwapTree h_SwapTree p_SwapTree none rl
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap (optPtrBytes l ++ i64Bytes key ++ i64Bytes v)
      ([colorB c] ++ [d0, d1, d2, d3, d4, d5, d6]) [] (i64Bytes rk ++ i64Bytes rv ++ optPtrBytes rr ++ [colorB rc] ++ [e0, e1, e2, e3, e4, e5, e6])
  have s4 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapNode_summary o prog gp fp vp ns.SwapNode h_SwapNode p_SwapNode l none rl rr c rc key rk v rv [d0, d1, d2, d3, d4, d5, d6]
      [e0, e1, e2, e3, e4, e5, e6] rfl rfl hk1 hrk hv1 hrv pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap
  have s5 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapColor_summary o prog gp fp vp ns.SwapColor h_SwapColor p_SwapColor rc c
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap (optPtrBytes none ++ i64Bytes rk ++ i64Bytes rv ++ optPtrBytes rr)
      pad0 (optPtrBytes l ++ i64Bytes key ++ i64Bytes v ++ optPtrBytes rl) pad0
  have hcomm : ∀ (P : List Allocation) C D, (P.set kr C).set kx D = (P.set kx D).set kr C := fun P C D => List.set_comm _ _ hxr.symm
  clear hslot hd hd' nl nrl nrr
  node_bytes [hl, hpl, hpr] at hX hR s1 s2 s3 s4 s5 ⊢
  minirust_facts
  simp only [soloMachine, callFrame1] at ⊢
  minirust_walk_at [OptBoxMemTake.mem_take] s1 entering 2
  minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
  minirust_walk_at [SwapTree.mem_swap] s3 entering 3
  minirust_walk_at [SwapNode.mem_swap] s4 entering 3
  minirust_walk_at [SwapColor.mem_swap] s5 entering 3
  minirust_walk_to []
  minirust_return_zst
/-- **Summary of `rotate_right(self)`**, `self` the node at `kx` whose left child is the node at `kr`: the two nodes exchange
their contents, so that `self` is the rotated tree's root. -/
theorem rotate_right_summary (ns : RotR.Names) (hb : RotR.Body prog ns) (hp : RotR.Ptrs fp ns)
    (r₁ rl rr : Option (Nat × Int)) (c rc : Color) (key v rk rv : Int) (pd pd' : Bytes) (hd : pd.length = 7) (hd' : pd'.length = 7)
    (hk1 : MiniRust.I64 key) (hv1 : MiniRust.I64 v) (hrk : MiniRust.I64 rk) (hrv : MiniRust.I64 rv) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (n : Nat) (out : String)
      (kx kr : Nat) (ax ar : Int) (kdx : AllocationKind),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      pre[kx]? = some ⟨(nodeB (some (kr, ar)) c key v r₁ pd).toArray, ax, 8, kdx, true, ()⟩ →
      pre[kr]? = some ⟨(nodeB rl rc rk rv rr pd').toArray, ar, 8, .Heap, true, ()⟩ →
      BoxAddr ax 40 → BoxAddr ar 40 → (ax + 40 ≤ ar ∨ ar + 40 ≤ ax) →
      BoxTarget 40 pre r₁ → BoxTarget 40 pre rl → BoxTarget 40 pre rr →
      Apart kx kr r₁ → Apart kx kr rl → Apart kx kr rr → kx ≠ kr → kx ≠ r → kr ≠ r →
      Reaches o (CallExit prog gp fp vp
          ((pre.set kx ⟨(nodeB rl c rk rv (some (kr, ar)) pad0).toArray, ax, 8, kdx, true, ()⟩).set kr
            ⟨(nodeB rr rc key v r₁ pad0).toArray, ar, 8, .Heap, true, ()⟩) r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx ax).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (RotR.Node_rotate_right ns) 11 k x0 x1 nb ub r raddr :: cf :: callers) out n) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub n out kx kr ax ar kdx hk hslot hr h0 h1 hX hR hax har hdis bl brl brr nl nrl nrr hxr hx hrr
  subst hk
  minirust_open hb hp
  minirust_only [RotR.Node_rotate_right, RotR.ptr_drop_in_place]
  obtain ⟨hrl, hS⟩ := hslot.elim0
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := seven hd
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, rfl⟩ := seven hd'
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hl⟩ := optPtrBytes_eight r₁
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hpl⟩ := optPtrBytes_eight rl
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hpr⟩ := optPtrBytes_eight rr
  have n1 : ∀ i, r₁ = some i → kx ≠ i.1 := fun i h => (nl i h).1
  have n2 : ∀ i, rl = some i → kx ≠ i.1 := fun i h => (nrl i h).1
  have n3 : ∀ i, rr = some i → kx ≠ i.1 := fun i h => (nrr i h).1
  have m1 : ∀ i, r₁ = some i → kr ≠ i.1 := fun i h => (nl i h).2
  have m2 : ∀ i, rl = some i → kr ≠ i.1 := fun i h => (nrl i h).2
  have m3 : ∀ i, rr = some i → kr ≠ i.1 := fun i h => (nrr i h).2
  have n0 : ∀ i, (none : Option (Nat × Int)) = some i → kx ≠ i.1 := fun i h => by cases h
  have s1 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxMemTake_summary o prog gp fp vp ns.OptBoxMemTake _ h_OptBoxMemTake p_OptBoxMemTake (by decide) (some (kr, ar))
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx ax 8 kdx []
      (i64Bytes key ++ i64Bytes v ++ optPtrBytes r₁ ++ [colorB c] ++ [d0, d1, d2, d3, d4, d5, d6])
  have s2 := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    optBoxUnwrap_summary o prog gp fp vp ns.OptBoxUnwrap _ h_OptBoxUnwrap p_OptBoxUnwrap (by decide) kr ar
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out'
  have s3 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapTree_summary o prog gp fp vp ns.SwapTree h_SwapTree p_SwapTree none rr
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap [] (i64Bytes key ++ i64Bytes v ++ optPtrBytes r₁ ++ [colorB c] ++ [d0, d1, d2, d3, d4, d5, d6])
      (optPtrBytes rl ++ i64Bytes rk ++ i64Bytes rv) ([colorB rc] ++ [e0, e1, e2, e3, e4, e5, e6])
  have s4 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapNode_summary o prog gp fp vp ns.SwapNode h_SwapNode p_SwapNode rr rl r₁ none c rc key rk v rv [d0, d1, d2, d3, d4, d5, d6]
      [e0, e1, e2, e3, e4, e5, e6] rfl rfl hk1 hrk hv1 hrv pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap
  have s5 := fun pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' =>
    swapColor_summary o prog gp fp vp ns.SwapColor h_SwapColor p_SwapColor rc c
      pre' k' r'' raddr' x0' x1' x2' acc' cf' callers' nb' ub' c' out' kx kr ax ar 8 8 kdx .Heap (optPtrBytes rl ++ i64Bytes rk ++ i64Bytes rv ++ optPtrBytes none)
      pad0 (optPtrBytes rr ++ i64Bytes key ++ i64Bytes v ++ optPtrBytes r₁) pad0
  have hcomm : ∀ (P : List Allocation) C D, (P.set kr C).set kx D = (P.set kx D).set kr C := fun P C D => List.set_comm _ _ hxr.symm
  clear hslot hd hd' nl nrl nrr
  node_bytes [hl, hpl, hpr] at hX hR s1 s2 s3 s4 s5 ⊢
  minirust_facts
  simp only [soloMachine, callFrame1] at ⊢
  minirust_walk_at [OptBoxMemTake.mem_take] s1 entering 2
  minirust_walk_at [OptBoxUnwrap.Option_unwrap] s2 entering 2
  minirust_walk_at [SwapTree.mem_swap] s3 entering 3
  minirust_walk_at [SwapNode.mem_swap] s4 entering 3
  minirust_walk_at [SwapColor.mem_swap] s5 entering 3
  minirust_walk_to []
  minirust_return_zst
end

def step1 (n : Node) : Node := if isRed n.right && !isRed n.left then rotL n else n
def step2 (n : Node) : Node := if isRed n.left && isRed (leftOf n.left) then rotR n else n
def step3 (n : Node) : Node := if isRed n.left && isRed n.right then flip n else n

/-- What `balance` computes. -/
def bal (n : Node) : Node := step3 (step2 (step1 n))

/-- Same mappings, invariants kept, same height. -/
def Same (n m : Node) : Prop := n.same_mappings m ∧ (n.internal_invariant → m.internal_invariant) ∧ n.height = m.height

theorem Same.refl (n : Node) : Same n n := ⟨fun _ _ => Iff.rfl, id, rfl⟩
theorem Same.trans {a b c : Node} (h : Same a b) (g : Same b c) : Same a c :=
  ⟨fun k v => (h.1 k v).trans (g.1 k v), g.2.1 ∘ h.2.1, h.2.2.trans g.2.2⟩

theorem same_step1 (n : Node) : Same n (step1 n) := by
  unfold step1
  split
  · rename_i h
    rcases n with ⟨l, c, k, v, _ | ⟨xl, _ | _, xk, xv, xr⟩⟩ <;> simp [isRed] at h
    refine ⟨fun a b => ?_, ?_, ?_⟩
    · simp only [rotL, Node.has_mapping, Tree.has_mapping]; tauto
    · simp only [rotL, Node.internal_invariant, Node.bst_invariant, Node.bst_invariant_here, Tree.bst_invariant, Node.height_invariant,
        Node.height_invariant_here, Tree.height_invariant, Tree.has_mapping, Problems.SV0005.Tree.height]
      rintro ⟨⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩, h8, h9, h10, h11, h12⟩
      have hk : k < xk := h2 xk xv (.inr (.inr ⟨rfl, rfl⟩))
      refine ⟨⟨⟨?_, h5⟩, ⟨⟨h1, fun a b h => h2 a b (.inl h)⟩, h3, h6⟩, h7⟩, by omega, ⟨by omega, h9, h11⟩, h12⟩
      rintro a b (h | h | ⟨rfl, rfl⟩)
      · exact (h1 a b h).trans hk
      · exact h4 a b h
      · exact hk
    · cases c <;> simp [rotL, Node.height, Problems.SV0005.Tree.height]
  · exact Same.refl n

theorem same_step2 (n : Node) : Same n (step2 n) := by
  unfold step2
  split
  · rename_i h
    rcases n with ⟨_ | ⟨xl, _ | _, xk, xv, xr⟩, c, k, v, r⟩ <;> simp [isRed] at h
    refine ⟨fun a b => ?_, ?_, ?_⟩
    · simp only [rotR, Node.has_mapping, Tree.has_mapping]; tauto
    · simp only [rotR, Node.internal_invariant, Node.bst_invariant, Node.bst_invariant_here, Tree.bst_invariant, Node.height_invariant,
        Node.height_invariant_here, Tree.height_invariant, Tree.has_mapping, Problems.SV0005.Tree.height]
      rintro ⟨⟨⟨h1, h2⟩, ⟨⟨h4, h5⟩, h6, h7⟩, h3⟩, h8, ⟨h9, h10, h11⟩, h12⟩
      have hk : xk < k := h1 xk xv (.inr (.inr ⟨rfl, rfl⟩))
      refine ⟨⟨⟨h4, ?_⟩, h6, ⟨fun a b h => h1 a b (.inr (.inl h)), h2⟩, h7, h3⟩, by omega, h10, by omega, h11, h12⟩
      rintro a b (h | h | ⟨rfl, rfl⟩)
      · exact h5 a b h
      · exact hk.trans (h2 a b h)
      · exact hk
    · cases c <;> simp [rotR, Node.height, Problems.SV0005.Tree.height]
  · exact Same.refl n

/-- `flip_colors` keeps the height only on a black node: with two red children, `pre` excludes a red one. -/
theorem same_step3 (n : Node) (hn : isRed n.left = true → isRed n.right = true → n.color = .black) : Same n (step3 n) := by
  unfold step3
  split
  · rename_i h
    rcases n with ⟨_ | ⟨ll, _ | _, lk, lv, lr⟩, c, k, v, _ | ⟨rl, _ | _, rk, rv, rr⟩⟩ <;> simp [isRed] at h
    obtain rfl : c = .black := hn rfl rfl
    refine ⟨fun a b => ?_, ?_, ?_⟩
    · simp only [flip, Node.has_mapping, Tree.has_mapping]
    · simp only [flip, Node.internal_invariant, Node.bst_invariant, Node.bst_invariant_here, Tree.bst_invariant, Node.height_invariant,
        Node.height_invariant_here, Tree.height_invariant, Tree.has_mapping, Problems.SV0005.Tree.height]
      rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
    · simp [flip, Node.height, Problems.SV0005.Tree.height]
  · exact Same.refl n

/-- After the rotations, a red node has no two red children. -/
theorem step2_black (n : Node) (h : pre n) : isRed (step2 (step1 n)).left = true → isRed (step2 (step1 n)).right = true →
    (step2 (step1 n)).color = .black := by
  obtain ⟨-, h1, h2, h3⟩ := h
  rcases n with ⟨_ | ⟨_ | ⟨lll, _ | _, llk, llv, llr⟩, _ | _, lk, lv, lr⟩, _ | _, k, v, _ | ⟨_ | ⟨rll, _ | _, rlk, rlv, rlr⟩, _ | _, rk, rv, _ | ⟨rrl, _ | _, rrk, rrv, rrr⟩⟩⟩ <;>
    simp_all [step1, step2, isRed, leftOf, rotL, rotR, Tree.color, Tree.color_invariant, Node.color_invariant_here]

theorem spec_ok (n : Node) (h : pre n) : post n (bal n) := by
  have hs : Same n (bal n) := ((same_step1 n).trans (same_step2 _)).trans (same_step3 _ (step2_black n h))
  refine ⟨hs.1, hs.2.1 h.1, hs.2.2, ?_⟩
  clear hs
  obtain ⟨-, h1, h2, h3⟩ := h
  rcases n with ⟨_ | ⟨_ | ⟨lll, _ | _, llk, llv, llr⟩, _ | _, lk, lv, lr⟩, _ | _, k, v, _ | ⟨_ | ⟨rll, _ | _, rlk, rlv, rlr⟩, _ | _, rk, rv, _ | ⟨rrl, _ | _, rrk, rrv, rrr⟩⟩⟩ <;>
    simp_all [bal, step1, step2, step3, isRed, leftOf, rotL, rotR, flip, Tree.color, Tree.color_invariant, Node.color_invariant_here, cpn, CP.match_n, CP.match_t,
      Node.color_invariant]

/-! ## `balance`

Its three steps are three runs, from one block to another, that keep the invariant `Inv`. -/

/-- The frame of `balance` at block `b`, statement `s`: outside of the steps only four locals are live, in the allocations from `k` on. -/
def balFrame (ns : Balance.Names) (b s k : Nat) (x0 x1 x25 x26 : Int) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) : StackFrame BasicMemory :=
  { func := Balance.Node_balance ns
    locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨25⟩, ⟨x25, some (⟨k + 2⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨k + 3⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
    next_block := ⟨b⟩
    next_stmt := s
    extra := () }

/-- **The memory `M` between two steps**: the caller's `k` allocations as in `pre` but for the node's, which hold `n`; the four locals; dead ones. -/
def Inv (adr : Nat → Int) (kd : AllocationKind) (pre : List Allocation) (kx : Nat) (ids : List Nat) (n : Node) (k : Nat) (x0 x1 x25 x26 : Int) (M : List Allocation) : Prop :=
  ∃ ids' w25 w26, ids'.Perm ids ∧ NodeAt adr kd M kx n ids' ∧ (∀ i, i < k → i ≠ kx → i ∉ ids → M[i]? = pre[i]?) ∧
    M[k]? = some ⟨#[], x0, 1, .Stack, true, ()⟩ ∧ M[k + 1]? = some ⟨(ptrBytes kx (adr kx)).toArray, x1, 8, .Stack, true, ()⟩ ∧
    M[k + 2]? = some ⟨w25, x25, 8, .Stack, true, ()⟩ ∧ M[k + 3]? = some ⟨w26, x26, 8, .Stack, true, ()⟩ ∧ w25.size = 8 ∧ w26.size = 8 ∧
    ∀ i a, k + 4 ≤ i → M[i]? = some a → a.live = false ∧ a.kind = .Stack

theorem nodeAt_lt {A : List Allocation} {kx : Nat} {n : Node} {ids : List Nat} (h : NodeAt adr kd A kx n ids) : ∀ i ∈ ids, i < A.length := by
  obtain ⟨_, _, _, _, _, rfl, _, _, _, _, hl, hr⟩ := h
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨_, h, _⟩ := treeAt_heap hl i hi; exact (List.getElem?_eq_some_iff.mp h).1
  · obtain ⟨_, h, _⟩ := treeAt_heap hr i hi; exact (List.getElem?_eq_some_iff.mp h).1

theorem NodeAt.frame {A A' : List Allocation} {kx : Nat} {n : Node} {ids : List Nat} (h : NodeAt adr kd A kx n ids) (hx : A'[kx]? = A[kx]?)
    (hf : ∀ i ∈ ids, A'[i]? = A[i]?) : NodeAt adr kd A' kx n ids := by
  obtain ⟨pl, pr, il, ir, pd, rfl, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨pl, pr, il, ir, pd, rfl, h1, by rw [hx]; exact h2, h3, h4, h5.frame fun i hi => hf i (List.mem_append_left _ hi),
    h6.frame fun i hi => hf i (List.mem_append_right _ hi)⟩

/-- A step: the locals 25 and 26 written (`M₁`), then the nodes moved (`A`), and the step's own locals `J`, dead. -/
theorem Inv.step {pre M M₁ A J : List Allocation} {kx : Nat} {ids ids' : List Nat} {n' : Node} {k : Nat} {x0 x1 x25 x26 : Int} {w25 w26 : Array (AbstractByte BasicProvenance)}
    (hp : ids'.Perm ids) (hx : kx < k) (hi : ∀ i ∈ ids', i < k)
    (hf : ∀ i, i < k → i ≠ kx → i ∉ ids → M[i]? = pre[i]?) (h0 : M[k]? = some ⟨#[], x0, 1, .Stack, true, ()⟩)
    (h1 : M[k + 1]? = some ⟨(ptrBytes kx (adr kx)).toArray, x1, 8, .Stack, true, ()⟩)
    (hd : ∀ i a, k + 4 ≤ i → M[i]? = some a → a.live = false ∧ a.kind = .Stack) (hl : k + 4 ≤ M.length)
    (hM₁ : M₁ = (M.set (k + 2) ⟨w25, x25, 8, .Stack, true, ()⟩).set (k + 3) ⟨w26, x26, 8, .Stack, true, ()⟩) (s1 : w25.size = 8) (s2 : w26.size = 8)
    (hA : Moved adr kd kx M₁ ids' n' A) (hJ : ∀ a ∈ J, a.live = false ∧ a.kind = .Stack) : Inv adr kd pre kx ids n' k x0 x1 x25 x26 (A ++ J) := by
  subst hM₁
  obtain ⟨a1, a2, js, a3, a4⟩ := hA
  simp only [List.length_set] at a1
  have get : ∀ i, i < M.length → i ≠ kx → i ∉ ids' → (A ++ J)[i]? = ((M.set (k + 2) ⟨w25, x25, 8, .Stack, true, ()⟩).set (k + 3) ⟨w26, x26, 8, .Stack, true, ()⟩)[i]? :=
    fun i h h' h'' => by rw [List.getElem?_append_left (by omega), a2 i h' h'']
  have ni : ∀ i, k ≤ i → i ∉ ids' := fun i h h' => by have := hi i h'; omega
  refine ⟨js, w25, w26, a4.trans hp, a3.frame ?_ ?_, fun i h h' h'' => ?_, ?_, ?_, ?_, ?_, s1, s2, fun i a h h' => ?_⟩
  · rw [List.getElem?_append_left (by omega)]
  · intro i h
    rw [List.getElem?_append_left (by have := hi i (a4.subset h); omega)]
  · rw [get i (by omega) h' (fun h => h'' (hp.subset h)), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hf i h h' h'']
  · rw [get k (by omega) (by omega) (ni _ (Nat.le_refl _)), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h0]
  · rw [get _ (by omega) (by omega) (ni _ (by omega)), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), h1]
  · rw [get _ (by omega) (by omega) (ni _ (by omega)), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [get _ (by omega) (by omega) (ni _ (by omega)), List.getElem?_set_self (by rw [List.length_set]; omega)]
  · by_cases hlt : i < M.length
    · rw [get i hlt (by omega) (ni i (by omega)), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at h'
      exact hd i a h h'
    · rw [List.getElem?_append_right (by omega)] at h'
      exact hJ a (List.mem_of_getElem? h')

theorem set_same {M : List Allocation} {i j : Nat} {a b : Allocation} (h1 : M[i]? = some a) (h2 : M[j]? = some b) : M = (M.set i a).set j b := by
  rw [List.set_eq_self_of_getElem? h1, List.set_eq_self_of_getElem? h2]

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The machine at the end of a run: a definition of its own, so that the memory in a postcondition is not taken for the current one. -/
def balMachine (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Balance.Names) (b s k : Nat) (x0 x1 x25 x26 : Int) (nb : BbName) (ub : Option BbName) (r : Nat)
    (raddr : Int) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (M : List Allocation) (acc : List Access) (out : String) (c : Nat) :
    Machine BasicMemory :=
  soloMachine prog gp fp vp M acc (balFrame ns b s k x0 x1 x25 x26 nb ub r raddr :: cf :: callers) out c

/-- A run of `balance` from block `b`, statement `s`, with the node `n`, to block `b'`, statement `s'`, with the node `n'`. -/
def Run (ns : Balance.Names) (b s b' s' : Nat) (n n' : Node) : Prop :=
  ∀ (adr : Nat → Int) (kd : AllocationKind) (pre : List Allocation) (kx : Nat) (ids : List Nat) (k r : Nat) (raddr x0 x1 x25 x26 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (M : List Allocation),
    (kx :: ids).Nodup → Sep adr (kx :: ids) → (∀ i ∈ kx :: ids, i < k) → LocalAddr x1 8 8 → LocalAddr x25 8 8 → LocalAddr x26 8 8 →
    Inv adr kd pre kx ids n k x0 x1 x25 x26 M →
    Reaches o (fun m => ∃ M' acc' c', Inv adr kd pre kx ids n' k x0 x1 x25 x26 M' ∧
        m = balMachine prog gp fp vp ns b' s' k x0 x1 x25 x26 nb ub r raddr cf callers M' acc' out c')
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp M acc (balFrame ns b s k x0 x1 x25 x26 nb ub r raddr :: cf :: callers) out c)

theorem Run.trans {o : Oracle} {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Balance.Names} {b s b' s' b'' s'' : Nat} {n n' n'' : Node}
    (h : Run o prog gp fp vp ns b s b' s' n n') (h' : Run o prog gp fp vp ns b' s' b'' s'' n' n'') : Run o prog gp fp vp ns b s b'' s'' n n'' := by
  intro adr kd pre kx ids k r raddr x0 x1 x25 x26 acc cf callers nb ub c out M h1 h2 h3 h4 h5 h6 hI
  refine Reaches.bind (h adr kd pre kx ids k r raddr x0 x1 x25 x26 acc cf callers nb ub c out M h1 h2 h3 h4 h5 h6 hI) ?_
  rintro m ⟨M', acc', c', hI', rfl⟩
  exact h' adr kd pre kx ids k r raddr x0 x1 x25 x26 acc' cf callers nb ub c' out M' h1 h2 h3 h4 h5 h6 hI'

/-- Eight bytes of a local, one by one (the executor reads and writes them by position). -/
theorem eight_bytes {w : Array (AbstractByte BasicProvenance)} (h : w.size = 8) : ∃ a b c d e f g i, w = #[a, b, c, d, e, f, g, i] := by
  obtain ⟨l⟩ := w
  match l, h with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨a, b, c, d, e, f, g, i, rfl⟩

/-- `node_bytes` for lookups and memories that name a node by `nodeA`. -/
macro "tree_bytes " "[" es:term,* "]" " at " hs:(ppSpace colGt Lean.Parser.Tactic.locationHyp) : tactic => `(tactic| (
  simp only [nodeA] at $hs
  node_bytes [$es,*] at $hs))

set_option hygiene false in
/-- The start of a run: the invariant taken apart. -/
macro "run_open" : tactic => `(tactic| (
  intro adr kd pre kx ids₀ k r raddr x0 x1 x25 x26 acc cf callers nb ub c out M hN₀ hS₀ hlt₀ h1 h25 h26 hI
  minirust_open hb hp
  minirust_only [Balance.Node_balance]
  obtain ⟨ids, w25, w26, hperm, ⟨pl, pr, il, ir, pd, rfl, hpd, hX, hkey, hval, hTl, hTr⟩, hfr, hM0, hM1, hM25, hM26, z25, z26, hdead⟩ := hI
  have hpc := hperm.cons kx
  have hN := hpc.nodup_iff.mpr hN₀
  have hS := hS₀.perm hpc
  have hlt : ∀ i ∈ kx :: (il ++ ir), i < k := fun i hi => hlt₀ i (hpc.subset hi)
  have hkx : kx < k := hlt kx List.mem_cons_self
  have hlen : k + 4 ≤ M.length := by have := (List.getElem?_eq_some_iff.mp hM26).1; omega
  have hax := (hS kx List.mem_cons_self).1
  have hal : ∀ i ∈ il, BoxAddr (adr i) 40 := fun i hi => (hS i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))).1
  have har : ∀ i ∈ ir, BoxAddr (adr i) 40 := fun i hi => (hS i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))).1
  have ne1 : kx ≠ k + 1 := by omega
  have ne2 : kx ≠ k + 2 := by omega
  have ne3 : kx ≠ k + 3 := by omega
  have cv : ∀ {A J n' w w'} {M₁ : List Allocation}, M₁ = (M.set (k + 2) ⟨w, x25, 8, .Stack, true, ()⟩).set (k + 3) ⟨w', x26, 8, .Stack, true, ()⟩ → w.size = 8 → w'.size = 8 →
      Moved adr kd kx M₁ (il ++ ir) n' A → (∀ a ∈ J, a.live = false ∧ a.kind = .Stack) → Inv adr kd pre kx ids₀ n' k x0 x1 x25 x26 (A ++ J) :=
    fun h1 h2 h3 h4 h5 => Inv.step hperm hkx (fun i hi => hlt i (List.mem_cons_of_mem _ hi)) hfr hM0 hM1 hdead hlen h1 h2 h3 h4 h5
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := eight_bytes z25
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := eight_bytes z26
  have hc0 : Balance.c0 = 40 := rfl
  have hc1 : Balance.c1 = 8 := rfl
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := seven hpd
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, hql⟩ := optPtrBytes_eight pl
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hqr⟩ := optPtrBytes_eight pr))

end

theorem TreeAt.append {A L : List Allocation} {p : Option (Nat × Int)} {t : Tree} {ids : List Nat} (h : TreeAt adr A p t ids) : TreeAt adr (A ++ L) p t ids :=
  h.frame fun i hi => by
    obtain ⟨_, h1, _⟩ := treeAt_heap h i hi
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1

theorem TreeAt.set2 {A : List Allocation} {p : Option (Nat × Int)} {t : Tree} {ids : List Nat} {k : Nat} (h : TreeAt adr A p t ids) (hi : ∀ i ∈ ids, i < k)
    (X Y : Allocation) : TreeAt adr ((A.set (k + 2) X).set (k + 3) Y) p t ids :=
  h.frame fun i h' => by have := hi i h'; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

theorem NodeAt.set2 {A : List Allocation} {kx : Nat} {n : Node} {ids : List Nat} {k : Nat} (h : NodeAt adr kd A kx n ids) (hx : kx < k) (hi : ∀ i ∈ ids, i < k)
    (X Y : Allocation) : NodeAt adr kd ((A.set (k + 2) X).set (k + 3) Y) kx n ids :=
  h.frame (by rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
    fun i h' => by have := hi i h'; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- A tree in the callee's memory, from the tree in `M` (or in `M` with the locals written: a hypothesis `∀ X Y, …`). -/
macro_rules
  | `(tactic| minirust_call_side_ext) => `(tactic| (
      (repeat refine TreeAt.append ?_)
      first | assumption | (apply_assumption; done)))

/-- The end of a run: the invariant from what the calls left (`h`: the nodes moved; `hw`: the locals 25 and 26). -/
macro "run_close " cv:ident hw:term ", " s1:term ", " s2:term ", " h:term : tactic => `(tactic| (
  refine Reaches.here (M := BasicMemory) ⟨_, _, _, ?_, rfl⟩
  refine $cv $hw $s1 $s2 $h ?_
  first | minirust_junk_parts | minirust_junk_dead | simp))

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The first step: `if self.right.is_red() && !self.left.is_red() { self.rotate_left() }`. -/
theorem run1 (ns : Balance.Names) (hb : Balance.Body prog ns) (hp : Balance.Ptrs fp ns) (n : Node) : Run o prog gp fp vp ns 0 0 9 3 n (step1 n) := by
  rcases n with ⟨l, col, key, v, r'⟩
  run_open
  dsimp only at *
  have hNA : Moved adr kd kx M (il ++ ir) ⟨l, col, key, v, r'⟩ M := Moved.refl ⟨pl, pr, il, ir, _, rfl, rfl, hX, hkey, hval, hTl, hTr⟩
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) l pl il
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd [] (i64Bytes key ++ i64Bytes v ++ optPtrBytes pr ++ [colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
  have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) r' pr ir
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd (optPtrBytes pl ++ i64Bytes key ++ i64Bytes v) ([colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
  by_cases hr : isRed r'
  · by_cases hl : isRed l
    · have e : step1 ⟨l, col, key, v, r'⟩ = ⟨l, col, key, v, r'⟩ := by simp [step1, hr, hl]
      rw [e]
      simp only [hr, hl, ite_true] at sR sL
      tree_bytes [hql, hqr] at hX hM1 sR sL
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sR entering 2
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_to_block 9 3
      run_close cv (set_same hM25 hM26), z25, z26, hNA
    · rcases r' with _ | ⟨rl, _ | _, rk, rv, rr⟩ <;> simp only [isRed, reduceCtorEq, Bool.false_eq_true] at hr
      have e : step1 ⟨l, col, key, v, .node rl .red rk rv rr⟩ = rotL ⟨l, col, key, v, .node rl .red rk rv rr⟩ := by
        show (if (true && !isRed l) = true then _ else _) = _
        rw [show isRed l = false by simpa using hl]; rfl
      rw [e]
      obtain ⟨kr, prl, prr, jl, jr, pd', rfl, rfl, hpd', hR, hrk, hrv, hTrl, hTrr⟩ := treeAt_node hTr
      have hbr := har kr List.mem_cons_self
      have hkr : kr < k := hlt kr (by simp)
      have hmv := moved_rotL (kd := kd) hN (by omega) (by omega) (c := col) (rc := .red) hkey hval hrk hrv hTl hTrl hTrr
      have hxr : kx ≠ kr := by rintro rfl; simp at hN
      have hdis := (hS kx List.mem_cons_self).2 kr (by simp) hxr
      have a1 : Apart kx kr pl := fun i h => by
        have := root_mem hTl i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have a2 : Apart kx kr prl := fun i h => by
        have := root_mem hTrl i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have a3 : Apart kx kr prr := fun i h => by
        have := root_mem hTrr i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have b1 := treeAt_target hTl hal
      have b2 := treeAt_target hTrl fun i hi => har i (by simp [hi])
      have b3 := treeAt_target hTrr fun i hi => har i (by simp [hi])
      have sX := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
        rotate_left_summary o prog gp fp vp ns.RotL h_RotL p_RotL pl prl prr col .red key v rk rv [d0, d1, d2, d3, d4, d5, d6] pd' rfl hpd' hkey hval hrk hrv
          pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx kr (adr kx) (adr kr) kd
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, rfl⟩ := seven hpd'
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, hg⟩ := optPtrBytes_eight prl
      obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, hj⟩ := optPtrBytes_eight prr
      clear hqr
      simp only [isRed, ite_true] at sR
      simp only [hl, ite_false, Bool.false_eq_true] at sL
      tree_bytes [hql, hg, hj] at hX hR hM1 sR sL sX hmv
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sR entering 2
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_at [RotL.Node_rotate_left] sX entering 2
      minirust_walk_to_block 9 3
      run_close cv (set_same hM25 hM26), z25, z26, hmv
  · have e : step1 ⟨l, col, key, v, r'⟩ = ⟨l, col, key, v, r'⟩ := by simp [step1, hr]
    rw [e]
    simp only [hr, ite_false, Bool.false_eq_true] at sR
    tree_bytes [hql, hqr] at hX hM1 sR
    minirust_facts
    simp only [soloMachine, balFrame] at ⊢
    minirust_walk_at [IsRed.Tree_is_red] sR entering 2
    minirust_walk_to_block 9 3
    run_close cv (set_same hM25 hM26), z25, z26, hNA

/-- The second step: `if self.left.is_red() && self.left.node.as_ref().unwrap().left.is_red() { self.rotate_right() }`. The left child's box
goes into the locals 25 and 26. -/
theorem run2 (ns : Balance.Names) (hb : Balance.Body prog ns) (hp : Balance.Ptrs fp ns) (n : Node) : Run o prog gp fp vp ns 9 3 20 3 n (step2 n) := by
  rcases n with ⟨l, col, key, v, r'⟩
  run_open
  dsimp only at *
  have hNA : NodeAt adr kd M kx ⟨l, col, key, v, r'⟩ (il ++ ir) := ⟨pl, pr, il, ir, _, rfl, rfl, hX, hkey, hval, hTl, hTr⟩
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) l pl il
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd [] (i64Bytes key ++ i64Bytes v ++ optPtrBytes pr ++ [colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
  by_cases hl : isRed l
  · rcases l with _ | ⟨ll, _ | _, lk, lv, lr⟩ <;> simp only [isRed, reduceCtorEq, Bool.false_eq_true] at hl
    obtain ⟨kl, pll, plr, jl, jr, pdl, rfl, rfl, hpdl, hL, hlk, hlv, hT1, hT2⟩ := treeAt_node hTl
    have hbl := hal kl List.mem_cons_self
    have hkl : kl < k := hlt kl (by simp)
    have nl1 : kl ≠ k + 1 := by omega
    have nl2 : kl ≠ k + 2 := by omega
    have nl3 : kl ≠ k + 3 := by omega
    have hxl : kx ≠ kl := by rintro rfl; simp at hN
    have hdis := (hS kx List.mem_cons_self).2 kl (by simp) hxl
    have hj1 : ∀ i ∈ jl, i < k := fun i hi => hlt i (by simp [hi])
    have hj2 : ∀ i ∈ jr, i < k := fun i hi => hlt i (by simp [hi])
    have hj3 : ∀ i ∈ ir, i < k := fun i hi => hlt i (by simp [hi])
    have tLL := fun X Y => hT1.set2 hj1 X Y
    have hbll : ∀ i ∈ jl, BoxAddr (adr i) 40 := fun i hi => hal i (by simp [hi])
    have sA := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optBoxAsRef_summary o prog gp fp vp ns.OptBoxAsRef _ h_OptBoxAsRef p_OptBoxAsRef (by decide) (some (kl, adr kl))
        pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd []
        (i64Bytes key ++ i64Bytes v ++ optPtrBytes pr ++ [colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
    have sU := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      optRefUnwrap_summary o prog gp fp vp ns.OptRefUnwrap _ h_OptRefUnwrap p_OptRefUnwrap (by decide) kx (adr kx)
        pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' (nodeB (some (kl, adr kl)) col key v pr [d0, d1, d2, d3, d4, d5, d6]) (adr kx) 8 kd
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, rfl⟩ := seven hpdl
    have sLL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
      isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) ll pll jl
        pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kl (adr kl) 8 .Heap []
        (i64Bytes lk ++ i64Bytes lv ++ optPtrBytes plr ++ [colorB .red] ++ [e0, e1, e2, e3, e4, e5, e6])
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hs1⟩ := optPtrBytes_eight pll
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hs2⟩ := optPtrBytes_eight plr
    clear hql
    by_cases hll : isRed ll
    · have e : step2 ⟨.node ll .red lk lv lr, col, key, v, r'⟩ = rotR ⟨.node ll .red lk lv lr, col, key, v, r'⟩ := by
        show (if (true && isRed ll) = true then _ else _) = _
        rw [hll]; rfl
      rw [e]
      have hmv := fun X Y => moved_rotR (kd := kd) (pre := (M.set (k + 2) X).set (k + 3) Y) hN (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
        (c := col) (rc := .red) hkey hval hlk hlv (hTr.set2 hj3 X Y) (hT1.set2 hj1 X Y) (hT2.set2 hj2 X Y)
      generalize hQ : (kl :: (jl ++ jr)) ++ ir = Q at hmv
      have a1 : Apart kx kl pr := fun i h => by
        have := root_mem hTr i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have a2 : Apart kx kl pll := fun i h => by
        have := root_mem hT1 i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have a3 : Apart kx kl plr := fun i h => by
        have := root_mem hT2 i h
        constructor <;> (rintro rfl; first | (simp_all [List.nodup_append]; done) | grind [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons])
      have b1 := treeAt_target hTr har
      have b2 := treeAt_target hT1 hbll
      have b3 := treeAt_target hT2 fun i hi => hal i (by simp [hi])
      have w1 : ∀ q, pr = some q → k + 2 ≠ q.1 := fun q h => by have := hj3 _ (root_mem hTr q h); omega
      have w2 : ∀ q, pll = some q → k + 2 ≠ q.1 := fun q h => by have := hj1 _ (root_mem hT1 q h); omega
      have w3 : ∀ q, plr = some q → k + 2 ≠ q.1 := fun q h => by have := hj2 _ (root_mem hT2 q h); omega
      have w4 : ∀ q, pr = some q → k + 3 ≠ q.1 := fun q h => by have := hj3 _ (root_mem hTr q h); omega
      have w5 : ∀ q, pll = some q → k + 3 ≠ q.1 := fun q h => by have := hj1 _ (root_mem hT1 q h); omega
      have w6 : ∀ q, plr = some q → k + 3 ≠ q.1 := fun q h => by have := hj2 _ (root_mem hT2 q h); omega
      have sX := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
        rotate_right_summary o prog gp fp vp ns.RotR h_RotR p_RotR pr pll plr col .red key v lk lv [d0, d1, d2, d3, d4, d5, d6] [e0, e1, e2, e3, e4, e5, e6] rfl rfl
          hkey hval hlk hlv pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx kl (adr kx) (adr kl) kd
      simp only [isRed, ite_true] at sL
      simp only [hll, ite_true] at sLL
      tree_bytes [hqr, hs1, hs2] at hX hL hM1 sL sA sU sLL sX hmv
      simp only [Option.map_some, optPtrBytes_some, ptrBytes] at sA
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_at [OptBoxAsRef.Option_as_ref] sA entering 2
      minirust_walk_at [OptRefUnwrap.Option_unwrap] sU entering 2
      minirust_walk_at [IsRed.Tree_is_red] sLL entering 2
      minirust_walk_at [RotR.Node_rotate_right] sX entering 2
      minirust_walk_to_block 20 3
      subst hQ
      run_close cv rfl, (by rfl), (by rfl), (hmv _ _)
    · have e : step2 ⟨.node ll .red lk lv lr, col, key, v, r'⟩ = ⟨.node ll .red lk lv lr, col, key, v, r'⟩ := by simp [step2, leftOf, hll]
      rw [e]
      have hmv := fun X Y => Moved.refl (hNA.set2 hkx (fun i hi => hlt i (List.mem_cons_of_mem _ hi)) X Y)
      simp only [isRed, ite_true] at sL
      simp only [hll, ite_false, Bool.false_eq_true] at sLL
      tree_bytes [hqr, hs1, hs2] at hX hL hM1 sL sA sU sLL
      simp only [Option.map_some, optPtrBytes_some, ptrBytes] at sA
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_at [OptBoxAsRef.Option_as_ref] sA entering 2
      minirust_walk_at [OptRefUnwrap.Option_unwrap] sU entering 2
      minirust_walk_at [IsRed.Tree_is_red] sLL entering 2
      minirust_walk_to_block 20 3
      run_close cv rfl, (by rfl), (by rfl), (hmv _ _)
  · have e : step2 ⟨l, col, key, v, r'⟩ = ⟨l, col, key, v, r'⟩ := by simp [step2, hl]
    rw [e]
    simp only [hl, ite_false, Bool.false_eq_true] at sL
    tree_bytes [hql, hqr] at hX hM1 sL
    minirust_facts
    simp only [soloMachine, balFrame] at ⊢
    minirust_walk_at [IsRed.Tree_is_red] sL entering 2
    minirust_walk_to_block 20 3
    run_close cv (set_same hM25 hM26), z25, z26, (Moved.refl hNA)

/-- The third step: `if self.left.is_red() && self.right.is_red() { self.flip_colors() }`. -/
theorem run3 (ns : Balance.Names) (hb : Balance.Body prog ns) (hp : Balance.Ptrs fp ns) (n : Node) : Run o prog gp fp vp ns 20 3 29 2 n (step3 n) := by
  rcases n with ⟨l, col, key, v, r'⟩
  run_open
  dsimp only at *
  have hNA : Moved adr kd kx M (il ++ ir) ⟨l, col, key, v, r'⟩ M := Moved.refl ⟨pl, pr, il, ir, _, rfl, rfl, hX, hkey, hval, hTl, hTr⟩
  have sL := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) l pl il
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd [] (i64Bytes key ++ i64Bytes v ++ optPtrBytes pr ++ [colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
  have sR := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
    isRed_tree o prog gp fp vp ns.IsRed h_IsRed p_IsRed (adr := adr) r' pr ir
      pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx (adr kx) 8 kd (optPtrBytes pl ++ i64Bytes key ++ i64Bytes v) ([colorB col] ++ [d0, d1, d2, d3, d4, d5, d6])
  by_cases hl : isRed l
  · by_cases hr : isRed r'
    · rcases l with _ | ⟨ll, _ | _, lk, lv, lr⟩ <;> simp only [isRed, reduceCtorEq, Bool.false_eq_true] at hl
      rcases r' with _ | ⟨rl, _ | _, rk, rv, rr⟩ <;> simp only [isRed, reduceCtorEq, Bool.false_eq_true] at hr
      have e : step3 ⟨.node ll .red lk lv lr, col, key, v, .node rl .red rk rv rr⟩ = flip ⟨.node ll .red lk lv lr, col, key, v, .node rl .red rk rv rr⟩ := by simp [step3, isRed]
      rw [e]
      obtain ⟨kl, pll, plr, i1, i2, pdl, rfl, rfl, hpdl, hL, hlk, hlv, hT1, hT2⟩ := treeAt_node hTl
      obtain ⟨kr, prl, prr, j1, j2, pdr, rfl, rfl, hpdr, hR, hrk, hrv, hT3, hT4⟩ := treeAt_node hTr
      have hbl := hal kl List.mem_cons_self
      have hbr := har kr List.mem_cons_self
      have hkl : kl < k := hlt kl (by simp)
      have hkr : kr < k := hlt kr (by simp)
      have hmv := moved_flip (kd := kd) (pd := [d0, d1, d2, d3, d4, d5, d6]) rfl hpdl hpdr hN (by omega) (by omega) (by omega) (c := col) (lc := .red) (rc := .red)
        hkey hval hlk hlv hrk hrv hT1 hT2 hT3 hT4
      generalize hQ : (kl :: (i1 ++ i2)) ++ (kr :: (j1 ++ j2)) = Q at hmv
      have hxl : kx ≠ kl := by rintro rfl; simp at hN
      have hxr : kx ≠ kr := by rintro rfl; simp at hN
      have hlr : kl ≠ kr := by rintro rfl; simp at hN
      have hdis := (hS kx List.mem_cons_self).2 kr (by simp) hxr
      have sX := fun pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' =>
        flip_summary o prog gp fp vp ns.Flip h_Flip p_Flip pll plr prl prr col .red .red key v lk lv rk rv [d0, d1, d2, d3, d4, d5, d6] pdl pdr rfl hpdl hpdr
          pre' k' r'' raddr' x0' x1' acc' cf' callers' nb' ub' c' out' kx kl kr (adr kx) (adr kl) (adr kr) kd
      obtain ⟨e0, e1, e2, e3, e4, e5, e6, rfl⟩ := seven hpdl
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, rfl⟩ := seven hpdr
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hs1⟩ := optPtrBytes_eight pll
      obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, hs2⟩ := optPtrBytes_eight plr
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, hg⟩ := optPtrBytes_eight prl
      obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, hj⟩ := optPtrBytes_eight prr
      clear hqr hql
      simp only [isRed, ite_true] at sR sL
      tree_bytes [hs1, hs2, hg, hj] at hX hL hR hM1 sR sL sX hmv
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_at [IsRed.Tree_is_red] sR entering 2
      minirust_walk_at [Flip.Node_flip_colors] sX entering 2
      minirust_walk_to_block 29 2
      subst hQ
      run_close cv (set_same hM25 hM26), z25, z26, hmv
    · have e : step3 ⟨l, col, key, v, r'⟩ = ⟨l, col, key, v, r'⟩ := by simp [step3, hr]
      rw [e]
      simp only [hr, hl, ite_true, ite_false, Bool.false_eq_true] at sR sL
      tree_bytes [hql, hqr] at hX hM1 sR sL
      minirust_facts
      simp only [soloMachine, balFrame] at ⊢
      minirust_walk_at [IsRed.Tree_is_red] sL entering 2
      minirust_walk_at [IsRed.Tree_is_red] sR entering 2
      minirust_walk_to_block 29 2
      run_close cv (set_same hM25 hM26), z25, z26, hNA
  · have e : step3 ⟨l, col, key, v, r'⟩ = ⟨l, col, key, v, r'⟩ := by simp [step3, hl]
    rw [e]
    simp only [hl, ite_false, Bool.false_eq_true] at sL
    tree_bytes [hql, hqr] at hX hM1 sL
    minirust_facts
    simp only [soloMachine, balFrame] at ⊢
    minirust_walk_at [IsRed.Tree_is_red] sL entering 2
    minirust_walk_to_block 29 2
    run_close cv (set_same hM25 hM26), z25, z26, hNA
end

/-- The caller's allocations after the call: the first `k` of the memory `M'` that the callee's return leaves. -/
theorem inv_exit {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)}
    {fp : Map FnName (ThinPointer BasicProvenance)} {vp : Map VTableName (ThinPointer BasicProvenance)}
    {pre M M' : List Allocation} {kx : Nat} {ids : List Nat} {n : Node} {k r : Nat} {raddr x0 x1 x25 x26 : Int} {cf : StackFrame BasicMemory}
    {callers : List (StackFrame BasicMemory)} {nb : BbName} {out : String} {acc : List Access} {c : Nat}
    (hI : Inv adr kd pre kx ids n k x0 x1 x25 x26 M) (hk : pre.length = k) (hR : pre[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩) (hrx : r ≠ kx) (hri : r ∉ ids)
    (hlt : ∀ i ∈ kx :: ids, i < k) (hl : M'.length = M.length) (h1 : ∀ i, i < k → M'[i]? = M[i]?)
    (h2 : ∀ i a, k ≤ i → M'[i]? = some a → a.live = false ∧ a.kind = .Stack) :
    ∃ A, Moved adr kd kx pre ids n A ∧
      CallExit prog gp fp vp A r raddr 1 #[] cf callers nb out (soloMachine prog gp fp vp M' acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c) := by
  obtain ⟨ids', w25, w26, hp, hN, hf, h0, -, -, -, -⟩ := hI
  have hkM : k < M.length := (List.getElem?_eq_some_iff.mp h0).1
  have tk : ∀ i, i < k → (M'.take k)[i]? = M[i]? := fun i hi => by rw [List.getElem?_take_of_lt hi, h1 i hi]
  have hrk : r < k := by rw [← hk]; exact (List.getElem?_eq_some_iff.mp hR).1
  refine ⟨M'.take k, ⟨by rw [List.length_take]; omega, fun i hi hn => ?_, ids', hN.frame (tk kx (hlt kx List.mem_cons_self))
    fun i hi => tk i (hlt i (List.mem_cons_of_mem _ (hp.subset hi))), hp⟩, ?_⟩
  · by_cases h : i < k
    · rw [tk i h, hf i h hi hn]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by omega)]
  · refine CallExit.unit (by rw [tk r hrk, hf r hrk hrx hri, hR]) ?_
    unfold CallExitZ
    refine ⟨M'.drop k, _, _, fun a ha => ?_, by rw [List.take_append_drop]⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    rw [List.getElem?_drop] at hi
    exact h2 (k + i) a (by omega) hi

section
variable (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance)) (vp : Map VTableName (ThinPointer BasicProvenance))

/-- The end of `balance`, after its steps: the locals die, and the unit is returned. -/
theorem run_end (ns : Balance.Names) (hb : Balance.Body prog ns) (hp : Balance.Ptrs fp ns) (n : Node) {adr : Nat → Int} {kd : AllocationKind}
    {pre M : List Allocation} {r : Nat} {raddr x0 x1 x25 x26 : Int} {acc : List Access} {cf : StackFrame BasicMemory} {callers : List (StackFrame BasicMemory)}
    {nb : BbName} {ub : Option BbName} {c : Nat} {out : String} {kx : Nat} {ids : List Nat}
    (hR : pre[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩) (hrx : r ≠ kx) (hri : r ∉ ids) (hlt : ∀ i ∈ kx :: ids, i < pre.length)
    (hr : LocalAddr raddr 1 0) (h0 : LocalAddr x0 1 0) (h1 : LocalAddr x1 8 8) (h25 : LocalAddr x25 8 8) (h26 : LocalAddr x26 8 8)
    (hI : Inv adr kd pre kx ids n pre.length x0 x1 x25 x26 M) :
    Reaches o (fun m => ∃ A, Moved adr kd kx pre ids n A ∧ CallExit prog gp fp vp A r raddr 1 #[] cf callers nb out m)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp M acc (balFrame ns 29 2 pre.length x0 x1 x25 x26 nb ub r raddr :: cf :: callers) out c) := by
  have hrM : M[r]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by
    obtain ⟨_, _, _, _, _, hf, _⟩ := hI
    rw [hf r (List.getElem?_eq_some_iff.mp hR).1 hrx hri, hR]
  have hI' := hI
  obtain ⟨ids', w25, w26, -, -, -, hM0, hM1, hM25, hM26, z25, z26, hdead⟩ := hI'
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := eight_bytes z25
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := eight_bytes z26
  have hrl := (List.getElem?_eq_some_iff.mp hR).1
  have hlen := (List.getElem?_eq_some_iff.mp hM26).1
  minirust_open hb hp
  minirust_only [Balance.Node_balance]
  minirust_facts
  simp only [soloMachine, balFrame] at ⊢
  minirust_walk_to []
  refine Reaches.here (M := BasicMemory) ?_
  refine inv_exit hI rfl hR hrx hri hlt ?_ ?_ ?_
  · simp only [List.length_set]
  · intro i hi; simp only [List.getElem?_set]; grind
  · intro i a hi h'; simp only [List.getElem?_set] at h'; have := hdead i a; grind

/-- **Summary of `balance(self)`**: `self` holds the node `bal n`, made of the nodes of `n`. -/
theorem balance_summary (ns : Balance.Names) (hb : Balance.Body prog ns) (hp : Balance.Ptrs fp ns) (n : Node) {adr : Nat → Int} {kd : AllocationKind} :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) (kx : Nat) (ids : List Nat),
      pre.length = k → RetSlot pre r raddr 0 1 →
      LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 →
      NodeAt adr kd pre kx n ids → (kx :: ids).Nodup → Sep adr (kx :: ids) → r ≠ kx → r ∉ ids →
      Reaches o (fun m => ∃ A, Moved adr kd kx pre ids (bal n) A ∧ CallExit prog gp fp vp A r raddr 1 #[] cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (adr kx)).toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (Balance.Node_balance ns) 30 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out kx ids hk hslot hr h0 h1 hNA hN hS hrx hri
  subst hk
  have hsteps := ((run1 o prog gp fp vp ns hb hp n).trans (run2 o prog gp fp vp ns hb hp _)).trans (run3 o prog gp fp vp ns hb hp _)
  have hids := nodeAt_lt hNA
  have hkx : kx < pre.length := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hNA; exact (List.getElem?_eq_some_iff.mp h).1
  have hlt : ∀ i ∈ kx :: ids, i < pre.length := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hkx
    · exact hids i hi
  obtain ⟨hrl, hR⟩ := hslot.elim0
  have hb' := hb
  have hp' := hp
  minirust_open hb hp
  minirust_only [Balance.Node_balance]
  minirust_facts
  simp only [soloMachine, callFrame1] at ⊢
  minirust_walk_to_block 0 0
  minirust_alloc_facts
  refine ReachesF.bind (hsteps adr kd pre kx ids pre.length r raddr x0 x1 _ _ _ cf callers nb ub _ out _ hN hS hlt h1
    ⟨by assumption, by omega, by omega⟩ ⟨by assumption, by omega, by omega⟩ ?_) ?_
  · refine ⟨ids, #[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit], #[.Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit, .Uninit], List.Perm.refl _, hNA.frame (List.getElem?_append_left hkx) (fun i hi => List.getElem?_append_left (hids i hi)),
      fun i h _ _ => List.getElem?_append_left h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (simp [ptrBytes]; done)
      | (intro i a h h'; rw [List.getElem?_eq_none (by simp; omega)] at h'; cases h')
  · rintro m ⟨M', acc', c', hI, rfl⟩
    exact run_end o prog gp fp vp ns hb' hp' _ hR hrx hri hlt hr h0 h1 ⟨by assumption, by omega, by omega⟩ ⟨by assumption, by omega, by omega⟩ hI
end
end MiniRust.VGTest.SV0005

namespace MiniRust.VGTest.SV0005
open MiniRust MiniRust.Library

minirust_program program from "program.json"
minirust_generic_library_in program from "program.json" fn 3 is Balance
end MiniRust.VGTest.SV0005

/-! ## The layouts of the argument -/

namespace MiniRust.VGTest.SV0005.Enc
open VG VG.Rust
open MiniRust (Rep)
open MiniRust.Entry (SafePtr RepV StructV VariantV GoodV headL boxPtrTy optPtrTy sizeAlign)
open Problems.SV0005 Problems.SV0005.rust

minirust_types types from "types.json"

abbrev T : String := "translation::Tree<i64, i64>"
abbrev N : String := "translation::Node<i64, i64>"
abbrev ON : String := "std::option::Option<std::boxed::Box<translation::Node<i64, i64>>>"
abbrev C : String := "translation::Color"
abbrev i64 : MiniRust.Ty := .Int ⟨.Signed, 8⟩
abbrev ptr : MiniRust.PtrType := boxPtrTy 40 8
abbrev u8 : MiniRust.IntType := ⟨.Unsigned, 1⟩

/-- `enum Color { Red, Black }`. -/
abbrev colorTy : MiniRust.Ty :=
  .Enum [(0, .mk (.Tuple [] (headL 1 1) none) [(0, (u8, 0))]), (1, .mk (.Tuple [] (headL 1 1) none) [(0, (u8, 1))])]
    ⟨.Signed, 8⟩ (.Branch 0 u8 .Invalid [((0, 1), .Known 0), ((1, 2), .Known 1)]) 1 1
/-- `struct Tree { node: Option<Box<Node>> }`. -/
abbrev treeTy : MiniRust.Ty := .Tuple [(0, optPtrTy ptr)] (headL 8 8) none
/-- `struct Node { left: Tree, color: Color, key: i64, val: i64, right: Tree }`. -/
abbrev nodeTy : MiniRust.Ty := .Tuple [(0, treeTy), (32, colorTy), (8, i64), (16, i64), (24, treeTy)] (headL 40 8) none


def colorR : Color → RepV
  | .red => VariantV 1 0 [.Init 0 none] []
  | .black => VariantV 1 0 [.Init 1 none] []
def colorPl : Color → Pl
  | .red => (Pl.fields []).variant 0
  | .black => (Pl.fields []).variant 1

theorem encs_color (c : Color) (o : Ctx) : Encs types 0 o color C colorTy (colorR c) (Color.toV c) (colorPl c) := by
  cases c
  · exact encs_enum (k := 0) (d := 0) (gs := []) (n := 0) (good_tagged (gs := []) (t := 0) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)
  · exact encs_enum (k := 1) (d := 1) (gs := []) (n := 0) (good_tagged (gs := []) (t := 1) (head := headL 1 1) rfl rfl rfl (by simp) (by decide +kernel))
      (by decide) rfl rfl (by decide +kernel) rfl rfl rfl (by decide +kernel) (by simp)

theorem decs_color (c : Color) (o : Ctx) : Decs types 1 o color C colorTy (colorR c) (Color.toV c) := by
  cases c
  · exact decs_enum (k := 0) (d := 0) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 0) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)
  · exact decs_enum (k := 1) (d := 1) (gs := []) (n := 0) (head := headL 1 1) rfl rfl (tagOk_tagged (t := 1) (by decide) rfl rfl) (by decide +kernel)
      rfl rfl rfl rfl (by decide +kernel) (by simp)

mutual
/-- The bytes of a subtree `Tree { node }`: the pointer, null for an empty one. -/
def treeR : Tree → RepV
  | .nil => StructV 8 [⟨0, optPtrTy ptr, noneBoxR⟩]
  | .node l c k v r => StructV 8 [⟨0, optPtrTy ptr, fun A => Rep.box 40 8 MiniRust.Entry.evalR A (StructV 40 [⟨0, treeTy, treeR l⟩,
      ⟨32, colorTy, colorR c⟩, ⟨8, i64, fun A => Rep.int ⟨.Signed, 8⟩ A k⟩, ⟨16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v⟩, ⟨24, treeTy, treeR r⟩])⟩]
end

/-- The fields of a node, its subtrees' layout `lt`. -/
abbrev fields (lt : Layout) (l : Tree) (c : Color) (k v : Int) (r : Tree) (pl pr : Pl) : List FE :=
  [⟨⟨"left", lt, "left", T, 0, treeTy, treeR l, Tree.toV l⟩, pl⟩, ⟨⟨"color", color, "color", C, 32, colorTy, colorR c, Color.toV c⟩, colorPl c⟩,
   ⟨⟨"key", .int .i64, "key", "i64", 8, i64, fun A => Rep.int ⟨.Signed, 8⟩ A k, .int k⟩, Pl.leaf (.int k)⟩,
   ⟨⟨"val", .int .i64, "val", "i64", 16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v, .int v⟩, Pl.leaf (.int v)⟩,
   ⟨⟨"right", lt, "right", T, 24, treeTy, treeR r, Tree.toV r⟩, pr⟩]

def Fits : Tree → Prop
  | .nil => True
  | .node l _ k v r => Fits l ∧ IntTy.i64.Fits k ∧ IntTy.i64.Fits v ∧ Fits r

theorem safe : SafePtr ptr nodeTy.sizeN 8 := MiniRust.Entry.safePtr_box 40 8
theorem size_lt : nodeTy.sizeN < 9223372036854775808 := by decide +kernel

theorem encs_tree : ∀ (t : Tree) (o : Ctx), Fits t → ∃ p, Encs types 1 o tree T treeTy (treeR t) (Tree.toV t) p
  | .nil, o, _ => by
    rw [treeR, Tree.toV]
    exact ⟨_, encs_wrapped (n := 0) (vn := "Tree") (g := ⟨⟨"node", .unit, "node", ON, 0, optPtrTy ptr, noneBoxR, _⟩, _⟩) (head := headL 8 8) rfl rfl rfl (show MiniRust.Entry.FieldsOk 8 [(0, optPtrTy ptr)] by decide +kernel)
      (encs_optBox_none rfl rfl rfl)⟩
  | .node l c k v r, o, h => by
    rw [Fits] at h
    obtain ⟨pl, hl⟩ := encs_tree l (some tree) h.1
    obtain ⟨pr, hr⟩ := encs_tree r (some tree) h.2.2.2
    rw [treeR, Tree.toV]
    refine ⟨_, encs_wrapped (n := 0) (vn := "Tree") (g := ⟨⟨"node", .unit, "node", ON, 0, optPtrTy ptr, _, _⟩, _⟩) (head := headL 8 8) rfl rfl rfl (show MiniRust.Entry.FieldsOk 8 [(0, optPtrTy ptr)] by decide +kernel)
      (encs_optBox_some (n := 2) (gs := fields .self l c k v r pl pr) (head := headL 40 8) safe rfl size_lt (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by shape [fields]) (by shape [fields]) rfl ?_)⟩
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨encs_self rfl hl, (encs_color c _).mono (by decide), (encs_int h.2.1).mono (by decide), (encs_int h.2.2.1).mono (by decide), encs_self rfl hr⟩

theorem decs_tree : ∀ (t : Tree) (o : Ctx), Decs types 2 o tree T treeTy (treeR t) (Tree.toV t)
  | .nil, o => by
    rw [treeR, Tree.toV]
    exact decs_wrapped (n := 1) (vn := "Tree") (g := ⟨"node", .unit, "node", ON, 0, optPtrTy ptr, noneBoxR, _⟩) (head := headL 8 8) (by decide +kernel) rfl rfl
      (decs_optBox_none (by decide +kernel) rfl rfl rfl)
  | .node l c k v r, o => by
    rw [treeR, Tree.toV]
    refine decs_wrapped (n := 1) (vn := "Tree") (g := ⟨"node", .unit, "node", ON, 0, optPtrTy ptr, _, _⟩) (head := headL 8 8) (by decide +kernel) rfl rfl
      (decs_optBox_some (ty := ON) (n := 3) (gs := (fields .self l c k v r (Pl.leaf (.int 0)) (Pl.leaf (.int 0))).map FE.toFD) (head := headL 40 8) safe rfl
        size_lt (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl (by shape [fields]) (by decide) rfl ?_)
    simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨decs_self (by decide +kernel) rfl (decs_tree l _), (decs_color c _).mono (by decide), (decs_int .i64 k (ty := "i64") (by decide +kernel)).mono (by decide),
      (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide), decs_self (by decide +kernel) rfl (decs_tree r _)⟩

/-- The node the function changes in place. -/
theorem encs (l : Tree) (c : Color) (k v : Int) (r : Tree) (hl : Fits l) (hk : IntTy.i64.Fits k) (hv : IntTy.i64.Fits v) (hr : Fits r) :
    ∃ pl pr, Encs types 0 none node N nodeTy (structR ((fields tree l c k v r pl pr).map FE.toFD) (headL 40 8))
      (.tuple [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r]) (Pl.fields (fields tree l c k v r pl pr)) := by
  obtain ⟨pl, h1⟩ := encs_tree l none hl
  obtain ⟨pr, h2⟩ := encs_tree r none hr
  refine ⟨pl, pr, encs_struct (n := 1) (gs := fields tree l c k v r pl pr) (head := headL 40 8) (by decide) rfl rfl (by shape [fields]) (by shape [fields]) ?_⟩
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨h1, (encs_color c _).mono (by decide), (encs_int hk).mono (by decide), (encs_int hv).mono (by decide), h2⟩

/-- The bytes of a node. -/
abbrev nodeR (l : Tree) (c : Color) (k v : Int) (r : Tree) : RepV := StructV 40 [⟨0, treeTy, treeR l⟩, ⟨32, colorTy, colorR c⟩,
  ⟨8, i64, fun A => Rep.int ⟨.Signed, 8⟩ A k⟩, ⟨16, i64, fun A => Rep.int ⟨.Signed, 8⟩ A v⟩, ⟨24, treeTy, treeR r⟩]

theorem sizeAlign_node : sizeAlign nodeTy = .ok (nodeTy.sizeN, 8) := rfl

theorem decs (l : Tree) (c : Color) (k v : Int) (r : Tree) :
    Decs types 3 none node N nodeTy (nodeR l c k v r) (.tuple [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r]) := by
  refine decs_struct (n := 2) (gs := (fields tree l c k v r (Pl.leaf (.int 0)) (Pl.leaf (.int 0))).map FE.toFD) (head := headL 40 8) (by decide +kernel) rfl rfl
    (by shape [fields]) ?_
  simp only [fields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨decs_tree l _, (decs_color c _).mono (by decide), (decs_int .i64 k (ty := "i64") (by decide +kernel)).mono (by decide),
    (decs_int .i64 v (ty := "i64") (by decide +kernel)).mono (by decide), decs_tree r _⟩

theorem good_color (c : Color) : GoodV (colorR c) := by cases c <;> exact .variant (by simp)
theorem good_tree : ∀ t : Tree, GoodV (treeR t)
  | .nil => by rw [treeR]; exact .struct (by simp only [List.mem_singleton, forall_eq]; exact VG.Rust.GoodV.noneBox)
  | .node l c k v r => by
    rw [treeR]
    refine .struct ?_
    simp only [List.mem_singleton, forall_eq]
    refine .box (.struct ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨good_tree l, good_color c, intRep_good k, intRep_good v, good_tree r⟩
theorem good_node (l : Tree) (c : Color) (k v : Int) (r : Tree) : GoodV (nodeR l c k v r) := by
  refine .struct ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨good_tree l, good_color c, intRep_good k, intRep_good v, good_tree r⟩

end MiniRust.VGTest.SV0005.Enc

/-! ## The layout predicates are the trees in memory -/

namespace MiniRust.VGTest.SV0005
open MiniRust MiniRust.Entry MiniRust.Library Problems.SV0005 Enc

/-- The address of the allocation `i`. -/
def addrOf (A : List Allocation) (i : Nat) : Int := ((A[i]?).map (·.addr)).getD 0

theorem addrOf_eq {A : List Allocation} {i : Nat} {d : Array (AbstractByte BasicProvenance)} {a : Int} {al : Align} {kd : AllocationKind} {lv : Bool}
    (h : A[i]? = some ⟨d, a, al, kd, lv, ()⟩) : addrOf A i = a := by simp [addrOf, h]

/-- Forty bytes, field by field. -/
theorem split40 {d : Bytes} (h : d.length = 40) :
    d = (d.drop 0).take 8 ++ (d.drop 8).take 8 ++ (d.drop 16).take 8 ++ (d.drop 24).take 8 ++ (d.drop 32).take 1 ++ d.drop 33 := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop, h]
  repeat' split
  all_goals first | rfl | (congr 1; omega) | omega

theorem color_bytes {A : List Allocation} {c : Color} {ids : List Nat} {bs : Bytes} (h : colorR c A ids bs) : ids = [] ∧ bs = [colorB c] := by
  cases c <;>
  · obtain ⟨h1, h2, h3⟩ := h
    rw [List.drop_zero, List.take_of_length_le (by rw [h1]; simp)] at h2
    exact ⟨h3, h2⟩

theorem int_bytes {A : List Allocation} {x : Int} {ids : List Nat} {bs : Bytes} (h : Rep.int ⟨.Signed, 8⟩ A x ids bs) :
    ids = [] ∧ bs = i64Bytes x ∧ MiniRust.I64 x := by
  obtain ⟨h1, h2⟩ := h
  have hx := encodeInt_i64_inv h2
  rw [encodeInt_i64 hx] at h2
  exact ⟨h1, (Except.ok.inj h2).symm, hx⟩

theorem node_of_rep {A : List Allocation} {l r : Tree} {c : Color} {k v : Int} {ids : List Nat} {d : Bytes}
    (hl : ∀ {ids bs}, treeR l A ids bs → ∃ p, bs = optPtrBytes p ∧ TreeAt (addrOf A) A p l ids)
    (hr : ∀ {ids bs}, treeR r A ids bs → ∃ p, bs = optPtrBytes p ∧ TreeAt (addrOf A) A p r ids) (h : nodeR l c k v r A ids d) :
    ∃ pl pr il ir pd, ids = il ++ ir ∧ pd.length = 7 ∧ d = nodeB pl c k v pr pd ∧ MiniRust.I64 k ∧ MiniRust.I64 v ∧
      TreeAt (addrOf A) A pl l il ∧ TreeAt (addrOf A) A pr r ir := by
  obtain ⟨h40, j1, _, rfl, h1, j2, _, rfl, h2, j3, _, rfl, h3, j4, _, rfl, h4, j5, _, rfl, h5, rfl⟩ := h
  obtain ⟨pl, e1, t1⟩ := hl h1
  obtain ⟨pr, e5, t5⟩ := hr h5
  obtain ⟨rfl, e2⟩ := color_bytes (A := A) h2
  obtain ⟨rfl, e3, hk⟩ := int_bytes (A := A) h3
  obtain ⟨rfl, e4, hv⟩ := int_bytes (A := A) h4
  refine ⟨pl, pr, j1, j5, d.drop 33, by simp, by rw [List.length_drop, h40], ?_, hk, hv, t1, t5⟩
  have h40 : d.length = 40 := h40
  have e := split40 h40
  rw [show (d.drop 0).take 8 = _ from e1, show (d.drop 8).take 8 = _ from e3, show (d.drop 16).take 8 = _ from e4, show (d.drop 24).take 8 = _ from e5,
    show (d.drop 32).take 1 = _ from e2] at e
  exact e

theorem tree_of_rep {A : List Allocation} : ∀ {t : Tree} {ids : List Nat} {bs : Bytes}, treeR t A ids bs → ∃ p, bs = optPtrBytes p ∧ TreeAt (addrOf A) A p t ids
  | .nil, ids, bs, h => by
    rw [treeR] at h
    obtain ⟨h8, j1, _, rfl, ⟨rfl, h1⟩, rfl⟩ := h
    have h8 : bs.length = 8 := h8
    refine ⟨none, ?_, by rw [TreeAt]; rfl⟩
    rw [← h1, List.drop_zero, List.take_of_length_le (by rw [h8]; exact Nat.le_refl 8)]
  | .node l c k v r, ids, bs, h => by
    rw [treeR] at h
    obtain ⟨h8, j1, _, rfl, ⟨i, a, d, ids', rfl, h1, hA, h2, h3, h4, h5, h6⟩, rfl⟩ := h
    have h8 : bs.length = 8 := h8
    obtain ⟨pl, pr, il, ir, pd, rfl, hpd, rfl, hk, hv, tl, tr⟩ := node_of_rep (fun h => tree_of_rep h) (fun h => tree_of_rep h) h6
    refine ⟨some (i, a), ?_, ?_⟩
    · have : (bs.drop 0).take 8 = ptrBytes i a := h1
      rw [optPtrBytes_some, ← this, List.drop_zero, List.take_of_length_le (by rw [h8])]
    · rw [TreeAt]
      exact ⟨pl, pr, il, ir, pd, by simp, (addrOf_eq hA).symm, hpd, hA, hk, hv, tl, tr⟩

theorem rep_of_node {adr : Nat → Int} {A : List Allocation} {l r : Tree} {c : Color} {k v : Int} {il ir : List Nat} {pl pr : Option (Nat × Int)} {pd : Bytes}
    (hpd : pd.length = 7) (hk : MiniRust.I64 k) (hv : MiniRust.I64 v)
    (hl : treeR l A il (optPtrBytes pl)) (hr : treeR r A ir (optPtrBytes pr)) : nodeR l c k v r A (il ++ ir) (nodeB pl c k v pr pd) := by
  have d1 : ∀ (x : Int) n, 8 ≤ n → (i64Bytes x).drop n = [] := fun x n h => List.drop_eq_nil_of_le (by rw [i64Bytes_length]; exact h)
  have t1 : ∀ x : Int, (i64Bytes x).take 8 = i64Bytes x := fun x => List.take_of_length_le (by rw [i64Bytes_length])
  refine ⟨node_length _ _ _ _ _ hpd, il, ir, rfl, ?_, [], ir, rfl, ?_, [], ir, rfl, ?_, [], ir, rfl, ?_, ir, [], by simp, ?_, rfl⟩
  · show treeR l A il (((nodeB pl c k v pr pd).drop 0).take 8)
    simpa [nodeB, List.take_append, optPtrBytes_length] using hl
  · show colorR c A [] (((nodeB pl c k v pr pd).drop 32).take 1)
    have : ((nodeB pl c k v pr pd).drop 32).take 1 = [colorB c] := by
      simp [nodeB, List.drop_append, List.take_append, optPtrBytes_length, i64Bytes_length, List.drop_eq_nil_of_le, d1, t1]
    rw [this]
    cases c <;> exact ⟨rfl, rfl, rfl⟩
  · show Rep.int ⟨.Signed, 8⟩ A k [] (((nodeB pl c k v pr pd).drop 8).take 8)
    have : ((nodeB pl c k v pr pd).drop 8).take 8 = i64Bytes k := by
      simp [nodeB, List.drop_append, List.take_append, optPtrBytes_length, i64Bytes_length, List.drop_eq_nil_of_le, d1, t1]
    rw [this]; exact ⟨rfl, encodeInt_i64 hk⟩
  · show Rep.int ⟨.Signed, 8⟩ A v [] (((nodeB pl c k v pr pd).drop 16).take 8)
    have : ((nodeB pl c k v pr pd).drop 16).take 8 = i64Bytes v := by
      simp [nodeB, List.drop_append, List.take_append, optPtrBytes_length, i64Bytes_length, List.drop_eq_nil_of_le, d1, t1]
    rw [this]; exact ⟨rfl, encodeInt_i64 hv⟩
  · show treeR r A ir (((nodeB pl c k v pr pd).drop 24).take 8)
    have : ((nodeB pl c k v pr pd).drop 24).take 8 = optPtrBytes pr := by
      simp [nodeB, List.drop_append, List.take_append, optPtrBytes_length, i64Bytes_length, List.drop_eq_nil_of_le, d1, t1]
    rw [this]; exact hr

theorem rep_of_tree {adr : Nat → Int} {A : List Allocation} : ∀ {t : Tree} {p : Option (Nat × Int)} {ids : List Nat},
    TreeAt adr A p t ids → (∀ i ∈ ids, BoxAddr (adr i) 40) → treeR t A ids (optPtrBytes p)
  | .nil, _, _, h, _ => by
    obtain ⟨rfl, rfl⟩ := treeAt_nil h
    rw [treeR]; exact ⟨rfl, [], [], rfl, ⟨rfl, rfl⟩, rfl⟩
  | .node l c k v r, _, _, h, hs => by
    obtain ⟨i, pl, pr, il, ir, pd, rfl, rfl, hpd, hA, hk, hv, tl, tr⟩ := treeAt_node h
    obtain ⟨h1, h2, h3⟩ := hs i List.mem_cons_self
    rw [treeR]
    exact ⟨rfl, _, [], by simp, ⟨i, adr i, _, _, rfl, rfl, hA, h1, h2, h3, node_length _ _ _ _ _ hpd,
      rep_of_node (adr := adr) hpd hk hv (rep_of_tree tl fun j hj => hs j (by simp [hj])) (rep_of_tree tr fun j hj => hs j (by simp [hj]))⟩, rfl⟩

theorem mem_nodes {adr : Nat → Int} {A : List Allocation} : ∀ {t : Tree} {p : Option (Nat × Int)} {ids : List Nat},
    TreeAt adr A p t ids → ∀ i ∈ ids, ∃ d : Bytes, d.length = 40 ∧ A[i]? = some ⟨d.toArray, adr i, 8, .Heap, true, ()⟩
  | .nil, _, _, h, i, hi => by obtain ⟨-, rfl⟩ := treeAt_nil h; cases hi
  | .node l c k v r, _, _, h, i, hi => by
    obtain ⟨j, pl, pr, il, ir, pd, rfl, rfl, hpd, hA, hk, hv, tl, tr⟩ := treeAt_node h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, node_length _ _ _ _ _ hpd, hA⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact mem_nodes tl i hi
      · exact mem_nodes tr i hi

/-! ## The entry function -/
end MiniRust.VGTest.SV0005

namespace MiniRust.VGTest.SV0005
open MiniRust MiniRust.Entry MiniRust.Library VG.Rust Problems.SV0005 Problems.SV0005.rust Enc

/-- `Node`, as `&mut self` points to it. -/
abbrev ptN : PointeeInfo := { layout := .Sized 40 8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
abbrev tyN : Ty := .Ptr (.Ref .Mutable ptN)
abbrev lts : List (LocalName × Ty) := [(⟨1⟩, tyN)]
theorem safeN : SafePtr (.Ref .Mutable ptN) 40 8 := safePtr_ref rfl rfl

/-- The translation as the Rust adapter runs it. -/
def impl : VG.Impl VG.Rust.adapter problem where
  prog := ⟨program, types⟩
  binding := ⟨binding, problem.sig⟩

set_option maxRecDepth 100000 in
theorem facts : EntryFacts program impl.prog.types.entry (Balance.Node_balance program.Balance_names) unit_type lts := by
  refine ⟨by rfl, by decide +kernel, by decide +kernel, ?_, ?_, rfl, rfl, rfl, ?_, by decide, ?_, ?_⟩
  · intro f hf rty hr
    obtain rfl := Option.some.inj (hf.symm.trans rfl)
    obtain rfl := Option.some.inj (hr.symm.trans rfl)
    simp [check_abi_compatibility, unit_type]
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; rfl
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩
  · intro c hc
    simp only [localCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide +kernel

abbrev nv (n : Node) : VG.Val := .tuple [Tree.toV n.left, Color.toV n.color, .int n.key, .int n.val, Tree.toV n.right]
abbrev nr (n : Node) : RepV := nodeR n.left n.color n.key n.val n.right
def FitsN (n : Node) : Prop := Fits n.left ∧ IntTy.i64.Fits n.key ∧ IntTy.i64.Fits n.val ∧ Fits n.right

/-- The argument, `&mut n`. -/
def Arg (n : Node) (es : List SliceSpec) : Prop :=
  ∃ (q : Pl) (hq : q.Good nodeTy (nr n)), Encs types 0 none node N nodeTy (nr n) (nv n) q ∧
    es = [.obj (refArg types 3 node N nodeTy true (nv n) q (good_ref safeN sizeAlign_node (by decide +kernel) hq))]

theorem arg_exists (n : Node) (h : FitsN n) : ∃ es, Arg n es := by
  obtain ⟨pl, pr, he⟩ := encs n.left n.color n.key n.val n.right h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨_, _, he.good, he, rfl⟩

theorem setup {n : Node} {es : List SliceSpec} (h : Arg n es) :
    SharedSetup impl n es (Balance.Node_balance program.Balance_names) unit_type lts { ty := unit_type } := by
  obtain ⟨q, hq, he, rfl⟩ := h
  refine EntrySetup.shared ⟨facts, rfl, rfl, rfl, ?_, .cons (ownedArg_localOk (sizeAlign_thin safeN)) .nil, ?_, ?_, rfl, rfl, rfl⟩
  · intro k p v e t hp hv he' ht
    match k with
    | 0 =>
      cases hp; cases hv; cases he'; cases ht
      exact refArg_matches rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (he.mono (by decide))
    | k + 1 => simp at he'
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ownedArg_fits
  · exact (Nat.zero_le _ : 0 ≤ _)

/-- What a call of the entry function leaves: the argument's cell holds the node `m`. -/
def Post (m : Node) (ps : List (ThinPointer BasicProvenance)) (v : Val BasicMemory) (cells : List Allocation) (n : Nat) (junk : List Allocation) : Prop :=
  v = .Tuple [] ∧ ∃ (A : List Allocation) (a : Int) (k : Nat) (bs : Bytes) (ids : List Nat),
    (After.mk ps cells n junk).In A ∧ ps[0]? = some ⟨a, some (⟨k⟩, ())⟩ ∧ a % 8 = 0 ∧ cells[0]? = some ⟨bs.toArray, a, 8, .Stack, true, ()⟩ ∧
    ids.Nodup ∧ (∀ k ∈ ids, (After.mk ps cells n junk).Has k) ∧ nr m A ids bs ∧ ∀ al ∈ junk, al.live = false

/-- `Impl.Total` from the entry function's summary. -/
theorem total {n m : Node} {es : List SliceSpec} (h : Arg n es) (ok : VG.Val → List VG.Val → Prop)
    (hsum : EntrySummaryH program (Balance.Node_balance program.Balance_names) unit_type lts (sliceImage es) (Post m)) (hok : ok .unit [nv m]) : impl.Total n ok := by
  have hs := setup h
  obtain ⟨q, hq, he, rfl⟩ := h
  refine total_of_summary_unit_slices impl n ok hs (by show ("()" : String).startsWith "&" = false; decide +kernel) rfl rfl (hsum.mono ?_)
  rintro ps v cells nj junk ⟨rfl, A, a, k, bs, ids, hA, hp, ha, hc, hnd, hids, hrep, hj⟩
  refine ⟨rfl, fun _ => nv m, ArgsOk.of_dead (fids := fun _ => ids) ?_ hj _, hok⟩
  refine ⟨fun _ => ⟨?_, ?_⟩, trivial⟩
  · exact refArg_final (decs _ _ _ _ _) sizeAlign_node (Left.of_rep hA hp hc ha hnd hids (good_node _ _ _ _ _) hrep)
  · intro q hq
    cases hq
    exact VG.Abstract.toVal_hasTy (α := Node) m

/-- The arguments' cells are placed in the caller's allocations (`sliceImage_placed`, without the callee's locals). -/
theorem cells_placed {es : List SliceSpec} (hs : SharesOk es 0 (outs es)) (hfit : ∀ e ∈ es, e.Fits) (hbytes : specBytes es ≤ 2 ^ 63 - 1)
    (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (cf : StackFrame BasicMemory) (fe : Function)
    (pre : List Allocation) (addrs : List Int) (hF : CellsFit (sliceImage es).cells addrs) :
    CellsPlaced (specSS es 0) pre.length addrs (pre ++ imageCells (sliceImage es) pre.length addrs) := by
  have h := sliceImage_placed es hs hfit hbytes prog gp fp vp pre [] cf [] "" 0 fe .Bool [] addrs 0 [] ⟨0⟩ none hF
  refine ⟨h.addrsOk, h.ok, h.kids, fun c s a hc ha => ?_⟩
  have h1 := h.cells c s a hc ha
  have hl : (imageCells (sliceImage es) pre.length addrs).length = addrs.length := by
    rw [imageCells, List.length_map, length_placedCells _ _ _ _ hF.length_eq.symm (by simp [sliceImage]), hF.length_eq]
  have hca := (List.getElem?_eq_some_iff.mp ha).1
  simp only [entryMachine, soloMachine, AllocList.ofArray, List.toList_toArray, List.append_assoc] at h1
  rw [← List.append_assoc] at h1
  rwa [show (placedCells pre.length (sliceImage es).cells addrs ((sliceImage es).contents (cellPtrs pre.length addrs))).map filledAlloc =
    imageCells (sliceImage es) pre.length addrs from rfl, List.getElem?_append_left (by rw [List.length_append, hl]; omega)] at h1

theorem encode_unit : unit_type.encode (P := BasicProvenance) (.Tuple []) = .ok [] := by
  simp [unit_type, Ty.encode]; rfl

/-- Cells of 40 bytes are separate. -/
theorem sep_of_placed {ss : List CellSpec} {n : Nat} {addrs : List Int} {A : List Allocation} (h : CellsPlaced ss n addrs A) (hl : A.length = n + addrs.length) {ks : List Nat}
    (hk : ∀ i ∈ ks, n ≤ i ∧ ∃ (d : Bytes) (kd : AllocationKind), d.length = 40 ∧ A[i]? = some ⟨d.toArray, addrOf A i, 8, kd, true, ()⟩) : Sep (addrOf A) ks := by
  have key : ∀ i ∈ ks, ∃ s, ss[i - n]? = some s ∧ addrs[i - n]? = some (addrOf A i) ∧ cellSize s.cell.1 = 40 ∧ cellAlign s.cell.1 = 8 := by
    intro i hi
    obtain ⟨hn, d, kd, hd, hA⟩ := hk i hi
    have hi' := (List.getElem?_eq_some_iff.mp hA).1
    have hlt : i - n < addrs.length := by omega
    have hls : i - n < ss.length := by rw [← h.addrsOk.len]; exact hlt
    have g1 := List.getElem?_eq_getElem hlt
    have g2 := List.getElem?_eq_getElem hls
    have g := h.cells _ _ _ g2 g1
    rw [show n + (i - n) = i by omega, hA] at g
    simp only [Option.some.injEq, Allocation.mk.injEq] at g
    obtain ⟨e1, e2, e3, -⟩ := g
    refine ⟨_, g2, by rw [g1, e2], ?_, by rw [← e3]⟩
    obtain ⟨bs, w1, w2⟩ := CellSpec.encodeOk n h.addrsOk _ (h.ok _ (List.getElem_mem hls)) (h.kids _ (List.getElem_mem hls))
    have hd' := congrArg Array.size e1
    simp only [encBytes, w1, List.size_toArray] at hd'
    exact w2.symm.trans (hd'.symm.trans hd)
  intro i hi
  obtain ⟨s, hs, ha, z1, z2⟩ := key i hi
  have hf := AddrFit.bounds (h.addrsOk.fit _ _ _ hs ha)
  rw [z1, z2] at hf
  refine ⟨hf, fun j hj hij => ?_⟩
  obtain ⟨t, ht, hb, w1, w2⟩ := key j hj
  have := (hk i hi).1; have := (hk j hj).1
  rcases Nat.lt_or_ge (i - n) (j - n) with hlt | hge
  · have := (h.addrsOk.apart _ _ _ _ _ _ hlt hs ht ha hb).1
    rw [z1, w1] at this; omega
  · have := (h.addrsOk.apart _ _ _ _ _ _ (show j - n < i - n by omega) ht hs hb ha).1
    rw [z1, w1] at this; omega

/-- **The entry function on the argument's image**: the argument's cell then holds `bal n`. -/
theorem balance_entry {n : Node} {es : List SliceSpec} (hArg : Arg n es) :
    EntrySummaryH program (Balance.Node_balance program.Balance_names) unit_type lts (sliceImage es) (Post (bal n)) := by
  have hS := setup hArg
  obtain ⟨q, hq, he, hes⟩ := hArg
  refine EntrySummaryH.of_call (fun ps => by simp [sliceImage]) ?_
  intro o gp fp vp pre acc cf callers out c addrs raddr x0 xs nb ub A hfn _ hcells hA hAl hret h0 hxs
  obtain ⟨x1, rfl, f1⟩ : ∃ x1, xs = [x1] ∧ Init.AddrFit 8 8 x1 := by
    rcases hxs with _ | ⟨h1, h⟩
    cases h
    exact ⟨_, rfl, h1⟩
  have hP := cells_placed hS.shares hS.fits (by rw [hes]; exact Nat.zero_le _) program gp fp vp cf (Balance.Node_balance program.Balance_names) pre addrs hcells
  rw [← hA] at hP
  have hla : addrs.length = (sliceImage es).cells.length := hcells.length_eq.symm
  obtain ⟨N, a, bs, ids, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := celled_placed (j := 0) hq sizeAlign_node hP (by rw [hes]; rfl)
  have hNl : N < addrs.length := by have := (List.getElem?_eq_some_iff.mp g7).1; omega
  have h0l : 0 < addrs.length := by omega
  have hargs : (sliceImage es).args (cellPtrs pre.length addrs) = [.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩] := by
    rw [hes]
    show [(PV.ptr 0 0).toValue (cellPtrs pre.length addrs) _ _] = _
    simp only [PV.toValue, thinAt_zero, cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l), Nat.add_zero]
  obtain rfl : N = 0 := by
    rw [hargs, show argIdx es 0 = 0 from by rw [hes]; rfl] at g1
    simp only [List.getElem?_cons_zero, PV.toValue, thinAt_zero, g2, Option.some.injEq, Value.Ptr.injEq, Pointer.mk.injEq, ThinPointer.mk.injEq, and_true] at g1
    have g1' : pre.length = pre.length + N := congrArg (fun p : AllocId × Unit => p.1.id) g1.2
    omega
  obtain rfl : addrs[0] = a := by
    rw [cellPtrs_getD pre.length addrs 0 _ (List.getElem?_eq_getElem h0l)] at g2
    simpa using g2
  rw [Nat.add_zero] at g7 g9
  have hadr := addrOf_eq g7
  rw [hargs]
  obtain ⟨pl, pr, il, ir, pd, rfl, hpd, rfl, hk, hv, tl, tr⟩ := node_of_rep tree_of_rep tree_of_rep g8
  have hNA : NodeAt (addrOf A) .Stack A pre.length n (il ++ ir) := ⟨pl, pr, il, ir, pd, rfl, hpd, by rw [hadr]; exact g7, hk, hv, tl, tr⟩
  have hge : ∀ i ∈ il ++ ir, pre.length + 1 ≤ i := fun i hi => (g9.2 i hi).1
  have hlt := nodeAt_lt hNA
  have hsep : Sep (addrOf A) (pre.length :: (il ++ ir)) := by
    refine sep_of_placed hP (by omega) ?_
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Nat.le_refl _, _, _, node_length _ _ _ _ _ hpd, by rw [hadr]; exact g7⟩
    · refine ⟨by have := hge i hi; omega, ?_⟩
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨d, h1, h2⟩ := mem_nodes tl i hi; exact ⟨d, _, h1, h2⟩
      · obtain ⟨d, h1, h2⟩ := mem_nodes tr i hi; exact ⟨d, _, h1, h2⟩
  have hB := program.Balance_body
  have hsum := balance_summary o program gp fp vp program.Balance_names hB (Balance.ptrs_of_fns hB hfn) n (adr := addrOf A) (kd := .Stack)
    (A ++ [⟨#[], raddr, 1, .Stack, true, ()⟩]) (A.length + 1) A.length raddr x0 x1 acc cf callers nb ub c out pre.length (il ++ ir)
    (by simp) (by simp [RetSlot]) (AddrFit.bounds hret) (AddrFit.bounds h0) (AddrFit.bounds f1)
    (hNA.frame (List.getElem?_append_left (by omega)) fun i hi => List.getElem?_append_left (hlt i hi))
    (List.nodup_cons.mpr ⟨fun h => by have := hge _ h; omega, g9.1⟩) hsep (by omega) (fun h => absurd (hlt _ h) (by omega))
  have hm : argLocals lts [x1] [.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩] = [⟨(ptrBytes pre.length (addrOf A pre.length)).toArray, x1, 8, .Stack, true, ()⟩] := by
    have e1 : tyN.encode (P := BasicProvenance) (.Ptr ⟨⟨addrs[0], some (⟨pre.length⟩, ())⟩, none⟩) = .ok (ptrBytes pre.length addrs[0]) := by
      have h1 : (0 : Int) ≤ addrs[0] := by omega
      have h2 : addrs[0] < 18446744073709551616 := by omega
      simp [Ty.encode, encodePtr, PtrType.as_wide_pair, PtrType.meta_kind, LayoutStrategy.meta_kind, encode_ptr_bytes h1 h2]
    simp only [argLocals, encBytes, e1, hadr]; rfl
  rw [hm]
  refine Reaches.mono hsum ?_ (fun _ _ h => h)
  rintro m ⟨B, ⟨b1, b2, ids', b3, b4⟩, junk, acc', c', hj, rfl⟩
  have hgt := nodeAt_lt b3
  have hnA : A.length ∉ (il ++ ir) := fun h => by have := hlt _ h; omega
  have hBs : B = B.take A.length ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] := by
    have h1 : B[A.length]? = some ⟨#[], raddr, 1, .Stack, true, ()⟩ := by rw [b2 _ (by omega) hnA]; simp
    have h2 : B.length = A.length + 1 := by rw [b1]; simp
    apply List.ext_getElem?; intro i
    rcases Nat.lt_trichotomy i A.length with h | rfl | h
    · rw [List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt h]
    · rw [List.getElem?_append_right (by rw [List.length_take]; omega), h1]; simp [List.length_take, h2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp only [List.length_append, List.length_take, List.length_singleton]; omega)]
  generalize hP' : B.take A.length = P at hBs
  have hPl : P.length = A.length := by rw [← hP', List.length_take, b1]; simp
  subst hBs
  have hids' : ∀ i ∈ ids', pre.length + 1 ≤ i ∧ i < A.length := fun i hi => ⟨hge i (b4.subset hi), hlt i (b4.subset hi)⟩
  have hNP : NodeAt (addrOf A) .Stack P pre.length (bal n) ids' := b3.frame (List.getElem?_append_left (by omega)).symm
    fun i hi => (List.getElem?_append_left (by have := (hids' i hi).2; omega)).symm
  obtain ⟨pl', pr', il', ir', pd', rfl, hpd', c1, hk', hv', tl', tr'⟩ := hNP
  rw [hadr] at c1
  have cellP : ∀ i (h1 : pre.length ≤ i) (h2 : i < A.length), (cellPtrs pre.length addrs)[i - pre.length]? = some ⟨addrs[i - pre.length]'(by omega), some (⟨i⟩, ())⟩ := by
    intro i h1 h2
    rw [cellPtrs_getElem? _ _ _ _ (List.getElem?_eq_getElem (by omega)), show pre.length + (i - pre.length) = i by omega]
  have hIn : (After.mk (cellPtrs pre.length addrs) (P.drop pre.length) (A.length + 1) junk).In (P ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] ++ junk) := by
    constructor
    · intro k al hk
      have hk' := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_drop] at hk hk'
      rw [List.getElem?_drop] at hk
      refine ⟨_, _, cellPtrs_getElem? pre.length addrs k _ (List.getElem?_eq_getElem (by omega)), ?_⟩
      rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hk
    · intro j
      simp only
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_singleton]; omega)]
      congr 1; simp only [List.length_append, List.length_singleton]; omega
  refine ⟨.Tuple [], [], P, junk, acc', out, c', hPl, fun i hi => ?_, ⟨rfl, _, addrs[0], pre.length, nodeB pl' (bal n).color (bal n).key (bal n).val pr' pd', il' ++ ir', hIn, ?_, g4, ?_,
    b4.nodup_iff.mpr g9.1, ?_, ?_, fun a ha => (hj a ha).1⟩, encode_unit, ?_⟩
  · have := b2 i (by omega) fun h => by have := hge i h; omega
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at this
  · have := cellP pre.length (Nat.le_refl _) (by omega)
    simpa using this
  · rw [List.getElem?_drop, Nat.add_zero]; exact c1
  · intro i hi
    obtain ⟨h1, h2⟩ := hids' i hi
    exact .inl ⟨i - pre.length, _, by simp only [List.length_drop]; omega, cellP i (by omega) h2⟩
  · have hbox : ∀ i ∈ il' ++ ir', BoxAddr (addrOf A i) 40 := fun i hi => (hsep i (List.mem_cons_of_mem _ (b4.subset hi))).1
    refine (good_node _ _ _ _ _).local_ P _ _ _ (fun i hi => ?_) (rep_of_node (adr := addrOf A) hpd' hk' hv'
      (rep_of_tree tl' fun i hi => hbox i (List.mem_append_left _ hi)) (rep_of_tree tr' fun i hi => hbox i (List.mem_append_right _ hi)))
    rw [List.append_assoc, List.getElem?_append_left (by have := (hids' i hi).2; omega)]
  · have : (P ++ [(⟨#[], raddr, 1, .Stack, true, ()⟩ : Allocation)]).set A.length ⟨#[], raddr, 1, .Stack, true, ()⟩ = P ++ [⟨#[], raddr, 1, .Stack, true, ()⟩] := by
      rw [← hPl, List.set_append_right _ _ (Nat.le_refl _)]; simp
    rw [this, List.append_assoc]; rfl

/-! ## `Impl.Correct` -/

theorem admits_param {P : VG.Problem} (i : VG.Impl adapter P) (x : P.Arg) (hx : i.Admits x) {k : Nat} {p : VG.Rust.Param} {q : VG.Param} {v : VG.Val} {b : Bool}
    (hp : i.binding.binding.params[k]? = some p) (hq : i.binding.sig.params[k]? = some q) (hl : p.layout.restricts = (true, b))
    (hv : (P.args.toVals x)[k]? = some v) : p.layout.admits { shapes := false } none v = true := by
  have hk : k < i.binding.binding.params.length := (List.getElem?_eq_some_iff.1 hp).1
  have hmem : (k, p, q) ∈ (List.range i.binding.binding.params.length).zip
      (i.binding.binding.params.zip i.binding.sig.params) := by
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hq, hk, (List.getElem?_eq_some_iff.1 hp).2]⟩
  have h := hx.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hmem, by
    simp only [hl]
    exact List.mem_append_left _ (List.mem_singleton_self _)⟩))
  simpa only [hv, Option.map_some, Option.some.injEq] using h

theorem admits_int {o : Option Layout} {w : IntTy} {v : Int} (h : Layout.admits { shapes := false } o (.int w) (.int v) = true) : w.Fits v := by
  simp only [Layout.admits] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem fits_self : ∀ t : Tree, Layout.admits { shapes := false } (some tree) .self (Tree.toV t) = true → Fits t
  | .nil, _ => by rw [Fits]; trivial
  | .node l c k v r, h => by
    rw [Tree.toV] at h
    have e : Layout.admits { shapes := false } (some tree) .self (.ctor 1 [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r]) =
      Layout.admitsList { shapes := false } (some tree) [.self, color, .int .i64, .int .i64, .self] [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r] := by
      simp only [tree, Layout.admits, Layout.ctorFields?, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    rw [Fits]
    exact ⟨fits_self l h.1, admits_int h.2.2.1, admits_int h.2.2.2.1, fits_self r h.2.2.2.2⟩

theorem fits_tree {o : Option Layout} : ∀ t : Tree, Layout.admits { shapes := false } o tree (Tree.toV t) = true → Fits t
  | .nil, _ => by rw [Fits]; trivial
  | .node l c k v r, h => by
    rw [Tree.toV] at h
    have e : Layout.admits { shapes := false } o tree (.ctor 1 [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r]) =
      Layout.admitsList { shapes := false } (some tree) [.self, color, .int .i64, .int .i64, .self] [Tree.toV l, Color.toV c, .int k, .int v, Tree.toV r] := by
      simp only [tree, Layout.admits, List.map_cons, List.map_nil]
    rw [e] at h
    simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
    rw [Fits]
    exact ⟨fits_self l h.1, admits_int h.2.2.1, admits_int h.2.2.2.1, fits_self r h.2.2.2.2⟩

theorem fits_node {n : Node} (hx : impl.Admits n) : FitsN n := by
  have h : Layout.admits { shapes := false } none node (nv n) = true := admits_param impl n hx (k := 0) rfl rfl rfl rfl
  have e : Layout.admits { shapes := false } none node (nv n) =
      Layout.admitsList { shapes := false } none [tree, color, .int .i64, .int .i64, tree] [Tree.toV n.left, Color.toV n.color, .int n.key, .int n.val, Tree.toV n.right] := by
    simp only [node, Layout.admits, List.map_cons, List.map_nil]
  rw [e] at h
  simp only [Layout.admitsList, Bool.and_true, Bool.and_eq_true] at h
  exact ⟨fits_tree _ h.1, admits_int h.2.2.1, admits_int h.2.2.2.1, fits_tree _ h.2.2.2.2⟩

/-- **SV-0005**: the translation is correct (`Impl.Correct`, total correctness). -/
theorem correct : impl.Correct := by
  intro n hpre hadm
  obtain ⟨es, hes⟩ := arg_exists n (fits_node hadm)
  refine total hes _ (balance_entry hes) ⟨(), bal n, rfl, problem.args.ofVals_toVals (bal n), ?_, spec_ok n hpre⟩
  intro k p hk hm _ _
  match k with
  | 0 => cases hk; cases hm
  | k + 1 => simp [problem] at hk

end MiniRust.VGTest.SV0005
#print axioms MiniRust.VGTest.SV0005.correct
