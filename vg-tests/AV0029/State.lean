import AV0029.Calls

/-! The state of `solve_knapsack_unbounded` at the heads of its two loops. -/
namespace AV0029
open MiniRust MiniRust.Library

abbrev Stk (D : Array (AbstractByte BasicProvenance)) (a : Int) (al : Nat) : Allocation := ⟨D, a, al, .Stack, true, ()⟩

/-- What does not change in the loops: the caller, the arguments, the places of the locals. -/
structure Ctx where
  (kw kv k r i6 kb i10 i11 i14 : Nat)
  (aw av x0 x1 x2 x3 a9 a15 a20 a21 a31 a32 a37 a38 a53 a54 a55 a58 a59 a60 a4 a6 ab a10 a11 a14 raddr n cap : Int)
  (dW dV : Bytes) (nb : BbName) (ub : Option BbName) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (out : String)

/-- The places of the locals of the outer loop's body. -/
structure Inn where
  (i16 i17 i19 i22 i23 i26 : Nat) (a16 a17 a19 a22 a23 a26 : Int)

structure Ctx.Ok (C : Ctx) : Prop where
  hn0 : 0 ≤ C.n
  hn1 : C.n < 576460752303423488
  hc0 : 0 ≤ C.cap
  hc1 : C.cap + 1 < 288230376151711744
  hdW : (C.dW.length : Int) = 8 * C.n
  hdV : (C.dV.length : Int) = 8 * C.n
  hw : C.kw < C.k
  hv : C.kv < C.k
  h6 : C.k + 18 < C.i6
  hb : C.i6 < C.kb
  h10 : C.kb < C.i10
  h11 : C.i10 < C.i11
  h14 : C.i11 < C.i14
  haw : LocalAddr C.aw 8 C.dW.length
  hav : LocalAddr C.av 8 C.dV.length
  h0 : LocalAddr C.x0 8 8
  h1 : LocalAddr C.x1 8 16
  h2 : LocalAddr C.x2 8 16
  h3 : LocalAddr C.x3 8 8
  h9 : LocalAddr C.a9 8 16
  h15 : LocalAddr C.a15 1 0
  h20 : LocalAddr C.a20 8 8
  h21 : LocalAddr C.a21 1 0
  h31 : LocalAddr C.a31 8 8
  h32 : LocalAddr C.a32 1 0
  h37 : LocalAddr C.a37 8 8
  h38 : LocalAddr C.a38 1 1
  h53 : LocalAddr C.a53 8 8
  h54 : LocalAddr C.a54 1 1
  h55 : LocalAddr C.a55 8 16
  h58 : LocalAddr C.a58 8 8
  h59 : LocalAddr C.a59 1 1
  h60 : LocalAddr C.a60 8 16
  h4 : LocalAddr C.a4 8 8
  h6a : LocalAddr C.a6 8 24
  hab0 : C.ab % 8 = 0
  hab1 : 0 < C.ab
  hab2 : C.ab + 8 * (C.cap + 1) < U64_MOD
  h10a : LocalAddr C.a10 1 0
  h11a : LocalAddr C.a11 8 24
  h14a : LocalAddr C.a14 8 24

structure Inn.Ok (C : Ctx) (I : Inn) : Prop where
  h16 : C.i14 < I.i16
  h17 : I.i16 < I.i17
  h19 : I.i17 < I.i19
  h22 : I.i19 < I.i22
  h23 : I.i22 < I.i23
  h26 : I.i23 < I.i26
  h16a : LocalAddr I.a16 1 0
  h17a : LocalAddr I.a17 8 16
  h19a : LocalAddr I.a19 8 8
  h22a : LocalAddr I.a22 8 8
  h23a : LocalAddr I.a23 8 16
  h26a : LocalAddr I.a26 8 16

def Any (M : List Allocation) (i : Nat) (a : Int) (sz al : Nat) : Prop :=
  ∃ D : Array (AbstractByte BasicProvenance), D.size = sz ∧ M[i]? = some (Stk D a al)

/-- The memory shared by both loops. -/
structure Base (C : Ctx) (A M : List Allocation) (d : Bytes) : Prop where
  keep : ∀ j, j < C.k → M[j]? = A[j]?
  len : C.i14 < M.length
  dl : (d.length : Int) = 8 * (C.cap + 1)
  w : M[C.kw]? = some ⟨C.dW.toArray, C.aw, 8, .Heap, true, ()⟩
  v : M[C.kv]? = some ⟨C.dV.toArray, C.av, 8, .Heap, true, ()⟩
  s0 : Any M C.k C.x0 8 8
  s1 : M[C.k + 1]? = some (Stk (ptrBytes C.kw C.aw ++ (u64Bytes C.n).toList).toArray C.x1 8)
  s2 : M[C.k + 2]? = some (Stk (ptrBytes C.kv C.av ++ (u64Bytes C.n).toList).toArray C.x2 8)
  s3 : M[C.k + 3]? = some (Stk (u64Bytes C.cap) C.x3 8)
  s9 : Any M (C.k + 4) C.a9 16 8
  s15 : M[C.k + 5]? = some (Stk #[] C.a15 1)
  s20 : Any M (C.k + 6) C.a20 8 8
  s21 : M[C.k + 7]? = some (Stk #[] C.a21 1)
  s31 : Any M (C.k + 8) C.a31 8 8
  s32 : M[C.k + 9]? = some (Stk #[] C.a32 1)
  s37 : Any M (C.k + 10) C.a37 8 8
  s38 : Any M (C.k + 11) C.a38 1 1
  s53 : Any M (C.k + 12) C.a53 8 8
  s54 : Any M (C.k + 13) C.a54 1 1
  s55 : Any M (C.k + 14) C.a55 16 8
  s58 : Any M (C.k + 15) C.a58 8 8
  s59 : Any M (C.k + 16) C.a59 1 1
  s60 : Any M (C.k + 17) C.a60 16 8
  s4 : M[C.k + 18]? = some (Stk (u64Bytes C.n) C.a4 8)
  s6 : M[C.i6]? = some (Stk (hdr C.kb C.ab (C.cap + 1)) C.a6 8)
  b : M[C.kb]? = some ⟨d.toArray, C.ab, 8, .Heap, true, ()⟩
  s10 : M[C.i10]? = some (Stk #[] C.a10 1)
  s11 : Any M C.i11 C.a11 24 8

/-- The bytes of the outer loop's range: `s..=cap`, exhausted if `x`. -/
def rng (s e : Int) (x : Bool) : Array (AbstractByte BasicProvenance) :=
  u64Bytes s ++ u64Bytes e ++ (#[.Init (if x then 1 else 0) none] ++ Array.replicate 7 .Uninit)

/-- The memory of the outer loop's body. -/
structure InnM (C : Ctx) (I : Inn) (M : List Allocation) (c j : Int) : Prop where
  len : I.i26 < M.length
  s16 : M[I.i16]? = some (Stk #[] I.a16 1)
  s17 : Any M I.i17 I.a17 16 8
  s19 : Any M I.i19 I.a19 8 8
  s22 : M[I.i22]? = some (Stk (u64Bytes c) I.a22 8)
  s23 : Any M I.i23 I.a23 16 8
  s26 : M[I.i26]? = some (Stk (u64Bytes j ++ u64Bytes C.n) I.a26 8)

/-- Behind the caller's allocations only the frame's locals and the buffer are live. -/
def Dead (C : Ctx) (L : List Nat) (M : List Allocation) : Prop :=
  ∀ (j : Nat) (x : Allocation), M[j]? = some x → x.live = true → j ≤ C.k + 18 ∨ j ∈ L

def oDead (C : Ctx) : List Nat := [C.i6, C.kb, C.i10, C.i11, C.i14]
def iDead (C : Ctx) (I : Inn) : List Nat := [C.i6, C.kb, C.i10, C.i11, C.i14, I.i16, I.i17, I.i19, I.i22, I.i23, I.i26]

def oFrame (ns : Knap.Names) (C : Ctx) : StackFrame BasicMemory :=
  { func := Knap.translation_solve_knapsack_unbounded ns
    locals := [(⟨0⟩, ⟨C.x0, some (⟨C.k⟩, ())⟩), (⟨1⟩, ⟨C.x1, some (⟨C.k + 1⟩, ())⟩), (⟨2⟩, ⟨C.x2, some (⟨C.k + 2⟩, ())⟩),
      (⟨3⟩, ⟨C.x3, some (⟨C.k + 3⟩, ())⟩), (⟨9⟩, ⟨C.a9, some (⟨C.k + 4⟩, ())⟩), (⟨15⟩, ⟨C.a15, some (⟨C.k + 5⟩, ())⟩),
      (⟨20⟩, ⟨C.a20, some (⟨C.k + 6⟩, ())⟩), (⟨21⟩, ⟨C.a21, some (⟨C.k + 7⟩, ())⟩), (⟨31⟩, ⟨C.a31, some (⟨C.k + 8⟩, ())⟩),
      (⟨32⟩, ⟨C.a32, some (⟨C.k + 9⟩, ())⟩), (⟨37⟩, ⟨C.a37, some (⟨C.k + 10⟩, ())⟩), (⟨38⟩, ⟨C.a38, some (⟨C.k + 11⟩, ())⟩),
      (⟨53⟩, ⟨C.a53, some (⟨C.k + 12⟩, ())⟩), (⟨54⟩, ⟨C.a54, some (⟨C.k + 13⟩, ())⟩), (⟨55⟩, ⟨C.a55, some (⟨C.k + 14⟩, ())⟩),
      (⟨58⟩, ⟨C.a58, some (⟨C.k + 15⟩, ())⟩), (⟨59⟩, ⟨C.a59, some (⟨C.k + 16⟩, ())⟩), (⟨60⟩, ⟨C.a60, some (⟨C.k + 17⟩, ())⟩),
      (⟨4⟩, ⟨C.a4, some (⟨C.k + 18⟩, ())⟩), (⟨6⟩, ⟨C.a6, some (⟨C.i6⟩, ())⟩), (⟨10⟩, ⟨C.a10, some (⟨C.i10⟩, ())⟩),
      (⟨11⟩, ⟨C.a11, some (⟨C.i11⟩, ())⟩), (⟨14⟩, ⟨C.a14, some (⟨C.i14⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some C.nb) C.ub ⟨C.raddr, some (⟨C.r⟩, ())⟩
    next_block := ⟨6⟩, next_stmt := 0, extra := () }

def iFrame (ns : Knap.Names) (C : Ctx) (I : Inn) : StackFrame BasicMemory :=
  { func := Knap.translation_solve_knapsack_unbounded ns
    locals := [(⟨0⟩, ⟨C.x0, some (⟨C.k⟩, ())⟩), (⟨1⟩, ⟨C.x1, some (⟨C.k + 1⟩, ())⟩), (⟨2⟩, ⟨C.x2, some (⟨C.k + 2⟩, ())⟩),
      (⟨3⟩, ⟨C.x3, some (⟨C.k + 3⟩, ())⟩), (⟨9⟩, ⟨C.a9, some (⟨C.k + 4⟩, ())⟩), (⟨15⟩, ⟨C.a15, some (⟨C.k + 5⟩, ())⟩),
      (⟨20⟩, ⟨C.a20, some (⟨C.k + 6⟩, ())⟩), (⟨21⟩, ⟨C.a21, some (⟨C.k + 7⟩, ())⟩), (⟨31⟩, ⟨C.a31, some (⟨C.k + 8⟩, ())⟩),
      (⟨32⟩, ⟨C.a32, some (⟨C.k + 9⟩, ())⟩), (⟨37⟩, ⟨C.a37, some (⟨C.k + 10⟩, ())⟩), (⟨38⟩, ⟨C.a38, some (⟨C.k + 11⟩, ())⟩),
      (⟨53⟩, ⟨C.a53, some (⟨C.k + 12⟩, ())⟩), (⟨54⟩, ⟨C.a54, some (⟨C.k + 13⟩, ())⟩), (⟨55⟩, ⟨C.a55, some (⟨C.k + 14⟩, ())⟩),
      (⟨58⟩, ⟨C.a58, some (⟨C.k + 15⟩, ())⟩), (⟨59⟩, ⟨C.a59, some (⟨C.k + 16⟩, ())⟩), (⟨60⟩, ⟨C.a60, some (⟨C.k + 17⟩, ())⟩),
      (⟨4⟩, ⟨C.a4, some (⟨C.k + 18⟩, ())⟩), (⟨6⟩, ⟨C.a6, some (⟨C.i6⟩, ())⟩), (⟨10⟩, ⟨C.a10, some (⟨C.i10⟩, ())⟩),
      (⟨11⟩, ⟨C.a11, some (⟨C.i11⟩, ())⟩), (⟨14⟩, ⟨C.a14, some (⟨C.i14⟩, ())⟩),
      (⟨16⟩, ⟨I.a16, some (⟨I.i16⟩, ())⟩), (⟨17⟩, ⟨I.a17, some (⟨I.i17⟩, ())⟩), (⟨19⟩, ⟨I.a19, some (⟨I.i19⟩, ())⟩),
      (⟨22⟩, ⟨I.a22, some (⟨I.i22⟩, ())⟩), (⟨23⟩, ⟨I.a23, some (⟨I.i23⟩, ())⟩), (⟨26⟩, ⟨I.a26, some (⟨I.i26⟩, ())⟩)]
    stack_pop_action := .BackToCaller (some C.nb) C.ub ⟨C.raddr, some (⟨C.r⟩, ())⟩
    next_block := ⟨12⟩, next_stmt := 0, extra := () }

/-- The head of the outer loop (block 6), the range at `s`, the table `d`. -/
def OInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names) (C : Ctx) (A : List Allocation)
    (s : Int) (x : Bool) (d : Bytes) (m : Machine BasicMemory) : Prop :=
  ∃ (M : List Allocation) (acc : List Access) (ch : Nat),
    Base C A M d ∧ M[C.i14]? = some (Stk (rng s C.cap x) C.a14 8) ∧ Dead C (oDead C) M ∧
    m = soloMachine prog gp fp vp M acc (oFrame ns C :: C.cf :: C.callers) C.out ch

/-- The head of the inner loop (block 12) at capacity `c` and item `j`. -/
def IInv (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names) (C : Ctx) (A : List Allocation) (I : Inn)
    (s : Int) (x : Bool) (c j : Int) (d : Bytes) (m : Machine BasicMemory) : Prop :=
  ∃ (M : List Allocation) (acc : List Access) (ch : Nat),
    Base C A M d ∧ M[C.i14]? = some (Stk (rng s C.cap x) C.a14 8) ∧ InnM C I M c j ∧ Dead C (iDead C I) M ∧
    m = soloMachine prog gp fp vp M acc (iFrame ns C I :: C.cf :: C.callers) C.out ch

theorem Any.e8 {M : List Allocation} {i : Nat} {a : Int} {al : Nat} (h : Any M i a 8 al) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, M[i]? = some (Stk #[b0, b1, b2, b3, b4, b5, b6, b7] a al) := by
  obtain ⟨⟨D⟩, hs, h⟩ := h
  match D, hs with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, h⟩

theorem Any.e1 {M : List Allocation} {i : Nat} {a : Int} {al : Nat} (h : Any M i a 1 al) :
    ∃ b0, M[i]? = some (Stk #[b0] a al) := by
  obtain ⟨⟨D⟩, hs, h⟩ := h
  match D, hs with
  | [b0], _ => exact ⟨b0, h⟩

theorem Any.e16 {M : List Allocation} {i : Nat} {a : Int} {al : Nat} (h : Any M i a 16 al) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
      M[i]? = some (Stk #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] a al) := by
  obtain ⟨⟨D⟩, hs, h⟩ := h
  match D, hs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, h⟩

theorem Any.e24 {M : List Allocation} {i : Nat} {a : Int} {al : Nat} (h : Any M i a 24 al) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
      M[i]? = some (Stk #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] a al) := by
  obtain ⟨⟨D⟩, hs, h⟩ := h
  match D, hs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, h⟩

end AV0029
