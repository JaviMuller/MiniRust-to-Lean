import MiniRustCore.Equations.Literals
import MiniRustCore.Step.Omega

/-!
# Arithmetic of symbolic values

Part of the simp set `minirust_unfold`: comparisons, remainders, bit masks and stores whose result follows from the hypotheses by
`omega` (`proveByOmega`): the bounds of addresses, of loop counters and of the bytes of a symbolic integer.
-/

namespace MiniRust.Simprocs
open Lean Meta

/-- `x % n = x` for an integer literal `n > 0` when `0 ≤ x < n` follows from the hypotheses by
`omega` (pointer arithmetic modulo `2 ^ 64` on addresses that are known to be in range). -/
simproc [minirust_unfold] reduceIntEmodBounded ((_ : Int) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ x n ← e | return .continue
  let some nv := n.int? | return .continue
  if nv ≤ 0 || x.int?.isSome then return .continue
  let zero := mkIntLit 0
  let some h1 ← proveByOmega (← mkAppM ``LE.le #[zero, x]) | return .continue
  let some h2 ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``Int.emod_eq_of_lt #[h1, h2]) }

/-- `Int.tdiv`/`Int.tmod` (`f`, the integer `/` and `%` of `Machine::eval_int_bin_op`) of a term that
is non-negative by `omega`, by a positive literal: `/`/`%` (`g`), which the other simprocs and
`omega` know. Alignment checks and slot counts of addresses (`ptr.is_aligned()`, `offset_from`). -/
def intTruncStep (f g th : Name) (e : Expr) : SimpM Simp.Step := do
  unless e.isAppOfArity f 2 do return .continue
  let x := e.appFn!.appArg!
  let n := e.appArg!
  let some nv := n.int? | return .continue
  if nv ≤ 0 || x.int?.isSome then return .continue
  let some h ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  return .visit { expr := ← mkAppM g #[x, n], proof? := some (← mkAppOptM th #[x, n, h]) }

/-- `x.tdiv n = x / n` for `0 ≤ x` and a literal `n > 0` (`intTruncStep`). -/
simproc [minirust_unfold] reduceIntTdivNonneg (Int.tdiv _ _) :=
  intTruncStep ``Int.tdiv ``HDiv.hDiv ``Int.tdiv_eq_ediv_of_nonneg

/-- `x.tmod n = x % n` for `0 ≤ x` and a literal `n > 0` (`intTruncStep`). -/
simproc [minirust_unfold] reduceIntTmodNonneg (Int.tmod _ _) :=
  intTruncStep ``Int.tmod ``HMod.hMod ``Int.tmod_eq_emod_of_nonneg

/-- `Int.land' x n = x % (n + 1)` for an integer literal `n` with `n + 1 = 2 ^ k`, when
`0 ≤ x` follows from the hypotheses by `omega` (`Int.land'_mask`): alignment checks
`addr & (align - 1)` on symbolic addresses, which `omega` cannot see through as a bitwise `&`. -/
simproc [minirust_unfold] reduceIntLandMask (Int.land' _ _) := fun e => do
  unless e.isAppOfArity ``Int.land' 2 do return .continue
  let x := e.appFn!.appArg!
  let n := e.appArg!
  let some nv := n.int? | return .continue
  if nv < 0 || x.int?.isSome then return .continue
  let m := (nv + 1).toNat
  unless m &&& (m - 1) == 0 do return .continue
  let some hx ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  let mE := mkIntLit (m : Int)
  let k := mkNatLit m.log2
  let hn ← mkDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[n, mkIntLit 1]) mE)
  let hm ← mkDecideProof (← mkEq mE (← mkAppM ``HPow.hPow #[mkIntLit 2, k]))
  return .done { expr := ← mkAppM ``HMod.hMod #[x, mE],
                 proof? := some (mkAppN (mkConst ``Int.land'_mask) #[x, n, mE, k, hx, hn, hm]) }

/-- The `BigInt` bitwise operation `e = f x n` (`f` one of `Int.land'`, `Int.lor'`, `Int.xor'`) of two
integer literals, computed (`MiniRust.Prelude`), with the kernel's evaluation as the proof. -/
def intBitLitStep (f : Int → Int → Int) (e : Expr) : MetaM Simp.Step := do
  let some x := e.appFn!.appArg!.int? | return .continue
  let some n := e.appArg!.int? | return .continue
  let r := mkIntLit (f x n)
  return .done { expr := r, proof? := some (← mkDecideProof (← mkEq e r)) }

/-- `&` of two integer literals, e.g. of two `bool`s as `u8`s (`a == b && c == d` as `minimize`
lowers it, or the condition of a shim's `Assume`); `reduceIntLandMask` leaves two literals alone. -/
simproc [minirust_unfold] reduceIntLandLit (Int.land' _ _) := fun e => do
  unless e.isAppOfArity ``Int.land' 2 do return .continue
  intBitLitStep Int.land' e

/-- `|` of two integer literals (`reduceIntLandLit`). -/
simproc [minirust_unfold] reduceIntLorLit (Int.lor' _ _) := fun e => do
  unless e.isAppOfArity ``Int.lor' 2 do return .continue
  intBitLitStep Int.lor' e

/-- `^` of two integer literals (`reduceIntLandLit`). -/
simproc [minirust_unfold] reduceIntXorLit (Int.xor' _ _) := fun e => do
  unless e.isAppOfArity ``Int.xor' 2 do return .continue
  intBitLitStep Int.xor' e

/-- The byte loop of a store (`storeBytes`). Of a byte list of literal length: the loop, which `simp`
then runs (one `set` per byte). Of a list with a symbolic length (a typed copy of a payload whose size is a
variable): the bytes as a whole, instead of the allocation's data when they cover it
(`storeBytes_whole`), else between the data before and after them (`storeBytes_append`), when
`omega` proves the bounds from the hypotheses. -/
simproc [minirust_unfold] reduceStoreBytes (MiniRust.storeBytes _ _ _) := fun e => do
  unless e.isAppOfArity ``MiniRust.storeBytes 5 do return .continue
  let data := e.getArg! 2
  let off := e.getArg! 3
  let bytes := e.getArg! 4
  let loop : SimpM Simp.Step := do
    let some e' ← withDefault (unfoldDefinition? e) | return .continue
    return .visit { expr := e'.headBeta }
  if bytes.isAppOfArity ``List.toArray 2 && bytes.appArg!.listLit?.isSome then return ← loop
  let sizeOf (a : Expr) : SimpM (Expr × Expr) := do
    let t ← mkAppM ``Array.size #[a]
    let r ← Simp.simp t
    return (r.expr, ← r.getProof)
  let (n, hn) ← sizeOf bytes
  if n.nat?.isSome then return ← loop
  let (m, hm) ← sizeOf data
  if ← isDefEq off (mkNatLit 0) then
    let eq ← mkEq m n
    if let some h ← (if m == n then some <$> mkEqRefl m else proveByOmega eq) then
      let pf ← mkAppM ``MiniRust.storeBytes_whole #[data, bytes, off, n, m, hn, hm, ← mkEqRefl off, h]
      return .visit { expr := bytes, proof? := some pf }
  let some h ← proveByOmega (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, n], m])
    | return .continue
  let pf ← mkAppM ``MiniRust.storeBytes_append #[data, bytes, off, n, m, hn, hm, h]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- Decide the proposition `p` with `omega` from the local hypotheses: `some (true, proof of p)`,
`some (false, proof of ¬p)`, or `none`. -/
def decideByOmega (p : Expr) : MetaM (Option (Bool × Expr)) := do
  if let some h ← proveByOmega p then return some (true, h)
  if let some h ← proveByOmega (mkNot p) then return some (false, h)
  return none

/-- Rewrite a comparison to `True`/`False` when `omega` decides it from the hypotheses. -/
def omegaCmpStep (e : Expr) : MetaM Simp.Step := do
  unless e.hasFVar do return .continue
  let e' := unfoldNumAbbrevs e
  -- `h` proves `e'` or `¬e'`, definitionally `e` or `¬e`
  match ← decideByOmega e' with
  | some (true, h) =>
    let h ← mkExpectedTypeHint h e
    return .done { expr := mkConst ``True, proof? := some (← mkAppM ``eq_true #[h]) }
  | some (false, h) =>
    let h ← mkExpectedTypeHint h (mkNot e)
    return .done { expr := mkConst ``False, proof? := some (← mkAppM ``eq_false #[h]) }
  | none => return .continue

/-- Integer `≤` between terms with variables (addresses, offsets), decided by `omega` from the
hypotheses about oracle answers. -/
simproc [minirust_unfold] reduceIntLeByOmega ((_ : Int) ≤ _) := fun e => omegaCmpStep e

/-- Integer `<`, as `reduceIntLeByOmega`. -/
simproc [minirust_unfold] reduceIntLtByOmega ((_ : Int) < _) := fun e => omegaCmpStep e

/-- Integer `=` between terms with variables, decided by `omega` from the hypotheses: e.g. the
test of `if n == 0` with `1 ≤ n` in context. Without it such a test stays symbolic and execution
stalls (it needed a hand-written `n ≠ 0`). -/
simproc [minirust_unfold] reduceIntEqByOmega ((_ : Int) = _) := fun e => omegaCmpStep e

/-- Natural-number `=` with variables, as `reduceIntEqByOmega`. -/
simproc [minirust_unfold] reduceNatEqByOmega ((_ : Nat) = _) := fun e => omegaCmpStep e

/-- Natural-number `≤` with variables, decided by `omega`. -/
simproc [minirust_unfold] reduceNatLeByOmega ((_ : Nat) ≤ _) := fun e => omegaCmpStep e

/-- Natural-number `<` with variables, decided by `omega`. -/
simproc [minirust_unfold] reduceNatLtByOmega ((_ : Nat) < _) := fun e => omegaCmpStep e

/-- `max a b` / `min a b` when `omega` decides `a ≤ b` or `b ≤ a`. -/
def maxMinStep (ns : Name) (isMax : Bool) (a b : Expr) : MetaM Simp.Step := do
  unless a.hasFVar || b.hasFVar do return .continue
  if let some h ← proveByOmega (← mkAppM ``LE.le #[b, a]) then
    -- `b ≤ a`: `max a b = a`, `min a b = b`
    let thm := ns ++ (if isMax then `max_eq_left else `min_eq_right)
    return .done { expr := if isMax then a else b, proof? := some (← mkAppM thm #[h]) }
  if let some h ← proveByOmega (← mkAppM ``LE.le #[a, b]) then
    let thm := ns ++ (if isMax then `max_eq_right else `min_eq_left)
    return .done { expr := if isMax then b else a, proof? := some (← mkAppM thm #[h]) }
  return .continue

simproc [minirust_unfold] reduceIntMaxByOmega (max (_ : Int) _) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  maxMinStep `Int true a b

simproc [minirust_unfold] reduceIntMinByOmega (min (_ : Int) _) := fun e => do
  let_expr Min.min _ _ a b ← e | return .continue
  maxMinStep `Int false a b

simproc [minirust_unfold] reduceNatMaxByOmega (max (_ : Nat) _) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  maxMinStep `Nat true a b

simproc [minirust_unfold] reduceNatMinByOmega (min (_ : Nat) _) := fun e => do
  let_expr Min.min _ _ a b ← e | return .continue
  maxMinStep `Nat false a b

/-- `x % n = x` (natural numbers) when `omega` proves `x < n`. -/
simproc [minirust_unfold] reduceNatModByOmega ((_ : Nat) % _) := fun e => do
  let_expr HMod.hMod _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := x, proof? := some (← mkAppM ``Nat.mod_eq_of_lt #[h]) }

/-- `(a + c) / n * n = a + c / n * n` for literals `n` and `c` (`a / n * n = a` without `c`), when
`omega` proves it (`a` is a multiple of `n`): the size of a struct, rounded up to its alignment
(`TupleHeadLayout.head_size_and_align`), whose end is a variable. -/
simproc [minirust_unfold] reduceNatRoundUp ((_ : Nat) / _ * _) := fun e => do
  let_expr HMul.hMul _ _ _ _ d n ← e | return .continue
  let_expr HDiv.hDiv _ _ _ _ x n' ← d | return .continue
  let some nv := n.nat? | return .continue
  unless n'.nat? == some nv && nv > 1 do return .continue
  let (a, c) := match_expr x with
    | HAdd.hAdd _ _ _ _ a c => if let some cv := c.nat? then (a, cv / nv * nv) else (x, 0)
    | _ => (x, 0)
  unless a.hasFVar do return .continue
  let r ← if c == 0 then pure a else mkAppM ``HAdd.hAdd #[a, mkNatLit c]
  let some h ← proveByOmega (← mkEq e r) | return .continue
  return .done { expr := r, proof? := some h }

/-- `x / n = 0` (natural numbers) when `omega` proves `x < n`. -/
simproc [minirust_unfold] reduceNatDivByOmega ((_ : Nat) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := mkNatLit 0, proof? := some (← mkAppM ``Nat.div_eq_of_lt #[h]) }

/-- `x / n = 0` (integers) when `omega` proves `0 ≤ x < n`. -/
simproc [minirust_unfold] reduceIntDivByOmega ((_ : Int) / _) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ x n ← e | return .continue
  unless x.hasFVar do return .continue
  let some h1 ← proveByOmega (← mkAppM ``LE.le #[mkIntLit 0, x]) | return .continue
  let some h2 ← proveByOmega (← mkAppM ``LT.lt #[x, n]) | return .continue
  return .done { expr := mkIntLit 0, proof? := some (← mkAppM ``Int.ediv_eq_zero_of_lt #[h1, h2]) }

/-- Decoding the bytes of an encoded unsigned integer `x` gives back the byte recomposition
`((x / 256^(n-1) * 256 + x / 256^(n-2) % 256) * 256 + …) * 256 + x % 256`
(`Endianness.decode` of `Endianness.encode`, after `simp`). Rewrite it to `x` when `omega` proves
the equation from the hypotheses (`0 ≤ x < 256^n`): division and remainder by literals are
linear for `omega`. Only the complete recomposition has the shape `_ * 256 + x % 256` (the
inner partial sums end in `x / 256^k % 256`), so `omega` is asked once per decode. Without this,
a loop variable that holds an arbitrary integer (not a small counter) comes back from memory as
this sum, which grows with every iteration. -/
simproc [minirust_unfold] reduceIntByteRecompose ((_ : Int) * 256 + _ % 256) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ high low ← e | return .continue
  let_expr HMod.hMod _ _ _ _ x n ← low | return .continue
  unless n.int? == some 256 && x.hasFVar do return .continue
  -- Without `omega`: a level `y / (a * 256) * 256 + y / a % 256` collapses to `y / a`, and the
  -- last one `y / 256 * 256 + y % 256` to `y`, for any `y` (`Int.ediv_mul_add_emod_step`/`_256`).
  -- Simp rewrites bottom-up, so a whole recomposition whose top byte is `y / 256^(n-1)` (its
  -- `% 256` dropped by the bound) collapses level by level: no `omega` on 2n divisions, which
  -- took ~1.5 s per 8-byte load of a pointer.
  let divArgs? (t : Expr) : Option (Expr × Expr) :=
    if t.isAppOfArity ``HDiv.hDiv 6 then some (t.getArg! 4, t.getArg! 5) else none
  if high.isAppOfArity ``HMul.hMul 6 && (high.getArg! 5).int? == some 256 then
    if let some (hy, hb) := divArgs? (high.getArg! 4) then
      if let some bv := hb.int? then
        if x == hy && bv == 256 then
          return .done { expr := x, proof? := some (mkApp (mkConst ``Int.ediv_mul_add_emod_256) x) }
        if let some (y, a) := divArgs? x then
          if let some av := a.int? then
            if y == hy && av > 0 && bv == av * 256 then
              let ha ← mkDecideProof (← mkAppM ``LT.lt #[mkIntLit 0, a])
              let hbp ← mkDecideProof (← mkEq hb (← mkAppM ``HMul.hMul #[a, mkIntLit 256]))
              let pf := mkAppN (mkConst ``Int.ediv_mul_add_emod_step) #[y, a, hb, ha, hbp]
              return .done { expr := x, proof? := some pf }
  -- `x` must itself not be a division (that is an inner partial sum's last byte).
  if x.isAppOfArity ``HDiv.hDiv 6 then return .continue
  let some h ← proveByOmega (← mkEq e x) | return .continue
  return .done { expr := x, proof? := some h }

end MiniRust.Simprocs
