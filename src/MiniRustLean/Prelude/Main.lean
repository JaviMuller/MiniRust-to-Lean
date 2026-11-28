/-!
# MiniRust prelude

Port of `upstream/minirust/spec/prelude/main.md`, plus the parts of `libspecr` (the spec's
standard library, version 0.1.41) that the spec relies on: `Int` helpers, `Size`, `Align`,
`Signedness`, `Endianness`, `Map`, `IntDistribution` and the non-determinism primitives.

Representation choices (see `docs/DEVIATIONS.md`):
* `Int` is Lean's `Int` (arbitrary precision, like libspecr's `Int`).
* `Size` and `Align` are byte counts as `Nat`. libspecr's `Size::from_bytes` (which fails on
  negative input) becomes `Size.fromBytes? : Int → Option Size`.
* `Map K V` is an association list. Lookups return the first binding.
* `List T` is Lean's `List` (or `Array` where the spec uses lists as byte buffers).
-/

namespace MiniRust

/-! ## libspecr basics -/

/-- `libspecr::Signedness`. -/
inductive Signedness where
  | Unsigned
  | Signed
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `libspecr::Size`: a non-negative number of bytes. -/
abbrev Size := Nat

/-- `type Offset = Size;` (spec/prelude/main.md). -/
abbrev Offset := Size

/-- `libspecr::Align`: a power of two, in bytes. The power-of-two invariant is established by
`Align.fromBytes?` (libspecr `Align::from_bytes`) and by the JSON importer. -/
abbrev Align := Nat

/-- libspecr `Size::from_bytes`: `None` for negative input. -/
def Size.fromBytes? (i : Int) : Option Size :=
  if i < 0 then none else some i.toNat

/-- libspecr `Int::is_power_of_two` restricted to `Nat`. -/
def Nat.isPowerOfTwoB (n : Nat) : Bool :=
  n != 0 && (n &&& (n - 1)) == 0

/-- libspecr `Align::from_bytes`: `None` unless the argument is a (positive) power of two. -/
def Align.fromBytes? (i : Int) : Option Align :=
  if i > 0 && Nat.isPowerOfTwoB i.toNat then some i.toNat else none

/-- libspecr `Align::is_aligned`: `addr % align == 0`. -/
def Align.isAligned (a : Align) (addr : Int) : Bool :=
  addr % (a : Int) == 0

/-- libspecr `Size::align_to`: round `s` up to the next multiple of `a`. -/
def Size.alignTo (s : Size) (a : Align) : Size :=
  if a = 0 then s else ((s + a - 1) / a) * a

/-- libspecr `Size::bits`. -/
def Size.bits (s : Size) : Nat := s * 8

/-- libspecr `Int::bring_in_bounds`: the unique value equal to `i` modulo `2^(8*size)` in the
range of the integer type with the given signedness and size. -/
def Int.bringInBounds (i : Int) (signed : Signedness) (size : Size) : Int :=
  let m : Int := 2 ^ (Size.bits size)
  let rem := i % m   -- Lean's `%` on `Int` is Euclidean: `0 ≤ rem < m` for `m > 0`.
  match signed with
  | .Unsigned => rem
  | .Signed => if rem ≥ m / 2 then rem - m else rem

/-- libspecr `Int::in_bounds`. -/
def Int.inBounds (i : Int) (signed : Signedness) (size : Size) : Bool :=
  i == Int.bringInBounds i signed size

/-- Rust's truncating integer division (`BigInt` `/`), used where the spec writes `/` on `Int`. -/
def Int.rdiv (a b : Int) : Int := Int.tdiv a b

/-- Rust's truncating remainder (`BigInt` `%`), used where the spec writes `%` on `Int`. -/
def Int.rrem (a b : Int) : Int := Int.tmod a b

/-- libspecr `Int::rem_euclid` (for `b ≠ 0`, Lean's `%` is already Euclidean). -/
def Int.remEuclid (a b : Int) : Int := a % b

/-- Two's complement bitwise `&`, `|`, `^` on unbounded integers, computed in a finite width
`w` that is large enough for both operands (libspecr uses `BigInt`'s two's complement ops). -/
def Int.bitwise (f : BitVec w → BitVec w → BitVec w) (a b : Int) : Int :=
  (f (BitVec.ofInt w a) (BitVec.ofInt w b)).toInt

/-- A width in which the two's complement representation of `a` and `b` fits. -/
def Int.bitwiseWidth (a b : Int) : Nat :=
  max a.natAbs.log2 b.natAbs.log2 + 2

/-- `BigInt` `&`. -/
def Int.land' (a b : Int) : Int := Int.bitwise (w := Int.bitwiseWidth a b) (· &&& ·) a b
/-- `BigInt` `|`. -/
def Int.lor' (a b : Int) : Int := Int.bitwise (w := Int.bitwiseWidth a b) (· ||| ·) a b
/-- `BigInt` `^`. -/
def Int.xor' (a b : Int) : Int := Int.bitwise (w := Int.bitwiseWidth a b) (· ^^^ ·) a b

/-- `libspecr::Endianness`. -/
inductive Endianness where
  | LittleEndian
  | BigEndian
  deriving DecidableEq, Repr, Inhabited

/-- libspecr `Endianness::decode`: interpret `bytes` (non-empty) as a two's complement (if
`Signed`) or unsigned integer. -/
def Endianness.decode (e : Endianness) (signed : Signedness) (bytes : List UInt8) : Int :=
  let be := match e with | .LittleEndian => bytes.reverse | .BigEndian => bytes
  match be with
  | [] => 0
  | b :: rest =>
    let first : Int := match signed with
      | .Signed => if b.toNat ≥ 128 then (b.toNat : Int) - 256 else b.toNat
      | .Unsigned => b.toNat
    rest.foldl (fun acc b => acc * 256 + b.toNat) first

/-- libspecr `Endianness::encode`: `none` if `int` is out of bounds for the type. -/
def Endianness.encode (e : Endianness) (signed : Signedness) (size : Size) (int : Int) :
    Option (List UInt8) :=
  if !Int.inBounds int signed size then none else
  let u : Nat := (int % (2 ^ (Size.bits size) : Int)).toNat
  -- big-endian byte list of `u` in `size` bytes
  let be := (List.range size).reverse.map (fun j => UInt8.ofNat ((u >>> (j * 8)) % 256))
  some (match e with | .LittleEndian => be.reverse | .BigEndian => be)

/-! ## `Map` (libspecr `Map`) as an association list -/

/-- libspecr `Map<K, V>`. Represented as an association list; the JSON importer preserves
the order of the input. Keys are unique in well-formed maps (the importer checks this). -/
abbrev Map (K V : Type) := List (K × V)

namespace Map
variable {K V : Type} [BEq K]

/-- libspecr `Map::get`. -/
def get? (m : Map K V) (k : K) : Option V := List.lookup k m

/-- libspecr `Map::contains_key`. -/
def contains (m : Map K V) (k : K) : Bool := (List.lookup k m).isSome

/-- libspecr `Map::remove`: removes the binding (if any). -/
def remove (m : Map K V) (k : K) : Map K V := m.filter (fun p => !(p.1 == k))

/-- libspecr `Map::insert`: replaces any existing binding. New keys are appended. -/
def insert (m : Map K V) (k : K) (v : V) : Map K V :=
  if Map.contains m k then m.map (fun p => if p.1 == k then (k, v) else p) else m ++ [(k, v)]

/-- libspecr `Map::keys`. -/
def keys (m : Map K V) : List K := m.map Prod.fst

end Map

/-! ## Termination (spec/prelude/main.md) -/

/-- `TerminationInfo` (spec/prelude/main.md): why the machine stopped. -/
inductive TerminationInfo where
  /-- The execution encountered undefined behaviour. -/
  | Ub (msg : String)
  /-- The program was executed and the machine stopped without error. -/
  | MachineStop
  /-- The program terminated with a panic. -/
  | Abort
  /-- The program was ill-formed. -/
  | IllFormed (msg : String)
  /-- The program did not terminate but no thread can make progress. -/
  | Deadlock
  /-- The program terminated successfully but memory was leaked. -/
  | MemoryLeak
  deriving DecidableEq, Repr, Inhabited

/-- The outcome of running the interpreter, and the error type of its monad.

`term` is a spec outcome (`TerminationInfo`). The other cases have no counterpart in the spec:
* `outOfFuel`: the fuel bound was reached (the brief's explicit fuel outcome);
* `noBehavior`: the oracle answered a `pick` with a value that fails the spec's predicate, so
  this oracle describes no execution of the spec (theorems exclude it like `outOfFuel`);
* `unsupported`: a feature that is not ported yet (temporary, while the port is incomplete);
* `specPanic`: the spec would `panic!`/`unwrap`/`assert!`. For well-formed programs this is a
  spec bug; while `check_wf` is not ported, it can also mean an ill-formed program. -/
inductive Outcome where
  | term (t : TerminationInfo)
  | outOfFuel
  | noBehavior (msg : String)
  | unsupported (feature : String)
  | specPanic (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- Spec `Result<T>`: a fallible computation (the spec's `Result<T, TerminationInfo>`, plus the
interpreter-only outcomes above). -/
abbrev Result (α : Type) := Except Outcome α

/-- `throw_ub!`. -/
def throwUB {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] (msg : String) : m α :=
  throwThe Outcome (.term (.Ub msg))

/-- `throw_abort!`. -/
def throwAbort {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] : m α :=
  throwThe Outcome (.term .Abort)

/-- `throw_machine_stop!`. -/
def throwMachineStop {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] : m α :=
  throwThe Outcome (.term .MachineStop)

/-- `throw_memory_leak!`. -/
def throwMemoryLeak {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] : m α :=
  throwThe Outcome (.term .MemoryLeak)

/-- `throw_deadlock!`. -/
def throwDeadlock {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] : m α :=
  throwThe Outcome (.term .Deadlock)

/-- `throw_ill_formed!`. -/
def throwIllFormed {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] (msg : String) : m α :=
  throwThe Outcome (.term (.IllFormed msg))

/-- A spec `panic!` / failed `unwrap` / failed `assert!`. -/
def specPanic {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] (msg : String) : m α :=
  throwThe Outcome (.specPanic msg)

/-- A feature that the port does not cover yet. -/
def unsupported {m : Type → Type} {α : Type} [MonadExceptOf Outcome m] (feature : String) : m α :=
  throwThe Outcome (.unsupported feature)

/-- Spec `x.unwrap()` / `expect`. -/
def unwrapOr {m : Type → Type} {α : Type} [Monad m] [MonadExceptOf Outcome m]
    (msg : String) : Option α → m α
  | some a => pure a
  | none => specPanic msg

/-- `ensure_else_ub` (spec/lang/representation.md). -/
def ensureElseUB {m : Type → Type} [Monad m] [MonadExceptOf Outcome m]
    (b : Bool) (msg : String) : m Unit :=
  if b then pure () else throwUB msg

/-- Lift a `Result` into any monad that can throw outcomes. -/
def liftResult {m : Type → Type} {α : Type} [Monad m] [MonadExceptOf Outcome m] :
    Result α → m α
  | .ok a => pure a
  | .error e => throwThe Outcome e

/-! ## Non-determinism (libspecr `pick` / `predict`) -/

/-- libspecr `IntDistribution`: non-negative `Int`s `x` with `start ≤ x < end`
and `x % divisor == 0`. -/
structure IntDistribution where
  start : Int
  «end» : Int
  divisor : Int
  deriving Repr, DecidableEq

/-- Membership in the support of the distribution. -/
def IntDistribution.contains (d : IntDistribution) (x : Int) : Bool :=
  d.start ≤ x && x < d.«end» && x % d.divisor == 0

/-- The explicit source of non-determinism (the brief's oracle). It answers the `n`-th
`pick` of an execution. It sees the distribution, a hint (a suggestion computed by the
interpreter for the deterministic test oracle; it has no semantic meaning) and the spec's
predicate. Whatever it answers is checked against the support of the distribution and the
predicate; a failing answer ends the run with `Outcome.noBehavior`.

Quantifying over all oracles therefore covers exactly the executions the spec allows. -/
structure Oracle where
  pick : (n : Nat) → IntDistribution → (hint : Int) → (Int → Bool) → Int

/-- Monads that can perform the spec's `pick`. -/
class MonadPick (m : Type → Type) where
  /-- libspecr `pick(distr, pred)`, with a `hint` for the test oracle. -/
  pick : IntDistribution → (hint : Int) → (Int → Bool) → m Int

/-- Search `x, x+div, x+2·div, …` (below `stop`, at most `n` candidates) for one satisfying `ok`. -/
def Oracle.searchUp (ok : Int → Bool) (x stop div : Int) : Nat → Option Int
  | 0 => none
  | n + 1 => if x ≥ stop then none else if ok x then some x else searchUp ok (x + div) stop div n

/-- The deterministic oracle used by the test harness: it tries the hint, then searches the
support of the distribution upwards from the hint, then from the start. -/
def Oracle.test (searchLimit : Nat := 100000) : Oracle where
  pick _ d hint pred :=
    let ok (x : Int) := d.contains x && pred x
    if ok hint then hint else
    let div := if d.divisor > 0 then d.divisor else 1
    let roundUp (s : Int) : Int := ((s + div - 1) / div) * div
    match Oracle.searchUp ok (roundUp (max hint d.start)) d.«end» div searchLimit with
    | some x => x
    | none => (Oracle.searchUp ok (roundUp d.start) d.«end» div searchLimit).getD hint

end MiniRust
