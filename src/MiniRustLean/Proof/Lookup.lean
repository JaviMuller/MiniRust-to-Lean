import MiniRustLean.Proof.CallHeap

/-!
# Lookups in a caller's allocation list

After a call, the machine's allocation list is the caller's list with the callee's `junk`
somewhere inside it, nested as the caller's locals were pushed:
`pre.set r … ++ (a₀ :: a₁ :: … :: (junk₁ ++ (… :: junk₂ ++ …)))`. A callee's postcondition (on an
allocation `kn` it made, e.g. a new heap buffer) is a lookup in the callee's own exit list, nested
differently. `minirust_lookup` rewrites a lookup `l[i]?` to a lookup in the one part of `l` that
holds index `i`: through `++` (left or right of the prefix length), `::` (past the head) and
`set` (another index passes through; the same index, in bounds, is the value written). `omega` decides each step from the bounds in the context (the `k ≤ kn` of the
summary), so no proof spells out how the lists nest. Used at both ends, it leaves two lookups in
the same `junk`, at indices that `omega` proves equal (`minirust_lookup_close h`).
-/

namespace MiniRust

/-- A lookup at a positive index skips the head. -/
theorem getElem?_cons_of_pos {α} {a : α} {l : List α} {i : Nat} (h : 0 < i) :
    (a :: l)[i]? = l[i - 1]? := by
  cases i with
  | zero => omega
  | succ i => simp

/-- A lookup at the index just written, in bounds, is the value written. -/
theorem getElem?_set_of_index_eq {α} {l : List α} {i j : Nat} {a : α} (e : i = j)
    (h : i < l.length) : (l.set i a)[j]? = some a := by
  subst e; exact List.getElem?_set_self h

/-- The side condition of one `minirust_lookup` step: a bound on the index against a length. -/
macro "minirust_lookup_disch" : tactic => `(tactic| ((try simp only [List.length_append,
  List.length_cons, List.length_set, List.length_nil]); omega))

/-- `minirust_lookup [at h]`: rewrite each lookup `l[i]?` to a lookup in the part of `l` (through
`++`, `::` and `set`) that holds `i`. -/
syntax "minirust_lookup" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| minirust_lookup $[$loc]?) => `(tactic|
      simp (disch := minirust_lookup_disch) only [List.getElem?_append_left,
        List.getElem?_append_right, getElem?_cons_of_pos, List.getElem?_cons_zero,
        List.getElem?_set_ne, getElem?_set_of_index_eq,
        List.length_append, List.length_cons, List.length_set, List.length_nil] $[$loc]?)

/-- A lookup at an index equal to one known. -/
theorem getElem?_of_index_eq {α} {l : List α} {i j : Nat} {a : α} (h : l[j]? = some a)
    (e : i = j) : l[i]? = some a := e ▸ h

/-- `minirust_lookup_close h`: close a lookup goal `l[i]? = some a` from `h : l'[i']? = some a`:
`h` walked down to a part `p` of `l'` (`minirust_lookup`) gives the bound `i' < p.length`, which
places the goal's index in the same part `p` of `l`; then `i = i'` by `omega`. -/
macro "minirust_lookup_close " h:ident : tactic => `(tactic| (
  minirust_lookup at $h:ident
  have := (List.getElem?_eq_some_iff.mp $h).1
  minirust_lookup
  exact getElem?_of_index_eq $h (by omega)))

end MiniRust
