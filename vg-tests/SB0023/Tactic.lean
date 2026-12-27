import MiniRustStd.Drop.Own
import SB0023.Base

/-!
# SB-0023: tactics for the functions that move forests

A function owns its values in `o : Own …`; `hR0` is the caller's place, `hR` the same in the present memory, `hPl` the length of the
caller's memory.

* `own_init`: at the start, from the caller's facts `hH`, `hN`, `hh`, `hslot`;
* `own_to [f]`, `own_rec [f]`, `own_run n`: symbolic execution up to a call of `f`, up to a call of the function itself, or up to the return;
* `own_args k es fs`, `own_argsL k es fs`: at the entry of a callee with `k` allocations that takes the values `es` and leaves `fs` alone; the
  second for a callee that also changes a local through a reference;
* `own_back`, `own_backL`: after its return;
* `own_end`: at the function's return;
* `name24 h`, `name_tree h with v t`: the bytes of a forest's header or a tree, by name, and that they are a value of their type.
-/

namespace MiniRust.VGTest.SB0023
open MiniRust MiniRust.Library
open MiniRust.Entry (RepV GoodV)

/-- The bytes written out. -/
macro "bytes_norm" "at" hs:(ppSpace colGt ident)* " ⊢" : tactic => `(tactic| simp only [callFrame1, callFrame2, callFrame3, soloMachine, vecHdr, vecPtr, ptrBytes, boolBytes, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte, u64Bytes, i64Bytes, i64LE, List.map_cons, List.map_nil,
  List.toList_toArray, List.append_toArray, Array.replicate, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at $hs* ⊢)

set_option hygiene false in
macro "own_init" : tactic => `(tactic| (
  have o := Own.start hN hH hh
  have hrc : r ∉ c := fun h => by obtain ⟨_, -, -, hR⟩ := hslot.elim; have := hh r h _ hR; cases this
  have hPl : PLift (pre.length = pre.length) := ⟨rfl⟩
  clear hH hN))

set_option hygiene false in
macro "own_to " "[" f:ident "]" : tactic => `(tactic| (hide_own o; (try minirust_facts); minirust_steps_to_top [$f]; show_own o))
set_option hygiene false in
macro "own_rec " "[" f:ident "]" : tactic => `(tactic| (hide_own o; (try minirust_facts); minirust_steps_to_rec [$f]; show_own o))
set_option hygiene false in
macro "own_run " n:num : tactic => `(tactic| (hide_own o; (try minirust_facts); minirust_run $n; show_own o))

set_option hygiene false in
macro "own_args " k:num ppSpace es:term:max ppSpace fs:term:max : tactic => `(tactic| (
  have hPe := hPl.down; own_call o $k
  obtain ⟨_, q1, q2, q3, q4⟩ := Own.owned (es := $es) (fs := $fs) o))
set_option hygiene false in
macro "own_argsL " k:num ppSpace es:term:max ppSpace fs:term:max : tactic => `(tactic| (
  have hPe := hPl.down; own_call o $k
  obtain ⟨_, q1, q2, q3, q4⟩ := Own.ownedL (es := $es) (fs := $fs) o))

set_option hygiene false in
macro "own_shape" : tactic => `(tactic| (
  clear hL q1 q2 q3 q4 o hPe
  norm_exit at hS
  seg_split hS caller hP
  replace hR := Remains.slot hP hR rfl
  replace hPl := PLift.up (hP.1.trans hPl.down)
  have o := o'
  clear o' hP
  norm_exit at o
  norm_goal
  simp only [soloMachine]))
set_option hygiene false in
/-- After a callee that left `es` and wrote `bs`: `hexit : CallExitO …`. -/
macro "own_back " bs:ident : tactic => `(tactic| (
  check_ok
  obtain ⟨$bs, _, M, _, _, rfl, hL, rfl⟩ := hexit
  obtain ⟨X', J, rfl, ⟨_, hS⟩, nJ, o'⟩ := q4 (by omega) (by minirust_lookup; rfl) rfl rfl hL
  own_shape))
set_option hygiene false in
/-- After `insert`: `w` the new header. -/
macro "own_back_insert " w:ident : tactic => `(tactic| (
  check_ok
  obtain ⟨_, $w, _, M, _, _, ⟨rfl, rfl⟩, hL, rfl⟩ := hexit
  obtain ⟨X', J, rfl, ⟨_, hS⟩, nJ, o'⟩ := q4 (by omega) (by omega) (by minirust_lookup; rfl) rfl rfl (by minirust_lookup; rfl) rfl rfl hL
  own_shape))
set_option hygiene false in
/-- After `remove`: `bs` the element, `w` the new header. -/
macro "own_back_remove " bs:ident ppSpace w:ident : tactic => `(tactic| (
  check_ok
  obtain ⟨$bs, $w, _, M, _, _, rfl, hL, rfl⟩ := hexit
  obtain ⟨X', J, rfl, ⟨_, hS⟩, nJ, o'⟩ := q4 (by omega) (by omega) (by minirust_lookup; rfl) rfl rfl (by minirust_lookup; rfl) rfl rfl hL
  own_shape))

set_option hygiene false in
/-- `own_drop hD n at b s`: from here to the call of the drop glue `hD` for the first value of `o`, in the local `_n`, at block `b` behind its `s`
statements, and to its return. -/
macro "own_drop " hD:term:max ppSpace n:num " at " b:num ppSpace s:num : tactic => `(tactic| (
  hide_own o; (try minirust_facts); minirust_walk_to_block $b $s; (try simp only [soloMachine]); show_own o
  have hPe := hPl.down
  own_here o
  glue_at o $hD $n 0 with M hG hS hO
  clear o
  obtain ⟨⟨_, hp1⟩, hlen1, _, _, _, _, rfl, hf1, hc1⟩ := hG
  replace hc1 := hc1 []
  simp only [List.append_nil, Nat.cast_zero, Int.add_zero] at hc1
  simp only [FnIn, FnAt, Map.get?] at hf1 hp1
  minirust_facts
  minirust_steps_to_top [MiniRust.glueFn]
  minirust_call' hc1 entering 2
  check_ok
  clear hc1 hf1 hp1
  have o := hO _ (by assumption)
  clear hO; (try clear hlen1)
  (try clear hPe)
  (try norm_exit at o)
  seg_split hS caller hP with o
  (try norm_exit at o)
  replace hR := Remains.slot hP hR rfl
  replace hPl := PLift.up (hP.1.trans hPl.down)
  clear hP
  norm_goal
  (try simp only [soloMachine])))

set_option hygiene false in
macro "own_end" : tactic => `(tactic| (
  at_exit
  have hP := Own.seg o hh hPl.down
  own_return_seg o hR0 hP))

set_option hygiene false in
/-- `name24 h with t`: `h : ∃ ids, forestV ts X ids bs`. -/
macro "name24 " h:term:max " with " t:ident : tactic => `(tactic| (
  have hw := $h
  obtain ⟨_, $t⟩ := forest_typed hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := bytes24 (forest_length hw)
  clear hw))
set_option hygiene false in
/-- `name40 h with t`: `h : ∃ ids, treeV t X ids bs`. -/
macro "name40 " h:term:max " with " t:ident : tactic => `(tactic| (
  have hw := $h
  obtain ⟨_, $t⟩ := tree_typed hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := bytes40 (tree_length hw)
  clear hw))
set_option hygiene false in
/-- `name_root o with hr hx t`: the same for the first value `treeV (.node r x ts)` of `o`, with the bounds of the root's value, `hx : l ≤ x ∧ x < u`. -/
macro "name_root " o:ident " with " hr:ident ppSpace hx:ident ppSpace t:ident : tactic => `(tactic| (
  obtain ⟨_, $t⟩ := tree_typed (Own.has $o List.mem_cons_self)
  obtain ⟨_, rfl, hl, $hr, hx1, -⟩ := own_bytes $o List.mem_cons_self
  have $hx := id hx1
  unfold I64 at $hx:ident
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := bytes24 hl
  clear hl hx1))
set_option hygiene false in
/-- `name_node h with l hr hx t`: `h : ∃ ids, treeV (.node r x ts) X ids bs`: the bytes of the children's header, the rank and the root. -/
macro "name_node " h:term:max " with " hr:ident ppSpace t:ident : tactic => `(tactic| (
  have hw := $h
  obtain ⟨_, $t⟩ := tree_typed hw
  obtain ⟨_, rfl, hl, $hr, -⟩ := node_bytes hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := bytes24 hl
  clear hw hl))

end MiniRust.VGTest.SB0023
