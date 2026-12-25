import MiniRustStd.Vec.Basic
import MiniRustStd.Vec.Reserve
import MiniRustStd.Iter.MapAdaptor
import MiniRustStd.Iter.MapFoldCall

/-!
# `Vec::spec_extend` with an iterator of known length

`extend_trusted`: `reserve`, then `for_each` with the writer.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Simps.Prefix MiniRust.Simps.Payload MiniRust.Simps.TypedTuple

/-- **`Vec::<U>::spec_extend(&mut self, iter)`** (`extend_trusted`) for an iterator `mb` whose `size_hint` is `(cnt, Some(cnt))`, with room for `cnt`
elements behind the `n` in the `Vec`: `for_each` with the writer that starts at `n`. -/
theorem extendTrusted (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : ExtendTrusted.Names) (mf : List (Nat × Ty)) (sz rs ral : Nat) (hb : ExtendTrusted.Body prog ns mf sz rs ral) (hp : ExtendTrusted.Ptrs fp ns)
    (hrs : 0 < rs) (hrs2 : rs ≤ I64_MAX) (hral : ElemAlign ral) (hsz8 : sz % 8 = 0) (hsz : sz ≤ I64_MAX) (hsz0 : 0 < sz)
    (mb : Bytes) (hml : mb.length = sz) (vM : Val BasicMemory) (pre post : List Allocation) (hM : TypedAt pre (mapV mf sz).ty vM mb) (cnt n : Nat)
    (hh : RefCallIn o prog gp fp vp ns.Map_size_hint sz 8 hintV mb pre (hintBytes cnt))
    (kx : Nat) (ax : Int) (kd : AllocationKind) (dl dr : Bytes) (p : Option (Nat × Int)) (cap : Nat)
    (hX : pre[kx]? = some ⟨(dl ++ vecHdr cap (vecPtr ral p) n ++ dr).toArray, ax, 8, kd, true, ()⟩) (hdl : dl.length % 8 = 0)
    (hax : BoxAddr ax (dl.length + 24 + dr.length)) (hp0 : 0 < vecAddr ral p) (hp1 : vecAddr ral p < U64_MOD)
    (hc2 : (cap : Int) ≤ I64_MAX) (hle : n + cnt ≤ cap)
    (hfe : Fn2To o prog gp fp vp ns.Map_for_each (mapV mf sz) writerV unitV mb
      (extendEnv kx (ax + dl.length + 16) n (vecPtr ral p)) pre [] post) :
    ∀ (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot post r raddr 0 1 → LocalAddr raddr 1 0 → LocalAddr x0 1 0 → LocalAddr x1 8 8 → LocalAddr x2 8 sz →
      Reaches o (CallExit prog gp fp vp post r raddr 1 #[] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨#[], x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kx (ax + dl.length)).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨mb.toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (ExtendTrusted.Vec_spec_extend ns mf sz rs ral) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro k r raddr x0 x1 x2 acc cf callers nb ub c out hk hslot hr h0 h1 h2
  subst hk
  minirust_open hb hp
  obtain ⟨hr1, hR⟩ := hslot.elim0
  have hl := hfe.1
  have e0 : (0 : Int) < ral := by exact_mod_cast hral.pos
  have e1 : (ral : Int) ≤ 8 := by exact_mod_cast hral.le
  have hX2 : pre[kx]? = some ⟨((dl ++ ((u64Bytes cap).toList ++ vecPtr ral p)) ++ ((u64Bytes n).toList ++ dr)).toArray, ax, 8, kd, true, ()⟩ := by
    rw [hX]; simp [vecHdr]
  have hdl2 : (dl ++ ((u64Bytes cap).toList ++ vecPtr ral p)).length = dl.length + 16 := by simp [u64Bytes, vecPtr_length]
  obtain ⟨hax1, hax2, hax3⟩ := id hax
  obtain ⟨vw, hW⟩ := extendEnv_typed (al := ral) (n := n) hX2 (by rw [hdl2]; push_cast; omega)
    ⟨by simp, hax2, by rw [hdl2]; push_cast at hax3 ⊢; omega⟩ (by omega) hp0 hp1
  have hdl3 : ax + ((dl ++ ((u64Bytes cap).toList ++ vecPtr ral p)).length : Nat) = ax + dl.length + 16 := by rw [hdl2]; push_cast; omega
  rw [hdl3] at hW
  clear hX2 hdl2 hdl3
  have hW' := hW
  have hXs : Unit → _ := fun _ => hX
  obtain ⟨⟨ph, hph⟩, _, lsh, blh, sth, rfl, hnh, HH⟩ := hh.call
  obtain ⟨-, ⟨pf, hpf⟩, _, lsf, blf, stf, rfl, hnf, H⟩ := hfe
  simp only [vecHdr, extendEnv, List.toList_toArray, List.cons_append, List.nil_append, List.append_assoc] at hX H hW
  obtain ⟨hdecW, hencW, hchkW, habiW, hretW⟩ := hW
  obtain ⟨hdecM, hencM, hchkM, habiM, hretM⟩ := hM
  have hkl : kx < pre.length := (List.getElem?_eq_some_iff.mp hX).1
  have HR := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 h6 (h7 : kx ≠ r) =>
    vecReserve_summary o prog gp fp vp ns.VecReserve rs ral h_VecReserve p_VecReserve hrs hrs2 hral n cnt (by omega) (by omega) (pre ++ L) k r raddr x0 x1 x2 acc cf callers
      nb ub c out kx ax kd dl dr p cap h1 h2 h3 h4 h5 h6 (by rw [List.getElem?_append_left hkl]; exact hXs ()) hdl hax h7 hp0 hp1 hc2 (by omega)
  have HA := fun (L : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access) (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String) h1 h2 h3 h4 h5 (h7 : kx ≠ r) =>
    vecAsMutPtr_summary o prog gp fp vp ns.VecAsMutPtr h_VecAsMutPtr p_VecAsMutPtr ral (pre ++ L) k r raddr x0 x1 acc cf callers
      nb ub c out kx ax kd dl dr p cap n h1 h2 h3 h4 h5 (by rw [List.getElem?_append_left hkl]; exact hXs ()) hdl hax h7 hp0 hp1
  dsimp only [Run2, unitV, writerV, mapV, hintV] at *
  simp only [FnIn, FnAt, Map.get?] at *
  subst hml
  have hmne : mb ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hp0' := hp0
  have hp1' := hp1
  rcases p with _ | ⟨kb, ab⟩
  case' none =>
    have hrb : (u64Bytes ral).toList = [.Init (UInt8.ofNat ral) none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := by
      rcases hral with rfl | rfl | rfl | rfl <;> rfl
    simp only [vecPtr, hrb] at H hdecW hencW hchkW habiW hretW
    clear hrb
  all_goals
    simp only [vecPtr, vecAddr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at hX H hdecW hencW hchkW habiW hretW hp0' hp1'
    minirust_facts
    simp only [callFrame2, soloMachine, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.refFn]
    minirust_call2 HH entering 2
    simp only [soloMachine, hintBytes, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [VecReserve.Vec_reserve]
    minirust_call2 HR entering 3
    simp only [soloMachine, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to [VecAsMutPtr.Vec_as_mut_ptr]
    minirust_call2 HA entering 2
    simp only [soloMachine, vecPtr, ptrBytes, u64Bytes, List.toList_toArray, List.cons_append, List.nil_append] at ⊢
    minirust_steps_to_top [MiniRust.fn2]
    minirust_call2 H entering 3
    simp only [callFrame2, soloMachine, ← hl] at ⊢
    minirust_run 24
    refine Reaches.here (M := BasicMemory) ?_
    refine CallExit.unit_junk hR ?_
    minirust_junk_parts

end MiniRust.Library
