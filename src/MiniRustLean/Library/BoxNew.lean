import MiniRustLean.Library.BundlesBox
import MiniRustLean.Proof.BoxPayload
import MiniRustLean.Proof.Compose
import MiniRustLean.Library.BoxNewUninit

/-!
# `Box::<T>::new`, for every `T`

The payload type `pt` is any type of `sz` bytes aligned to 8, and the value moved into the box any value
whose representation is valid where the call runs (`TypedAt`, `Proof/BoxPayload.lean`: from its fields by
`TypedAt.tuple`, for a node as the entry lemma describes it by `typedAt_node`, for a concrete struct by
`minirust_typed_at`).
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Prefix MiniRust.Simps.Sublist MiniRust.Simps.Payload

/-- **`Box::<T>::new(x)`** moves the argument's bytes `pl` (the value `v` of type `pt`) into a new heap
allocation `kh` of their size and returns the pointer to its start; nothing else changes. `hg` is the
address of the global that `exchange_malloc`'s layout check refers to (bundle `BoxNewUninit`). -/
theorem boxNew_summary (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : BoxNew.Names) (pt : Ty) (sz : Nat)
    (hb : BoxNew.Body prog ns sz pt sz) (hp : BoxNew.Ptrs fp ns)
    (hpt : pt.layout T = .Sized sz 8) (h0 : 0 < sz) (h62 : sz < 4611686018427387904)
    (ag : Int) (kg : Nat) (hg : List.lookup ns.BoxNewUninit.g0 gp = some ⟨ag, some (⟨kg⟩, ())⟩)
    (hag : 0 < ag) (hag' : ag < 18446744073709551616)
    (v : Val BasicMemory) (pl : List (AbstractByte BasicProvenance)) (hl : pl.length = sz) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String),
      pre.length = k → RetSlot pre r raddr 8 8 → TypedAt pre pt v pl →
      raddr % 8 = 0 → 0 < raddr → raddr + 8 < 18446744073709551616 →
      x0 % 8 = 0 → 0 < x0 → x0 + 8 < 18446744073709551616 →
      x1 % 8 = 0 → 0 < x1 → x1 + sz < 18446744073709551616 →
      Reaches o (fun m => ∃ (kh : Nat) (ah : Int), k ≤ kh ∧ (BoxAddr ah sz ∧ Fresh pre ah sz) ∧
          CallExitH prog gp fp vp pre r raddr 8 (ptrBytes kh ah).toArray [kh]
            (fun allocs => allocs[kh]? = some ⟨pl.toArray, ah, 8, .Heap, true, ()⟩)
            cf callers nb out m)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨pl.toArray, x1, 8, .Stack, true, ()⟩])
          acc (callFrame1 (BoxNew.Box_new ns sz pt sz) 5 k x0 x1 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 acc cf callers nb ub c out hk hslot hT hr hr' hr'' h0 h0' h0''
    h1 h1' h1''
  subst hk; subst hl
  have hne : pl ≠ [] := List.ne_nil_of_length_pos (by omega)
  minirust_open hb hp
  simp only [T, x86_64] at hpt
  obtain ⟨hdec, henc, hchk, habi, hret⟩ := hT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hrl, hR, hR'⟩ := RetSlot.elim8 hslot
  simp only [soloMachine, callFrame1, List.cons_append, List.nil_append, List.replicate_succ,
    List.replicate_zero, Array.replicate] at ⊢
  minirust_steps_to [BoxNewUninit.boxed_box_new_uninit]
  minirust_call_h (boxNewUninit_summary o prog gp fp vp ns.BoxNewUninit h_BoxNewUninit p_BoxNewUninit
    ag kg hg hag hag' ((pl.length : Nat) : Int) (by omega) (by omega)) entering 2
  obtain ⟨kh, ah, hkh, ⟨ha0, ha1, ha2, hfr⟩, junk, accs, chs, hcj, hpost, rfl⟩ := hexit
  minirust_fresh hfr
  obtain ⟨j, rfl⟩ : ∃ j, kh = pre.length + (j + 6) := ⟨kh - (pre.length + 6), by omega⟩
  minirust_lookup at hpost
  replace hpost : junk[j]? = some _ := getElem?_of_index_eq hpost (by omega)
  simp only [Int.toNat_natCast] at hpost
  have hjl : j < junk.length := (List.getElem?_eq_some_iff.mp hpost).1
  have hJ' := fun hh : j < junk.length =>
    Option.some.inj ((List.getElem?_eq_getElem hh).symm.trans hpost)
  simp only [soloMachine, ptrBytes] at ⊢
  minirust_run 300
  refine Reaches.here (M := BasicMemory) ?_
  refine ⟨pre.length + (j + 6), ah, by omega, ⟨⟨ha0, ha1, by omega⟩, hfr⟩, ?_⟩
  unfold CallExitH
  refine ⟨_, _, _, ?_, ?_, rfl⟩
  · simp only [CallJunk.cons_iff, CallJunk.append_iff, CallJunk.nil, true_and, and_true,
      reduceCtorEq, false_and, or_false]
    refine CallJunk.set_heap ?_ rfl (by simp only [List.mem_singleton]; omega)
    convert hcj using 1
    simp only [List.length_append, List.length_cons, List.length_nil]
  · minirust_lookup

end MiniRust.Library
