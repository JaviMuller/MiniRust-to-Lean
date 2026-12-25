import MiniRustEntry.Layout.Basic

/-!
# Binary trees of boxes: `Rep.otree` and `TreeAt`

`TreeAt.otree` (`MiniRustEntry/Layout/Basic.lean`) reads a tree of nodes `{ val: i64, left, right }` as the entry
lemma's `Rep.otree`; `treeAt_of_otree` is the converse, from which a proof gets the bytes of each node
(`treeBytes`) and the pointers of its children by `cases` on the tree.
-/

namespace MiniRust

/-- **A `Rep.otree` of nodes `{ val: i64, left, right }` is a `TreeAt`** from its root's pointer. -/
theorem treeAt_of_otree {allocs : List Allocation} :
    ∀ {t : BinTree} {par : Option (Nat × Int)} {ids : List Nat} {bs : Bytes},
      Rep.otree (fun _ => Rep.field 0 8 (Rep.int ⟨.Signed, 8⟩)) (fun _ _ => True) [8, 16] 0 24
        allocs par t.toOTree ids bs → ∃ p, bs = optPtrBytes p ∧ TreeAt allocs p t ids
  | .empty, _, _, _, h => ⟨none, h.2, h.1⟩
  | .node v l r, _, _, _, ⟨k, a, d, i₀, ics, hids, hb, hk, ha, hd, _, ⟨_, hv⟩, i₁, i₂, hics, _, hl, i₃, i₄, hi₂, _, hr, hi₄⟩ => by
    obtain ⟨pl, hpl, tl⟩ := treeAt_of_otree hl
    obtain ⟨pr, hpr, tr⟩ := treeAt_of_otree hr
    simp only [List.drop_zero] at hv hpl hpr
    have hvv := encodeInt_i64_inv hv.2
    obtain ⟨rfl, ev⟩ := Rep.int_i64_bytes hvv hv
    subst hi₄ hi₂ hics hids hb
    have hde : d = treeBytes v pl pr := by
      rw [treeBytes, ← ev, ← hpl, ← hpr]
      have e1 : d = d.take 8 ++ d.drop 8 := (List.take_append_drop 8 d).symm
      have e2 : d.drop 8 = (d.drop 8).take 8 ++ d.drop 16 := by
        conv_lhs => rw [← List.take_append_drop 8 (d.drop 8), List.drop_drop]
      have e3 : d.drop 16 = (d.drop 16).take 8 := by rw [List.take_of_length_le (by simp; omega)]
      conv_lhs => rw [e1, e2, e3]
      simp
    subst hde
    exact ⟨some (k, a), rfl, pl, pr, i₁, i₃, by simp, hk, ha, hvv, tl, tr⟩

end MiniRust
