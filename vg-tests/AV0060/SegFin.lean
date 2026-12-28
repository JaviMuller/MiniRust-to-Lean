import AV0060.SegDead
import AV0060.SegDrop
namespace MiniRust.VGTest.AV0060
open MiniRust MiniRust.Library

/-- The two subtrees in the memory after the boxes `kl`, `kr` were freed: `S` was changed by the inner call, `U` was not. -/
theorem rep_facts {S U : ST} {Q J : List Allocation} {n kl kr : Nat} {ids1 idS idU : List Nat} {bs1 dU : Bytes}
    (hrp : ∀ L' : List Allocation, L'.length = n → S.repN (Q ++ (L' ++ J)) ids1 bs1) (hU : U.repN Q idU dU)
    (hin1 : ∀ j ∈ ids1, (j ∈ idS ∧ j < Q.length) ∨ Q.length + n ≤ j)
    (klS : kl ∉ idS) (krS : kr ∉ idS) (klU : kl ∉ idU) (krU : kr ∉ idU) (hkl : kl < Q.length) (hkr : kr < Q.length)
    (disj : ∀ a ∈ idS, a ∉ idU) (X Y : Allocation) (C D : List Allocation) (hC : C.length = n) :
    S.repN ((Q.set kr X).set kl Y ++ (C ++ (J ++ D))) ids1 bs1 ∧ U.repN ((Q.set kr X).set kl Y ++ (C ++ (J ++ D))) idU dU ∧
    (∀ j ∈ ids1, j < Q.length + (J.length + n) ∧ j ≠ kl ∧ j ≠ kr) ∧ (∀ j ∈ idU, j < Q.length) ∧ (∀ j ∈ ids1, j ∉ idU) := by
  have h1 := hrp C hC
  have hb := ST.repN_bound h1
  have hbU := ST.repN_bound hU
  simp only [List.length_append] at hb
  have hne : ∀ j ∈ ids1, j ≠ kl ∧ j ≠ kr := fun j hj => by
    rcases hin1 j hj with ⟨h, -⟩ | h
    · exact ⟨fun e => klS (e ▸ h), fun e => krS (e ▸ h)⟩
    · omega
  have hset : ∀ j, j ≠ kl → j ≠ kr → ((Q.set kr X).set kl Y)[j]? = Q[j]? := fun j a b => by
    rw [List.getElem?_set_ne (Ne.symm a), List.getElem?_set_ne (Ne.symm b)]
  have hlen : ((Q.set kr X).set kl Y).length = Q.length := by simp only [List.length_set]
  refine ⟨ST.repN_congr (fun j hj => ?_) h1, ST.repN_congr (fun j hj => ?_) hU, fun j hj => ⟨by have := hb j hj; omega, hne j hj⟩, hbU, fun j hj hj' => ?_⟩
  · have hbj := hb j hj
    rcases hin1 j hj with ⟨-, h⟩ | h
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left h, hset j (hne j hj).1 (hne j hj).2]
    · have e := mid_get (Q := (Q.set kr X).set kl Y) (L := C) (J := J) (J' := D) (k := j) (by omega) (by omega)
      have e' := mid_get (Q := Q) (L := C) (J := J) (J' := []) (k := j) (by omega) (by omega)
      rw [List.append_nil] at e'
      rw [e, e', hlen]
  · have := hbU j hj
    rw [List.getElem?_append_left (by omega), hset j (fun e => klU (e ▸ hj)) (fun e => krU (e ▸ hj))]
  · rcases hin1 j hj with ⟨h, -⟩ | h
    · exact disj j h hj'
    · have := hbU j hj'; omega

/-- The ids of the new node: all different, and all in the argument or new. -/
theorem ids_facts {idA idB ids : List Nat} {kl2 kr2 b p : Nat} (hA : idA.Nodup) (hB : idB.Nodup) (hAb : ∀ j ∈ idA, j < b) (hBb : ∀ j ∈ idB, j < b)
    (hk1 : b ≤ kl2) (hk2 : kl2 < kr2) (hAB : ∀ j ∈ idA, j ∉ idB) (hp : p ≤ b)
    (iA : ∀ j ∈ idA, j ∈ ids ∨ p ≤ j) (iB : ∀ j ∈ idB, j ∈ ids ∨ p ≤ j) :
    ((kl2 :: idA) ++ (kr2 :: idB)).Nodup ∧ ∀ j ∈ (kl2 :: idA) ++ (kr2 :: idB), j ∈ ids ∨ p ≤ j := by
  constructor
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.2 ⟨fun h => by have := hAb _ h; omega, hA⟩, List.nodup_cons.2 ⟨fun h => by have := hBb _ h; omega, hB⟩, ?_⟩
    intro a ha c hc e
    subst e
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hc with h | hc
    · omega
    · have := hBb _ hc; omega
    · have := hAb _ ha; omega
    · exact hAB _ ha hc
  · intro j hj
    rcases List.mem_append.1 hj with h | h <;> rcases List.mem_cons.1 h with rfl | h
    · exact .inr (by omega)
    · exact iA j h
    · exact .inr (by omega)
    · exact iB j h

/-- What the inner call left: dead allocations, and the nodes of its result. -/
theorem junk_mono {n n' : Nat} {ids ids' : List Nat} {J : List Allocation} (h : CallJunk n ids J) (e : n = n')
    (hs : ∀ k ∈ ids, k ∈ ids') : CallJunk n' ids' J := e ▸ h.mono hs
end MiniRust.VGTest.AV0060
