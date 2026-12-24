import AV0002.Rounds
import AV0002.Exit

/-! AV-0002: the whole run (`bf_run`), by induction over the edges, the rows and the rounds. -/

namespace MiniRust.VGTest.AV0002
open MiniRust MiniRust.Library
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev INF : Int := 9223372036854775807

/-- One edge `(v, w)` out of `u`. -/
def relax (u : Nat) (D : List Int) (e : Nat × Int) : List Int :=
  if D[u]! ≠ INF ∧ D[u]! + e.2 < D[e.1]! then D.set e.1 (D[u]! + e.2) else D

theorem relax_length (u : Nat) (D : List Int) (e : Nat × Int) : (relax u D e).length = D.length := by unfold relax; split <;> simp
theorem foldl_relax_length (u : Nat) : ∀ (es : List (Nat × Int)) (D : List Int), (es.foldl (relax u) D).length = D.length
  | [], _ => rfl
  | e :: es, D => by rw [List.foldl_cons, foldl_relax_length u es, relax_length]

/-- `dist[u] + w` fits `i64` at every entry of the row. -/
def Fits (u : Nat) (Ds : List Int) (es : List (Nat × Int)) : Prop := ∀ (a : List (Nat × Int)) (e : Nat × Int) (b : List (Nat × Int)), es = a ++ e :: b → (a.foldl (relax u) Ds)[u]! ≠ INF →
  -9223372036854775808 ≤ (a.foldl (relax u) Ds)[u]! + e.2 ∧ (a.foldl (relax u) Ds)[u]! + e.2 < 9223372036854775808

theorem Fits.tail {u : Nat} {Ds : List Int} {e : Nat × Int} {es : List (Nat × Int)} (h : Fits u Ds (e :: es)) : Fits u (relax u Ds e) es :=
  fun a x b he => h (e :: a) x b (by rw [he]; rfl)

theorem I64_set {Ds : List Int} {v : Nat} {x : Int} (h : ∀ y ∈ Ds, I64 y) (hx : I64 x) : ∀ y ∈ Ds.set v x, I64 y := fun y hy => by
  rcases List.mem_or_eq_of_mem_set hy with h' | rfl
  · exact h y h'
  · exact hx

theorem row_loop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i48 ∧ i48 < i54)
    (a12 : LocalAddr x12 1 0) (a59 : LocalAddr x59 8 8) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a5 : LocalAddr x5 8 24) (a48 : LocalAddr x48 8 8) (a54 : LocalAddr x54 8 16) (hw : ∀ e ∈ es, -100000 ≤ e.2 ∧ e.2 ≤ 100000) :
    ∀ (m j : Nat) (P : List Allocation) (acc : List Access) (c : Nat) (Ds : List Int), j + m = es.length →
    RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 12) x59 8 8 → RetSlot P (k + 14) x75 16 8 → RetSlot P (k + 15) x85 16 8 → RetSlot P (k + 24) x140 8 8 → RetSlot P (k + 25) x141 8 8 →
    P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩ →
    P[i48]? = some ⟨u64Bytes u, x48, 8, .Stack, true, ()⟩ →
    P[i54]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ →
    VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp) → VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp) →
    (∀ x ∈ Ds, I64 x) → u < Ds.length → (∀ e ∈ es, e.1 < Ds.length) → Fits u Ds (es.drop j) →
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
      P'[i54]? = some ⟨(ptrBytes kr (ar + 16 * es.length) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data ((es.drop j).foldl (relax u) Ds) ++ sp) ∧ ∀ x ∈ (es.drop j).foldl (relax u) Ds, I64 x)
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro j P acc c Ds hm h12 h59 h75 h85 h140 h141 h5 h48 h54 hD hR hI hu hv hf
    obtain rfl : j = es.length := by omega
    rw [List.drop_length]
    exact Reaches.here ⟨P, acc, c, rfl, Ext.refl _ _ _, h54, hD, hI⟩
  | succ m ih =>
    intro j P acc c Ds hm h12 h59 h75 h85 h140 h141 h5 h48 h54 hD hR hI hu hv hf
    have hj : j < es.length := by omega
    have hvj := hv _ (List.getElem_mem hj)
    have hwj := hw _ (List.getElem_mem hj)
    rw [List.drop_eq_getElem_cons hj] at hf
    rw [List.drop_eq_getElem_cons hj, List.foldl_cons]
    have gU : Ds[u]! = Ds[u] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    have gV : Ds[es[j].1]! = Ds[es[j].1] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvj]
    have hf0 := hf [] es[j] _ rfl
    simp only [List.foldl_nil] at hf0
    have hft := hf.tail
    have hlr := relax_length u Ds es[j]
    refine Reaches.post_var fun J hJ => ?_
    -- from the state after the entry, by induction
    have go : ∀ m', (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩), (⟨42⟩, ⟨x42, some (⟨i42⟩, ())⟩), (⟨43⟩, ⟨x43, some (⟨i43⟩, ())⟩), (⟨45⟩, ⟨x45, some (⟨i45⟩, ())⟩), (⟨48⟩, ⟨x48, some (⟨i48⟩, ())⟩), (⟨49⟩, ⟨x49, some (⟨i49⟩, ())⟩), (⟨51⟩, ⟨x51, some (⟨i51⟩, ())⟩), (⟨54⟩, ⟨x54, some (⟨i54⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨23⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
        Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧
        P'[i54]? = some ⟨(ptrBytes kr (ar + 16 * ((j : Int) + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x54, 8, .Stack, true, ()⟩ ∧
        VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (relax u Ds es[j]) ++ sp)) → (∀ x ∈ relax u Ds es[j], I64 x) → Reaches o J (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m' := by
      rintro m' ⟨P', acc', c', rfl, hE, h54', hD'⟩ hI'
      refine Reaches.mono (ih (j + 1) P' acc' c' (relax u Ds es[j]) (by omega) (hE.slot h12 (fun h => h)) (hE.slot h59 (fun h => h)) (hE.slot h75 (fun h => h)) (hE.slot h85 (fun h => h)) (hE.slot h140 (fun h => h)) (hE.slot h141 (fun h => h))
        ?_ (hE.get h48 (by (try dsimp only); omega) (fun h => h)) (by rw [Nat.cast_add, Nat.cast_one]; exact h54') hD' ?_ hI' (by rw [hlr]; exact hu) (by rw [hlr]; exact hv) hft) ?_ (fun _ _ h => h)
      · rw [hlr]; exact hE.get h5 (by (try dsimp only); omega) (fun h => h)
      · refine hE.buf hR fun i a e => ?_
        cases e
        exact ⟨by (try dsimp only); omega, fun h => h⟩
      · rintro m'' ⟨P'', acc'', c'', rfl, hE', h1, h2⟩
        exact hJ _ ⟨P'', acc'', c'', rfl, hE.trans hE' (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h)
          (fun _ _ h => h), h1, h2⟩
    by_cases hinf : Ds[u] = 9223372036854775807
    · have er : relax u Ds es[j] = Ds := by unfold relax; rw [gU]; simp [hinf]
      rw [er] at go
      refine Reaches.bind (row_inf o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54
        kd ad cap Ds sp u kr ar rcap es rsp j hord h12 h59 h75 h85 h140 h141 a12 a59 a75 a85 a140 a141 a5 a48 a54 h5 h48 h54 hD hR hj hI hu hvj hwj hinf) fun m' h => ?_
      obtain ⟨P', acc', c', rfl, h⟩ := h
      exact go _ ⟨P', acc', c', rfl, h⟩ hI
    · have hadd := hf0 (by rw [gU]; exact hinf)
      rw [gU] at hadd
      by_cases hlt : Ds[u] + es[j].2 < Ds[es[j].1]
      · have er : relax u Ds es[j] = Ds.set es[j].1 (Ds[u] + es[j].2) := by unfold relax; rw [gU, gV]; simp [hinf, hlt]
        rw [er] at go
        refine Reaches.bind (row_relax o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54
          kd ad cap Ds sp u kr ar rcap es rsp j hord h12 h59 h75 h85 h140 h141 a12 a59 a75 a85 a140 a141 a5 a48 a54 h5 h48 h54 hD hR hj hI hu hvj hwj hinf hadd hlt) fun m' h => ?_
        obtain ⟨P', acc', c', rfl, h⟩ := h
        exact go _ ⟨P', acc', c', rfl, h⟩ (I64_set hI (by simp only [I64_iff]; omega))
      · have er : relax u Ds es[j] = Ds := by unfold relax; rw [gU, gV]; simp [hlt]
        rw [er] at go
        refine Reaches.bind (row_keep o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54
          kd ad cap Ds sp u kr ar rcap es rsp j hord h12 h59 h75 h85 h140 h141 a12 a59 a75 a85 a140 a141 a5 a48 a54 h5 h48 h54 hD hR hj hI hu hvj hwj hinf hadd (by omega)) fun m' h => ?_
        obtain ⟨P', acc', c', rfl, h⟩ := h
        exact go _ ⟨P', acc', c', rfl, h⟩ hI
/-- A row as the program holds it: capacity, buffer, edges, spare bytes. -/
structure Row where
  cap : Nat
  q : Option (Nat × Int)
  es : List (Nat × Int)
  sp : Bytes

/-- Its `Vec` header. -/
def Row.hdr (r : Row) : Bytes := vecHdr r.cap (vecPtr 8 r.q) r.es.length

theorem Row.hdr_length (r : Row) : r.hdr.length = 24 := by rw [Row.hdr, vecHdr_length, vecPtr_length]

theorem hdrs_length (rows : List Row) : (rows.flatMap Row.hdr).length = 24 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons, List.length_append, ih, Row.hdr_length, List.length_cons]; omega

/-- **The graph in memory**: the slice of row headers in allocation `ka`, the rows' buffers; every id below `k`. -/
structure Adj (k : Nat) (P : List Allocation) (ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row) : Prop where
  lt : ka < k
  get : P[ka]? = some ⟨(rows.flatMap Row.hdr).toArray, aa, 8, kk, true, ()⟩
  addr : LocalAddr aa 8 (24 * rows.length)
  buf : ∀ r ∈ rows, VecBuf 16 8 P r.cap r.q (rowData r.es ++ r.sp)
  cap : ∀ r ∈ rows, r.es.length ≤ r.cap
  ids : ∀ r ∈ rows, ∀ i a, r.q = some (i, a) → i < k

theorem Adj.ext {k : Nat} {P P' : List Allocation} {ka : Nat} {aa : Int} {kk : AllocationKind} {rows : List Row} {S N K : Nat → Prop} (h : Adj k P ka aa kk rows)
    (hE : Ext S N K P P') (hS : ∀ i, i < k → ¬ S i ∧ ¬ K i) : Adj k P' ka aa kk rows :=
  ⟨h.lt, hE.get h.get (hS _ h.lt).1 (hS _ h.lt).2, h.addr, fun r hr => hE.buf (h.buf r hr) fun i a e => hS i (h.ids r hr i a e), h.cap, h.ids⟩

theorem Adj.split {k : Nat} {P : List Allocation} {ka : Nat} {aa : Int} {kk : AllocationKind} {rows : List Row} (h : Adj k P ka aa kk rows) {u : Nat} (hu : u < rows.length) :
    ∃ dl dr : Bytes, P[ka]? = some ⟨(dl ++ rows[u].hdr ++ dr).toArray, aa, 8, kk, true, ()⟩ ∧ dl.length = 24 * u ∧ 24 * u + 24 + dr.length = 24 * rows.length := by
  have e : rows = rows.take u ++ rows[u] :: rows.drop (u + 1) := by simp
  refine ⟨(rows.take u).flatMap Row.hdr, (rows.drop (u + 1)).flatMap Row.hdr, ?_, ?_, ?_⟩
  · rw [h.get]
    conv => lhs; rw [e]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · rw [hdrs_length, List.length_take, Nat.min_eq_left (by omega)]
  · rw [hdrs_length, List.length_drop]; omega

theorem relaxRow_I64 {u : Nat} : ∀ {es : List (Nat × Int)} {Ds : List Int}, (∀ x ∈ Ds, I64 x) → Fits u Ds es → ∀ x ∈ es.foldl (relax u) Ds, I64 x
  | [], _, h, _ => h
  | e :: es, Ds, h, hf => by
    rw [List.foldl_cons]
    refine relaxRow_I64 ?_ hf.tail
    unfold relax
    split
    · next hc =>
      have := hf [] e es rfl hc.1
      exact I64_set h (by simp only [I64_iff]; simp only [List.foldl_nil] at this; omega)
    · exact h

theorem h48of {P : List Allocation} {i u : Nat} {x : Int} (h : P[i]? = some ⟨u64Bytes u, x, 8, .Stack, true, ()⟩) : RetSlot P i x 8 8 := by
  unfold RetSlot; rw [h]; rfl

/-- The edges of row `u`. -/
def rowE (rows : List Row) (u : Nat) : List (Nat × Int) := ((rows[u]?).map Row.es).getD []

theorem rowE_eq {rows : List Row} {u : Nat} (h : u < rows.length) : rowE rows u = rows[u].es := by
  simp [rowE, List.getElem?_eq_getElem h]

/-- The distances after the rows before `u`. -/
def passTo (rows : List Row) (D : List Int) (u : Nat) : List Int := (List.range u).foldl (fun D u => (rowE rows u).foldl (relax u) D) D

theorem passTo_succ (rows : List Row) (D : List Int) (u : Nat) : passTo rows D (u + 1) = (rowE rows u).foldl (relax u) (passTo rows D u) := by
  simp [passTo, List.range_succ]

theorem passTo_length (rows : List Row) (D : List Int) : ∀ u, (passTo rows D u).length = D.length
  | 0 => rfl
  | u + 1 => by rw [passTo_succ, foldl_relax_length, passTo_length rows D u]

/-- The additions of a pass over the rows fit `i64`. -/
def PassFits (rows : List Row) (D : List Int) : Prop := ∀ u, u < rows.length → Fits u (passTo rows D u) (rowE rows u)

theorem passTo_I64 {rows : List Row} {D : List Int} (h : ∀ x ∈ D, I64 x) (hf : PassFits rows D) : ∀ u, u ≤ rows.length → ∀ x ∈ passTo rows D u, I64 x
  | 0, _ => h
  | u + 1, hu => by rw [passTo_succ]; exact relaxRow_I64 (passTo_I64 h hf u (by omega)) (hf u (by omega))

/-- The distances after `t` rounds. -/
def roundsOf (rows : List Row) (D : List Int) : Nat → List Int
  | 0 => D
  | t + 1 => passTo rows (roundsOf rows D t) rows.length

theorem roundsOf_length (rows : List Row) (D : List Int) : ∀ t, (roundsOf rows D t).length = D.length
  | 0 => rfl
  | t + 1 => by rw [roundsOf, passTo_length, roundsOf_length rows D t]

/-- The edges' targets and weights are in range. -/
def RowsOk (rows : List Row) : Prop := ∀ u, u < rows.length → ∀ e ∈ rowE rows u, e.1 < rows.length ∧ -100000 ≤ e.2 ∧ e.2 ≤ 100000

/-- One row. -/
theorem row_step (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n u ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row)
    (P : List Allocation) (acc : List Access) (c : Nat) (Ds : List Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i41) (hn : 24 * n ≤ 9223372036854775807)
    (a12 : LocalAddr x12 1 0) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a59 : LocalAddr x59 8 8) (a60 : LocalAddr x60 1 0) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a1 : LocalAddr x1 8 16) (a5 : LocalAddr x5 8 24) (a41 : LocalAddr x41 8 16) (h12 : RetSlot P (k + 3) x12 0 1) (h46 : RetSlot P (k + 8) x46 8 8) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h59 : RetSlot P (k + 12) x59 8 8) (h60 : RetSlot P (k + 13) x60 0 1) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩)
    (h41 : P[i41]? = some ⟨u64Bytes u ++ u64Bytes n, x41, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hA : Adj k P ka aa kk rows) (hr : rows.length = n) (hu : u < rows.length)
    (hI : ∀ x ∈ Ds, I64 x) (hl : Ds.length = n) (hv : ∀ e ∈ rows[u].es, e.1 < n) (hw : ∀ e ∈ rows[u].es, -100000 ≤ e.2 ∧ e.2 ≤ 100000)
    (hf : Fits u Ds rows[u].es) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i41 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i41]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (rows[u].es.foldl (relax u) Ds) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  obtain ⟨o1, o2, o3⟩ := hord
  have hkd := hD.lt_length _ _ rfl
  have hkA := hA.lt
  obtain ⟨dl, dr, hG, hdl, hdr⟩ := hA.split hu
  have hBr := hA.buf _ (List.getElem_mem hu)
  have hCr := hA.cap _ (List.getElem_mem hu)
  have hQr := hA.ids _ (List.getElem_mem hu)
  rw [hr] at hdr
  have haa := hA.addr
  rw [hr] at haa
  -- the row's locals die: what is left of `Ext`
  have hK : ∀ (P1 P2 P3 : List Allocation) (i42 i43 i45 i48 i49 i51 i54 : Nat), (k + 28 < i42 ∧ i42 < i43 ∧ i43 < i45 ∧ i45 < i48 ∧ i48 < i49 ∧ i49 < i51 ∧ i51 < i54 ∧ P.length ≤ i42) →
      Ext (fun i => i = i41 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) No P P1 →
      Ext (fun i => i = i54 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P1 P2 →
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) No (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) P2 P3 → Ext (fun i => i = i41 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P3 := by
    intro P1 P2 P3 i42 i43 i45 i48 i49 i51 i54 ho e1 e2 e3
    have e12 : Ext (fun i => i = i41 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i42 ∨ i = i43 ∨ i = i45 ∨ i = i48 ∨ i = i49 ∨ i = i51 ∨ i = i54) No P P2 :=
      e1.trans e2 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h.elim)
    refine e12.trans e3 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i hi => ⟨fun h => h.elim, fun h => ?_⟩) (fun i _ _ h hk => hk h) (fun _ _ h => h)
    (try beta_reduce at h)
    rcases h with h | h
    · exact h
    · omega
  generalize hrow : rows[u] = rw at *
  obtain ⟨rcap, q, es, rsp⟩ := rw
  simp only [Row.hdr] at hG hBr hCr hQr hv hw hf ⊢
  have hnn : (n : Int) = Ds.length := by rw [hl]
  rcases q with _ | ⟨kr, ar⟩
  · obtain rfl : es = [] := List.length_eq_zero_iff.mp (by have := hBr.1; omega)
    refine Reaches.bind (row_in_none o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 u n ka aa kk dl dr rcap 0 (rowData [] ++ rsp) ⟨by omega, hkA⟩ (by omega) hn
      h46 h52 h53 h60 a1 a46 a52 a53 a60 a41 h1 h41 hG hdl hdr haa hBr hCr) fun m' h => ?_
    obtain ⟨P1, acc1, c1, i42, i43, i45, i48, i49, i51, i54, x42, x43, x45, x48, x49, x51, x54, rfl, ho, ⟨a42, a43, a45, a48, a49, a51, a54⟩, ⟨g42, g43, g45, g49, g51⟩, g48, g54, g41, hE⟩ := h
    refine Reaches.bind (row_done o prog gp fp vp ns hb hp cf callers nb ub r raddr out P1 acc1 c1 k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 none (by omega) (hE.slot h12 fun h => h) (hE.slot h59 fun h => h) g42 g43 g45 (h48of g48) g49 g51
      a12 a59 a54 g54 ⟨by decide, by decide⟩) fun m'' h => ?_
    obtain ⟨P3, acc3, c3, rfl, hE3⟩ := h
    have hT := hK P1 P1 P3 i42 i43 i45 i48 i49 i51 i54 ho hE (Ext.refl _ _ _) hE3
    refine Reaches.here (hJ _ ⟨P3, acc3, c3, rfl, hT, ?_, ?_⟩)
    · exact hE3.get g41 (by (try beta_reduce); omega) (by (try beta_reduce); have := (List.getElem?_eq_some_iff.mp h41).1; omega)
    · have := hE.buf hD (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩)
      exact hE3.buf this (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩)
  · have hkr := hQr kr ar rfl
    refine Reaches.bind (row_in_some o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 u n ka aa kk dl dr rcap es.length (rowData es ++ rsp) kr ar hkr ⟨by omega, hkA⟩ (by omega) hn
      h46 h52 h53 h60 a1 a46 a52 a53 a60 a41 h1 h41 hG hdl hdr haa hBr hCr) fun m' h => ?_
    obtain ⟨P1, acc1, c1, i42, i43, i45, i48, i49, i51, i54, x42, x43, x45, x48, x49, x51, x54, rfl, ho, ⟨a42, a43, a45, a48, a49, a51, a54⟩, ⟨g42, g43, g45, g49, g51⟩, g48, g54, g41, hE⟩ := h
    have hE' := hE
    refine Reaches.bind (row_loop o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 kd ad cap sp u kr ar rcap es rsp ⟨hkr, o1, o2, by omega, by omega⟩
      a12 a59 a75 a85 a140 a141 a5 a48 a54 hw es.length 0 P1 acc1 c1 Ds (by omega) (hE.slot h12 fun h => h) (hE.slot h59 fun h => h) (hE.slot h75 fun h => h) (hE.slot h85 fun h => h) (hE.slot h140 fun h => h) (hE.slot h141 fun h => h)
      (by rw [← hnn]; exact hE.get h5 (by (try beta_reduce); omega) (fun h => h)) g48 (by rw [g54]; simp [vecPtr])
      (hE.buf hD fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩) (hE.buf hBr fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩)
      hI (by omega) (fun e he => by rw [hl]; exact hv e he) (by simpa using hf)) fun m' h => ?_
    obtain ⟨P2, acc2, c2, rfl, hE2, g54', hD2, -⟩ := h
    have hq := hBr.2.2.2.1
    have hBl := hBr.length
    have hrl := rowData_length es
    simp only [List.length_append] at hBl
    refine Reaches.bind (row_done o prog gp fp vp ns hb hp cf callers nb ub r raddr out P2 acc2 c2 k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 i42 i43 i45 i48 i49 i51 i54 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 x42 x43 x45 x48 x49 x51 x54 (some (kr, ar + 16 * es.length)) (by omega) (hE2.slot (hE.slot h12 fun h => h) fun h => h)
      (hE2.slot (hE.slot h59 fun h => h) fun h => h) (hE2.slot g42 fun h => h) (hE2.slot g43 fun h => h) (hE2.slot g45 fun h => h) (hE2.slot (h48of g48) fun h => h)
      (hE2.slot g49 fun h => h) (hE2.slot g51 fun h => h) a12 a59 a54 g54' (by
        obtain ⟨q1, q2, q3⟩ := hq
        simp only [vecAddr]
        simp only [List.length_append] at q3
        omega)) fun m'' h => ?_
    obtain ⟨P3, acc3, c3, rfl, hE3⟩ := h
    have hT := hK P1 P2 P3 i42 i43 i45 i48 i49 i51 i54 ho hE hE2 hE3
    have h41l := (List.getElem?_eq_some_iff.mp h41).1
    refine Reaches.here (hJ _ ⟨P3, acc3, c3, rfl, hT, ?_, ?_⟩)
    · exact hE3.get (hE2.get g41 (by (try beta_reduce); omega) fun h => h) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
    · simp only [List.drop_zero] at hD2
      exact hE3.buf hD2 (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩)
/-- The rows of one pass. -/
theorem rows_loop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row) (D : List Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i41) (hn : 24 * n ≤ 9223372036854775807) (a12 : LocalAddr x12 1 0) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a59 : LocalAddr x59 8 8) (a60 : LocalAddr x60 1 0) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a1 : LocalAddr x1 8 16) (a5 : LocalAddr x5 8 24) (a41 : LocalAddr x41 8 16) (hr : rows.length = n) (hok : RowsOk rows)
    (hI : ∀ x ∈ D, I64 x) (hl : D.length = n) (hf : PassFits rows D) :
    ∀ (m u : Nat) (P : List Allocation) (acc : List Access) (c : Nat), u + m = n → RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 8) x46 8 8 → RetSlot P (k + 10) x52 8 8 → RetSlot P (k + 11) x53 1 1 → RetSlot P (k + 12) x59 8 8 → RetSlot P (k + 13) x60 0 1 → RetSlot P (k + 14) x75 16 8 → RetSlot P (k + 15) x85 16 8 → RetSlot P (k + 24) x140 8 8 → RetSlot P (k + 25) x141 8 8 →
    P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩ → P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ →
    P[i41]? = some ⟨u64Bytes u ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ → VecBuf 8 8 P cap (some (kd, ad)) (i64Data (passTo rows D u) ++ sp) → Adj k P ka aa kk rows →
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i41 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i41]? = some ⟨u64Bytes n ++ u64Bytes n, x41, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (passTo rows D n) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩), (⟨31⟩, ⟨x31, some (⟨i31⟩, ())⟩), (⟨32⟩, ⟨x32, some (⟨i32⟩, ())⟩), (⟨34⟩, ⟨x34, some (⟨i34⟩, ())⟩), (⟨37⟩, ⟨x37, some (⟨i37⟩, ())⟩), (⟨38⟩, ⟨x38, some (⟨i38⟩, ())⟩), (⟨41⟩, ⟨x41, some (⟨i41⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨17⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro u P acc c hm h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h5 h41 hD hA
    obtain rfl : u = n := by omega
    exact Reaches.here ⟨P, acc, c, rfl, Ext.refl _ _ _, h41, hD⟩
  | succ m ih =>
    intro u P acc c hm h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h5 h41 hD hA
    have hu : u < rows.length := by omega
    have hkd := hD.lt_length _ _ rfl
    have h41l := (List.getElem?_eq_some_iff.mp h41).1
    have hku := hok u hu
    have hfu := hf u hu
    rw [rowE_eq hu] at hku hfu
    refine Reaches.post_var fun J hJ => ?_
    refine Reaches.bind (row_step o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 kd ad cap sp n u ka aa kk rows P acc c (passTo rows D u) hord hn
      a12 a46 a52 a53 a59 a60 a75 a85 a140 a141 a1 a5 a41 h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h5 h41 hD hA hr hu (passTo_I64 hI hf u (by omega)) (by rw [passTo_length, hl])
      (fun e he => by rw [← hr]; exact (hku e he).1) (fun e he => (hku e he).2) hfu) fun m' h => ?_
    obtain ⟨P1, acc1, c1, rfl, hE, g41, hD1⟩ := h
    rw [← rowE_eq hu, ← passTo_succ] at hD1
    refine Reaches.mono (ih (u + 1) P1 acc1 c1 (by omega) (hE.slot h12 (fun h => h)) (hE.slot h46 (fun h => h)) (hE.slot h52 (fun h => h)) (hE.slot h53 (fun h => h)) (hE.slot h59 (fun h => h)) (hE.slot h60 (fun h => h)) (hE.slot h75 (fun h => h)) (hE.slot h85 (fun h => h)) (hE.slot h140 (fun h => h)) (hE.slot h141 (fun h => h))
      (hE.get h1 (by (try beta_reduce); omega) (fun h => h)) (hE.get h5 (by (try beta_reduce); omega) (fun h => h)) (by rw [Nat.cast_add, Nat.cast_one]; exact g41) hD1
      (hA.ext hE fun i hi => ⟨by (try beta_reduce); omega, (fun h => h)⟩)) ?_ (fun _ _ h => h)
    rintro m'' ⟨P2, acc2, c2, rfl, hE2, g, hD2⟩
    exact hJ _ ⟨P2, acc2, c2, rfl, hE.trans hE2 (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h), g, hD2⟩

/-- One round. -/
theorem round_step (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i26 i27 i30 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n t ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row) (D : List Int)
    (P : List Allocation) (acc : List Access) (c : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i30) (hn : 24 * n ≤ 9223372036854775807) (htn : t < n) (a35 : LocalAddr x35 8 8) (a36 : LocalAddr x36 1 0) (a12 : LocalAddr x12 1 0) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a59 : LocalAddr x59 8 8) (a60 : LocalAddr x60 1 0) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a1 : LocalAddr x1 8 16) (a3 : LocalAddr x3 8 8) (a5 : LocalAddr x5 8 24) (a30 : LocalAddr x30 8 16) (hr : rows.length = n) (hok : RowsOk rows)
    (hI : ∀ x ∈ D, I64 x) (hl : D.length = n) (hf : PassFits rows D) (h35 : RetSlot P (k + 6) x35 8 8) (h36 : RetSlot P (k + 7) x36 0 1) (h12 : RetSlot P (k + 3) x12 0 1) (h46 : RetSlot P (k + 8) x46 8 8) (h52 : RetSlot P (k + 10) x52 8 8) (h53 : RetSlot P (k + 11) x53 1 1) (h59 : RetSlot P (k + 12) x59 8 8) (h60 : RetSlot P (k + 13) x60 0 1) (h75 : RetSlot P (k + 14) x75 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h140 : RetSlot P (k + 24) x140 8 8) (h141 : RetSlot P (k + 25) x141 8 8)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩) (h3 : P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩)
    (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩)
    (h30 : P[i30]? = some ⟨u64Bytes t ++ u64Bytes n, x30, 8, .Stack, true, ()⟩) (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data D ++ sp)) (hA : Adj k P ka aa kk rows) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i30 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i30]? = some ⟨u64Bytes (t + 1) ++ u64Bytes n, x30, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (passTo rows D n) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  obtain ⟨o1, o2, o3⟩ := hord
  have h30l := (List.getElem?_eq_some_iff.mp h30).1
  refine Reaches.bind (round_in o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i26 i27 i30 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 t n (by omega) htn hn h35 h36 a35 a36 a3 a30 h3 h30) fun m' h => ?_
  obtain ⟨P1, acc1, c1, i31, i32, i34, i37, i38, i41, x31, x32, x34, x37, x38, x41, rfl, ho, a41, ⟨g31, g32, g34, g37, g38⟩, g41, g30, hE⟩ := h
  refine Reaches.bind (rows_loop o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 kd ad cap sp n ka aa kk rows D (by omega) hn a12 a46 a52 a53 a59 a60 a75 a85 a140 a141 a1 a5 a41 hr hok hI hl hf
    n 0 P1 acc1 c1 (by omega) (hE.slot h12 (fun h => h)) (hE.slot h46 (fun h => h)) (hE.slot h52 (fun h => h)) (hE.slot h53 (fun h => h)) (hE.slot h59 (fun h => h)) (hE.slot h60 (fun h => h)) (hE.slot h75 (fun h => h)) (hE.slot h85 (fun h => h)) (hE.slot h140 (fun h => h)) (hE.slot h141 (fun h => h)) (hE.get h1 (by (try beta_reduce); omega) (fun h => h)) (hE.get h5 (by (try beta_reduce); omega) (fun h => h)) g41
    (hE.buf hD fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, (fun h => h)⟩) (hA.ext hE fun i hi => ⟨by (try beta_reduce); omega, (fun h => h)⟩)) fun m' h => ?_
  obtain ⟨P2, acc2, c2, rfl, hE2, g41', hD2⟩ := h
  refine Reaches.bind (rows_done o prog gp fp vp ns hb hp cf callers nb ub r raddr out P2 acc2 c2 k i5 i26 i27 i30 i31 i32 i34 i37 i38 i41 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 x31 x32 x34 x37 x38 x41 n n (by omega) (Nat.le_refl _) (by omega)
    (hE2.slot (hE.slot h12 (fun h => h)) (fun h => h)) (hE2.slot (hE.slot h46 (fun h => h)) (fun h => h)) (hE2.slot g31 (fun h => h)) (hE2.slot g32 (fun h => h)) (hE2.slot g34 (fun h => h)) (hE2.slot g37 (fun h => h)) (hE2.slot g38 (fun h => h)) a12 a46 a41 g41') fun m' h => ?_
  obtain ⟨P3, acc3, c3, rfl, hE3⟩ := h
  have e12 : Ext (fun i => i = i30 ∨ i = i41 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i31 ∨ i = i32 ∨ i = i34 ∨ i = i37 ∨ i = i38 ∨ i = i41) No P P2 :=
    hE.trans hE2 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h.elim)
  have e13 : Ext (fun i => i = i30 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P3 := by
    refine e12.trans hE3 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i hi => ⟨fun h => h.elim, fun h => ?_⟩) (fun i _ _ h hk => hk h) (fun _ _ h => h)
    (try beta_reduce at h)
    rcases h with h | h
    · exact h
    · omega
  refine Reaches.here (hJ _ ⟨P3, acc3, c3, rfl, e13, ?_, ?_⟩)
  · exact hE3.get (hE2.get g30 (by (try beta_reduce); omega) (fun h => h)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
  · exact hE3.buf hD2 fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩

/-- The rounds. -/
theorem rounds_loop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i26 i27 i30 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row) (D : List Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i30) (hn : 24 * n ≤ 9223372036854775807) (a35 : LocalAddr x35 8 8) (a36 : LocalAddr x36 1 0) (a12 : LocalAddr x12 1 0) (a46 : LocalAddr x46 8 8) (a52 : LocalAddr x52 8 8) (a53 : LocalAddr x53 1 1) (a59 : LocalAddr x59 8 8) (a60 : LocalAddr x60 1 0) (a75 : LocalAddr x75 8 16) (a85 : LocalAddr x85 8 16) (a140 : LocalAddr x140 8 8) (a141 : LocalAddr x141 8 8) (a1 : LocalAddr x1 8 16) (a3 : LocalAddr x3 8 8) (a5 : LocalAddr x5 8 24) (a30 : LocalAddr x30 8 16) (hr : rows.length = n) (hok : RowsOk rows)
    (hl : D.length = n) (hf : ∀ t, t + 1 < n → PassFits rows (roundsOf rows D t)) (hI : ∀ t, t < n → ∀ x ∈ roundsOf rows D t, I64 x) :
    ∀ (m t : Nat) (P : List Allocation) (acc : List Access) (c : Nat), t + 1 + m = n → RetSlot P (k + 6) x35 8 8 → RetSlot P (k + 7) x36 0 1 → RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 8) x46 8 8 → RetSlot P (k + 10) x52 8 8 → RetSlot P (k + 11) x53 1 1 → RetSlot P (k + 12) x59 8 8 → RetSlot P (k + 13) x60 0 1 → RetSlot P (k + 14) x75 16 8 → RetSlot P (k + 15) x85 16 8 → RetSlot P (k + 24) x140 8 8 → RetSlot P (k + 25) x141 8 8 →
    P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩ → P[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩ → P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ →
    P[i30]? = some ⟨u64Bytes (t + 1 : Nat) ++ u64Bytes n, x30, 8, .Stack, true, ()⟩ → VecBuf 8 8 P cap (some (kd, ad)) (i64Data (roundsOf rows D t) ++ sp) → Adj k P ka aa kk rows →
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i30 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i30]? = some ⟨u64Bytes n ++ u64Bytes n, x30, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data (roundsOf rows D (n - 1)) ++ sp))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨26⟩, ⟨x26, some (⟨i26⟩, ())⟩), (⟨27⟩, ⟨x27, some (⟨i27⟩, ())⟩), (⟨30⟩, ⟨x30, some (⟨i30⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨12⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro t P acc c hm h35 h36 h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h3 h5 h30 hD hA
    obtain rfl : t = n - 1 := by omega
    rw [show n - 1 + 1 = n by omega] at h30
    exact Reaches.here ⟨P, acc, c, rfl, Ext.refl _ _ _, h30, hD⟩
  | succ m ih =>
    intro t P acc c hm h35 h36 h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h3 h5 h30 hD hA
    refine Reaches.post_var fun J hJ => ?_
    refine Reaches.bind (round_step o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i26 i27 i30 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 kd ad cap sp n (t + 1) ka aa kk rows (roundsOf rows D t) P acc c hord hn (by omega)
      a35 a36 a12 a46 a52 a53 a59 a60 a75 a85 a140 a141 a1 a3 a5 a30 hr hok (hI t (by omega)) (by rw [roundsOf_length, hl]) (hf t (by omega)) h35 h36 h12 h46 h52 h53 h59 h60 h75 h85 h140 h141 h1 h3 h5 h30 hD hA) fun m' h => ?_
    obtain ⟨P1, acc1, c1, rfl, hE, g30, hD1⟩ := h
    refine Reaches.mono (ih (t + 1) P1 acc1 c1 (by omega) (hE.slot h35 (fun h => h)) (hE.slot h36 (fun h => h)) (hE.slot h12 (fun h => h)) (hE.slot h46 (fun h => h)) (hE.slot h52 (fun h => h)) (hE.slot h53 (fun h => h)) (hE.slot h59 (fun h => h)) (hE.slot h60 (fun h => h)) (hE.slot h75 (fun h => h)) (hE.slot h85 (fun h => h)) (hE.slot h140 (fun h => h)) (hE.slot h141 (fun h => h))
      (hE.get h1 (by (try beta_reduce); omega) (fun h => h)) (hE.get h3 (by (try beta_reduce); omega) (fun h => h)) (hE.get h5 (by (try beta_reduce); omega) (fun h => h))
      (by rw [Nat.cast_add, Nat.cast_one]; exact g30) (by rw [roundsOf, hr]; exact hD1)
      (hA.ext hE fun i hi => ⟨by (try beta_reduce); omega, (fun h => h)⟩)) ?_ (fun _ _ h => h)
    rintro m'' ⟨P2, acc2, c2, rfl, hE2, g, hD2⟩
    exact hJ _ ⟨P2, acc2, c2, rfl, hE.trans hE2 (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h), g, hD2⟩

/-- The edge `e` out of `u` still relaxes. -/
def BadE (u : Nat) (D : List Int) (e : Nat × Int) : Prop := D[u]! ≠ INF ∧ D[u]! + e.2 < D[e.1]!

/-- The rest of a row in the final pass: no edge relaxes, or `None` is returned. -/
theorem row_loop_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 : Int)
    (kd : Nat) (ad : Int) (cap : Nat) (Ds : List Int) (sp : Bytes) (u : Nat) (kr : Nat) (ar : Int) (rcap : Nat) (es : List (Nat × Int)) (rsp : Bytes)
    (hord : kr < k ∧ k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93 ∧ i93 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106)
    (a0 : LocalAddr x0 8 24) (a12 : LocalAddr x12 1 0) (a111 : LocalAddr x111 8 8) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a5 : LocalAddr x5 8 24) (a100 : LocalAddr x100 8 8) (a106 : LocalAddr x106 8 16) (hw : ∀ e ∈ es, -100000 ≤ e.2 ∧ e.2 ≤ 100000)
    (hI : ∀ x ∈ Ds, I64 x) (hu : u < Ds.length) (hv : ∀ e ∈ es, e.1 < Ds.length)
    (hf : ∀ e ∈ es, Ds[u]! ≠ INF → -9223372036854775808 ≤ Ds[u]! + e.2 ∧ Ds[u]! + e.2 < 9223372036854775808) :
    ∀ (m j : Nat) (P : List Allocation) (acc : List Access) (c : Nat), j + m = es.length →
    RetSlot P k x0 24 8 → RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 20) x111 8 8 → RetSlot P (k + 22) x127 16 8 → RetSlot P (k + 15) x85 16 8 → RetSlot P (k + 26) x142 8 8 → RetSlot P (k + 27) x143 8 8 → RetSlot P i89 x89 0 1 → RetSlot P i90 x90 16 8 → RetSlot P i93 x93 16 8 → RetSlot P i94 x94 0 1 → RetSlot P i95 x95 16 8 → RetSlot P i97 x97 8 8 → RetSlot P i101 x101 16 8 → RetSlot P i103 x103 8 8 →
    P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) Ds.length).toArray, x5, 8, .Stack, true, ()⟩ →
    P[i100]? = some ⟨u64Bytes u, x100, 8, .Stack, true, ()⟩ → P[i106]? = some ⟨(ptrBytes kr (ar + 16 * j) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩ → VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp) → VecBuf 16 8 P rcap (some (kr, ar)) (rowData es ++ rsp) →
    Reaches o (fun m' => (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
        Ext (fun i => i = i106 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i106]? = some ⟨(ptrBytes kr (ar + 16 * es.length) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data Ds ++ sp) ∧ ∀ e ∈ es.drop j, ¬ BadE u Ds e) ∨
      (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ P'[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = k ∨ (k + 3 ≤ i ∧ i < k + 28)) No (fun i => i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93 ∨ i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) P P' ∧ ∃ e ∈ es.drop j, BadE u Ds e))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro j P acc c hm h0 h12 h111 h127 h85 h142 h143 h89 h90 h93 h94 h95 h97 h101 h103 h5 h100 h106 hD hR
    obtain rfl : j = es.length := by omega
    rw [List.drop_length]
    exact Reaches.here (.inl ⟨P, acc, c, rfl, Ext.refl _ _ _, h106, hD, by simp⟩)
  | succ m ih =>
    intro j P acc c hm h0 h12 h111 h127 h85 h142 h143 h89 h90 h93 h94 h95 h97 h101 h103 h5 h100 h106 hD hR
    have hj : j < es.length := by omega
    have hvj := hv _ (List.getElem_mem hj)
    have hwj := hw _ (List.getElem_mem hj)
    have hfj := hf _ (List.getElem_mem hj)
    rw [List.drop_eq_getElem_cons hj]
    have gU : Ds[u]! = Ds[u] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    have gV : Ds[es[j].1]! = Ds[es[j].1] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvj]
    have hEB : BadE u Ds es[j] ↔ Ds[u] ≠ 9223372036854775807 ∧ Ds[u] + es[j].2 < Ds[es[j].1] := by unfold BadE; rw [gU, gV]
    rw [gU] at hfj
    have hord' := hord
    obtain ⟨o1, o2, o3, o4, q90, q93, q94, q95, q97, q100, q101, q103, q106⟩ := hord
    refine Reaches.post_var fun J hJ => ?_
    -- from the state after the entry, by induction
    have go : ¬ BadE u Ds es[j] → ∀ m', (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩), (⟨94⟩, ⟨x94, some (⟨i94⟩, ())⟩), (⟨95⟩, ⟨x95, some (⟨i95⟩, ())⟩), (⟨97⟩, ⟨x97, some (⟨i97⟩, ())⟩), (⟨100⟩, ⟨x100, some (⟨i100⟩, ())⟩), (⟨101⟩, ⟨x101, some (⟨i101⟩, ())⟩), (⟨103⟩, ⟨x103, some (⟨i103⟩, ())⟩), (⟨106⟩, ⟨x106, some (⟨i106⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨47⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
        Ext (fun i => i = i106 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i106]? = some ⟨(ptrBytes kr (ar + 16 * ((j : Int) + 1)) ++ ptrBytes kr (ar + 16 * es.length)).toArray, x106, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data Ds ++ sp)) → Reaches o J (fun (_ : Outcome) (_ : Machine BasicMemory) => False) m' := by
      rintro hnb m' ⟨P', acc', c', rfl, hE, h106', hD'⟩
      refine Reaches.mono (ih (j + 1) P' acc' c' (by omega) (hE.slot h0 fun h => h) (hE.slot h12 fun h => h) (hE.slot h111 fun h => h) (hE.slot h127 fun h => h) (hE.slot h85 fun h => h) (hE.slot h142 fun h => h) (hE.slot h143 fun h => h) (hE.slot h89 fun h => h) (hE.slot h90 fun h => h) (hE.slot h93 fun h => h) (hE.slot h94 fun h => h) (hE.slot h95 fun h => h) (hE.slot h97 fun h => h) (hE.slot h101 fun h => h) (hE.slot h103 fun h => h)
        (hE.get h5 (by (try beta_reduce); omega) fun h => h) (hE.get h100 (by (try beta_reduce); omega) fun h => h) (by rw [Nat.cast_add, Nat.cast_one]; exact h106') hD'
        (hE.buf hR fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩)) ?_ (fun _ _ h => h)
      rintro m'' (⟨P'', acc'', c'', rfl, hE', h1, h2, h3⟩ | ⟨P'', acc'', c'', rfl, h1, hE', e, he, h3⟩)
      · refine hJ _ (.inl ⟨P'', acc'', c'', rfl, hE.trans hE' (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h), h1, h2, ?_⟩)
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hnb
        · exact h3 e he
      · refine hJ _ (.inr ⟨P'', acc'', c'', rfl, h1, hE.trans hE' (fun i _ h hk => by (try beta_reduce at h hk ⊢); omega) (fun i _ => ⟨fun h => .inr h, fun h => h.elim (fun h => h.elim) id⟩)
          (fun _ _ _ h _ => h) (fun _ _ h => h), e, List.mem_cons_of_mem _ he, h3⟩)
    by_cases hinf : Ds[u] = 9223372036854775807
    · refine Reaches.bind (row_inf_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106
        kd ad cap Ds sp u kr ar rcap es rsp j ⟨o1, o2, o3, by omega, by omega⟩ h12 h111 h127 h85 h142 h143 a12 a111 a127 a85 a142 a143 a5 a100 a106 h5 h100 h106 hD hR hj hI hu hvj hwj hinf) fun m' h => ?_
      obtain ⟨P', acc', c', rfl, h⟩ := h
      exact go (by rw [hEB]; exact fun h => h.1 hinf) _ ⟨P', acc', c', rfl, h⟩
    · have hadd := hfj hinf
      by_cases hlt : Ds[u] + es[j].2 < Ds[es[j].1]
      · refine Reaches.bind (row_bad o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd P acc c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106
          kd ad cap Ds sp u kr ar rcap es rsp j hord' h0 h12 h111 h127 h85 h142 h143 h89 h90 h93 h94 h95 h97 h101 h103 a0 a12 a111 a127 a85 a142 a143 a5 a100 a106 h5 h100 h106 hD hR hj hI hu hvj hwj hinf hadd hlt) fun m' h => ?_
        obtain ⟨P', acc', c', rfl, h1, h2⟩ := h
        exact Reaches.here (hJ _ (.inr ⟨P', acc', c', rfl, h1, h2, _, List.mem_cons_self, hEB.mpr ⟨hinf, hlt⟩⟩))
      · refine Reaches.bind (row_keep_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106
          kd ad cap Ds sp u kr ar rcap es rsp j ⟨o1, o2, o3, by omega, by omega⟩ h12 h111 h127 h85 h142 h143 a12 a111 a127 a85 a142 a143 a5 a100 a106 h5 h100 h106 hD hR hj hI hu hvj hwj hinf hadd (by omega)) fun m' h => ?_
        obtain ⟨P', acc', c', rfl, h⟩ := h
        exact go (by rw [hEB]; exact fun h => hlt h.2) _ ⟨P', acc', c', rfl, h⟩

/-- One row of the final pass. -/
theorem row_step_f (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (k i5 i89 i90 i93 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n u ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row)
    (P : List Allocation) (acc : List Access) (c : Nat) (Ds : List Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93) (hn : 24 * n ≤ 9223372036854775807)
    (a0 : LocalAddr x0 8 24) (a12 : LocalAddr x12 1 0) (a98 : LocalAddr x98 8 8) (a104 : LocalAddr x104 8 8) (a105 : LocalAddr x105 1 1) (a111 : LocalAddr x111 8 8) (a112 : LocalAddr x112 1 0) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a1 : LocalAddr x1 8 16) (a5 : LocalAddr x5 8 24) (a93 : LocalAddr x93 8 16) (h0 : RetSlot P k x0 24 8) (h12 : RetSlot P (k + 3) x12 0 1) (h98 : RetSlot P (k + 16) x98 8 8) (h104 : RetSlot P (k + 18) x104 8 8) (h105 : RetSlot P (k + 19) x105 1 1) (h111 : RetSlot P (k + 20) x111 8 8) (h112 : RetSlot P (k + 21) x112 0 1) (h127 : RetSlot P (k + 22) x127 16 8) (h85 : RetSlot P (k + 15) x85 16 8) (h142 : RetSlot P (k + 26) x142 8 8) (h143 : RetSlot P (k + 27) x143 8 8) (h89 : RetSlot P i89 x89 0 1) (h90 : RetSlot P i90 x90 16 8)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩) (h5 : P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩) (h93 : P[i93]? = some ⟨u64Bytes u ++ u64Bytes n, x93, 8, .Stack, true, ()⟩)
    (hD : VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp)) (hA : Adj k P ka aa kk rows) (hr : rows.length = n) (hu : u < rows.length)
    (hI : ∀ x ∈ Ds, I64 x) (hl : Ds.length = n) (hv : ∀ e ∈ rows[u].es, e.1 < n) (hw : ∀ e ∈ rows[u].es, -100000 ≤ e.2 ∧ e.2 ≤ 100000)
    (hf : ∀ e ∈ rows[u].es, Ds[u]! ≠ INF → -9223372036854775808 ≤ Ds[u]! + e.2 ∧ Ds[u]! + e.2 < 9223372036854775808) :
    Reaches o (fun m' => (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
        Ext (fun i => i = i93 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i93]? = some ⟨u64Bytes (u + 1) ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data Ds ++ sp) ∧ ∀ e ∈ rows[u].es, ¬ BadE u Ds e) ∨
      (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ P'[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = k ∨ (k + 3 ≤ i ∧ i < k + 28)) No (fun i => i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93) P P' ∧ ∃ e ∈ rows[u].es, BadE u Ds e))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  obtain ⟨o1, o2, o3, o4, o5⟩ := hord
  have hkd := hD.lt_length _ _ rfl
  have hkA := hA.lt
  obtain ⟨dl, dr, hG, hdl, hdr⟩ := hA.split hu
  have hBr := hA.buf _ (List.getElem_mem hu)
  have hCr := hA.cap _ (List.getElem_mem hu)
  have hQr := hA.ids _ (List.getElem_mem hu)
  rw [hr] at hdr
  have haa := hA.addr
  rw [hr] at haa
  have h93s : RetSlot P i93 x93 16 8 := by unfold RetSlot; rw [h93]; rfl
  have h93l := (List.getElem?_eq_some_iff.mp h93).1
  -- the row's locals die: what is left of `Ext`
  have hK : ∀ (P1 P2 P3 : List Allocation) (i94 i95 i97 i100 i101 i103 i106 : Nat), (k + 28 < i94 ∧ i94 < i95 ∧ i95 < i97 ∧ i97 < i100 ∧ i100 < i101 ∧ i101 < i103 ∧ i103 < i106 ∧ P.length ≤ i94) →
      Ext (fun i => i = i93 ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) No P P1 →
      Ext (fun i => i = i106 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P1 P2 →
      Ext (fun i => k + 3 ≤ i ∧ i < k + 28) No (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) P2 P3 → Ext (fun i => i = i93 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P3 := by
    intro P1 P2 P3 i94 i95 i97 i100 i101 i103 i106 ho e1 e2 e3
    have e12 : Ext (fun i => i = i93 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) (fun i => i = i94 ∨ i = i95 ∨ i = i97 ∨ i = i100 ∨ i = i101 ∨ i = i103 ∨ i = i106) No P P2 :=
      e1.trans e2 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h.elim)
    refine e12.trans e3 (fun i hi h _ => by (try beta_reduce at h ⊢); omega) (fun i hi => ⟨fun h => h.elim, fun h => ?_⟩) (fun i _ _ h hk => hk h) (fun _ _ h => h)
    (try beta_reduce at h)
    rcases h with h | h
    · exact h
    · omega
  generalize hrow : rows[u] = rw at *
  obtain ⟨rcap, q, es, rsp⟩ := rw
  simp only [Row.hdr] at hG hBr hCr hQr hv hw hf ⊢
  have hnn : (n : Int) = Ds.length := by rw [hl]
  rcases q with _ | ⟨kr, ar⟩
  · obtain rfl : es = [] := List.length_eq_zero_iff.mp (by have := hBr.1; omega)
    refine Reaches.bind (row_in_none_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i89 i90 i93 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 u n ka aa kk dl dr rcap 0 (rowData [] ++ rsp) ⟨by omega, hkA⟩ (by omega) hn
      h98 h104 h105 h112 a1 a98 a104 a105 a112 a93 h1 h93 hG hdl hdr haa hBr hCr) fun m' h => ?_
    obtain ⟨P1, acc1, c1, i94, i95, i97, i100, i101, i103, i106, x94, x95, x97, x100, x101, x103, x106, rfl, ho, ⟨a94, a95, a97, a100, a101, a103, a106⟩, ⟨g94, g95, g97, g101, g103⟩, g100, g106, g93, hE⟩ := h
    refine Reaches.bind (row_done_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P1 acc1 c1 k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 none (by omega) (hE.slot h12 fun h => h) (hE.slot h111 fun h => h) g94 g95 g97 (h48of g100) g101 g103
      a12 a111 a106 g106 ⟨by decide, by decide⟩) fun m'' h => ?_
    obtain ⟨P3, acc3, c3, rfl, hE3⟩ := h
    have hT := hK P1 P1 P3 i94 i95 i97 i100 i101 i103 i106 ho hE (Ext.refl _ _ _) hE3
    refine Reaches.here (hJ _ (.inl ⟨P3, acc3, c3, rfl, hT, ?_, ?_, by simp⟩))
    · exact hE3.get g93 (by (try beta_reduce); omega) (by (try beta_reduce); omega)
    · have := hE.buf hD (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩)
      exact hE3.buf this (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩)
  · have hkr := hQr kr ar rfl
    refine Reaches.bind (row_in_some_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i89 i90 i93 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 u n ka aa kk dl dr rcap es.length (rowData es ++ rsp) kr ar hkr ⟨by omega, hkA⟩ (by omega) hn
      h98 h104 h105 h112 a1 a98 a104 a105 a112 a93 h1 h93 hG hdl hdr haa hBr hCr) fun m' h => ?_
    obtain ⟨P1, acc1, c1, i94, i95, i97, i100, i101, i103, i106, x94, x95, x97, x100, x101, x103, x106, rfl, ho, ⟨a94, a95, a97, a100, a101, a103, a106⟩, ⟨g94, g95, g97, g101, g103⟩, g100, g106, g93, hE⟩ := h
    refine Reaches.bind (row_loop_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 kd ad cap Ds sp u kr ar rcap es rsp ⟨hkr, o1, o2, o3, o4, o5, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      a0 a12 a111 a127 a85 a142 a143 a5 a100 a106 hw hI (by omega) (fun e he => by rw [hl]; exact hv e he) hf es.length 0 P1 acc1 c1 (by omega)
      (hE.slot h0 fun h => h) (hE.slot h12 fun h => h) (hE.slot h111 fun h => h) (hE.slot h127 fun h => h) (hE.slot h85 fun h => h) (hE.slot h142 fun h => h) (hE.slot h143 fun h => h) (hE.slot h89 fun h => h) (hE.slot h90 fun h => h) (hE.slot h93s fun h => h) g94 g95 g97 g101 g103
      (by rw [← hnn]; exact hE.get h5 (by (try beta_reduce); omega) (fun h => h)) g100 (by rw [g106]; simp [vecPtr])
      (hE.buf hD fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩) (hE.buf hBr fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, fun h => h⟩)) fun m' h => ?_
    rcases h with ⟨P2, acc2, c2, rfl, hE2, g106', hD2, hno⟩ | ⟨P2, acc2, c2, rfl, g0, hE2, hbad⟩
    · have hq := hBr.2.2.2.1
      have hBl := hBr.length
      have hrl := rowData_length es
      simp only [List.length_append] at hBl
      refine Reaches.bind (row_done_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out P2 acc2 c2 k i5 i89 i90 i93 i94 i95 i97 i100 i101 i103 i106 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 x94 x95 x97 x100 x101 x103 x106 (some (kr, ar + 16 * es.length)) (by omega) (hE2.slot (hE.slot h12 fun h => h) fun h => h)
        (hE2.slot (hE.slot h111 fun h => h) fun h => h) (hE2.slot g94 fun h => h) (hE2.slot g95 fun h => h) (hE2.slot g97 fun h => h) (hE2.slot (h48of g100) fun h => h)
        (hE2.slot g101 fun h => h) (hE2.slot g103 fun h => h) a12 a111 a106 g106' (by
          obtain ⟨q1, q2, q3⟩ := hq
          simp only [vecAddr]
          simp only [List.length_append] at q3
          omega)) fun m'' h => ?_
      obtain ⟨P3, acc3, c3, rfl, hE3⟩ := h
      have hT := hK P1 P2 P3 i94 i95 i97 i100 i101 i103 i106 ho hE hE2 hE3
      simp only [List.drop_zero] at hno
      refine Reaches.here (hJ _ (.inl ⟨P3, acc3, c3, rfl, hT, ?_, ?_, hno⟩))
      · exact hE3.get (hE2.get g93 (by (try beta_reduce); omega) fun h => h) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
      · exact hE3.buf hD2 (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩)
    · simp only [List.drop_zero] at hbad
      refine Reaches.here (hJ _ (.inr ⟨P2, acc2, c2, rfl, g0, hE.trans hE2 (fun i hi h hk => by (try beta_reduce at h hk ⊢); omega) (fun i hi => ⟨fun h => .inr (by (try beta_reduce at h ⊢); omega), fun h => ?_⟩)
        (fun i _ _ h hk => hk (by (try beta_reduce at h ⊢); omega)) (fun _ _ h => h), hbad⟩))
      rcases h with h | h
      · exact h.elim
      · (try beta_reduce at h ⊢); omega

/-- The final pass. -/
theorem final_loop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (k i5 i89 i90 i93 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 : Int) (kd : Nat) (ad : Int) (cap : Nat) (sp : Bytes) (n ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row) (Ds : List Int)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93) (hn : 24 * n ≤ 9223372036854775807)
    (a0 : LocalAddr x0 8 24) (a12 : LocalAddr x12 1 0) (a98 : LocalAddr x98 8 8) (a104 : LocalAddr x104 8 8) (a105 : LocalAddr x105 1 1) (a111 : LocalAddr x111 8 8) (a112 : LocalAddr x112 1 0) (a127 : LocalAddr x127 8 16) (a85 : LocalAddr x85 8 16) (a142 : LocalAddr x142 8 8) (a143 : LocalAddr x143 8 8) (a1 : LocalAddr x1 8 16) (a5 : LocalAddr x5 8 24) (a93 : LocalAddr x93 8 16) (hr : rows.length = n) (hok : RowsOk rows) (hI : ∀ x ∈ Ds, I64 x) (hl : Ds.length = n)
    (hf : ∀ u, u < n → ∀ e ∈ rowE rows u, Ds[u]! ≠ INF → -9223372036854775808 ≤ Ds[u]! + e.2 ∧ Ds[u]! + e.2 < 9223372036854775808) :
    ∀ (m u : Nat) (P : List Allocation) (acc : List Access) (c : Nat), u + m = n → RetSlot P k x0 24 8 → RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 16) x98 8 8 → RetSlot P (k + 18) x104 8 8 → RetSlot P (k + 19) x105 1 1 → RetSlot P (k + 20) x111 8 8 → RetSlot P (k + 21) x112 0 1 → RetSlot P (k + 22) x127 16 8 → RetSlot P (k + 15) x85 16 8 → RetSlot P (k + 26) x142 8 8 → RetSlot P (k + 27) x143 8 8 → RetSlot P i89 x89 0 1 → RetSlot P i90 x90 16 8 →
    P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩ → P[i5]? = some ⟨(vecHdr cap (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ → P[i93]? = some ⟨u64Bytes u ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ → VecBuf 8 8 P cap (some (kd, ad)) (i64Data Ds ++ sp) → Adj k P ka aa kk rows →
    Reaches o (fun m' => (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
        Ext (fun i => i = i93 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i93]? = some ⟨u64Bytes n ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧ VecBuf 8 8 P' cap (some (kd, ad)) (i64Data Ds ++ sp) ∧ ∀ v, u ≤ v → v < n → ∀ e ∈ rowE rows v, ¬ BadE v Ds e) ∨
      (∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ P'[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = k ∨ (k + 3 ≤ i ∧ i < k + 28)) No (fun i => i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93) P P' ∧ ∃ v, v < n ∧ ∃ e ∈ rowE rows v, BadE v Ds e))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro u P acc c hm h0 h12 h98 h104 h105 h111 h112 h127 h85 h142 h143 h89 h90 h1 h5 h93 hD hA
    obtain rfl : u = n := by omega
    exact Reaches.here (.inl ⟨P, acc, c, rfl, Ext.refl _ _ _, h93, hD, fun v h1 h2 => by omega⟩)
  | succ m ih =>
    intro u P acc c hm h0 h12 h98 h104 h105 h111 h112 h127 h85 h142 h143 h89 h90 h1 h5 h93 hD hA
    have hu : u < rows.length := by omega
    have hku := hok u hu
    have hfu := hf u (by omega)
    have hre := rowE_eq hu
    rw [hre] at hku hfu
    have hord' := hord
    obtain ⟨o1, o2, o3, o4, o5⟩ := hord
    refine Reaches.post_var fun J hJ => ?_
    refine Reaches.bind (row_step_f o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd k i5 i89 i90 i93 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 kd ad cap sp n u ka aa kk rows P acc c Ds hord' hn
      a0 a12 a98 a104 a105 a111 a112 a127 a85 a142 a143 a1 a5 a93 h0 h12 h98 h104 h105 h111 h112 h127 h85 h142 h143 h89 h90 h1 h5 h93 hD hA hr hu hI hl
      (fun e he => by rw [← hr]; exact (hku e he).1) (fun e he => (hku e he).2) hfu) fun m' h => ?_
    rcases h with ⟨P1, acc1, c1, rfl, hE, g93, hD1, hno⟩ | ⟨P1, acc1, c1, rfl, g0, hE, hbad⟩
    · refine Reaches.mono (ih (u + 1) P1 acc1 c1 (by omega) (hE.slot h0 (fun h => h)) (hE.slot h12 (fun h => h)) (hE.slot h98 (fun h => h)) (hE.slot h104 (fun h => h)) (hE.slot h105 (fun h => h)) (hE.slot h111 (fun h => h)) (hE.slot h112 (fun h => h)) (hE.slot h127 (fun h => h)) (hE.slot h85 (fun h => h)) (hE.slot h142 (fun h => h)) (hE.slot h143 (fun h => h)) (hE.slot h89 (fun h => h)) (hE.slot h90 (fun h => h))
        (hE.get h1 (by (try beta_reduce); omega) (fun h => h)) (hE.get h5 (by (try beta_reduce); omega) (fun h => h)) (by rw [Nat.cast_add, Nat.cast_one]; exact g93) hD1
        (hA.ext hE fun i hi => ⟨by (try beta_reduce); omega, (fun h => h)⟩)) ?_ (fun _ _ h => h)
      rintro m'' (⟨P2, acc2, c2, rfl, hE2, g, hD2, hno2⟩ | ⟨P2, acc2, c2, rfl, g0, hE2, hbad⟩)
      · refine hJ _ (.inl ⟨P2, acc2, c2, rfl, hE.trans hE2 (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h), g, hD2, fun v h1 h2 => ?_⟩)
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [hre]; exact hno
        · exact hno2 v h1 h2
      · exact hJ _ (.inr ⟨P2, acc2, c2, rfl, g0, hE.trans hE2 (fun i _ h hk => by (try beta_reduce at h hk ⊢); omega) (fun i _ => ⟨fun h => .inr h, fun h => h.elim (fun h => h.elim) id⟩)
          (fun _ _ _ h _ => h) (fun _ _ h => h), hbad⟩)
    · exact Reaches.here (hJ _ (.inr ⟨P1, acc1, c1, rfl, g0, hE, u, by omega, by rw [hre]; exact hbad⟩))

/-- The distances after `t` steps of the first loop. -/
def fillTo (n t : Nat) : List Int := List.replicate t INF ++ List.replicate (n - t) 0

theorem fillTo_length {n t : Nat} (h : t ≤ n) : (fillTo n t).length = n := by simp [fillTo]; omega

theorem fillTo_set {n t : Nat} (h : t < n) : (fillTo n t).set t INF = fillTo n (t + 1) := by
  rw [fillTo, show n - t = (n - (t + 1)) + 1 by omega, List.replicate_succ, List.set_append_right _ _ (by simp)]
  simp [fillTo, List.replicate_succ', List.append_assoc]

theorem zeros_data (n : Nat) : i64Data (fillTo n 0) = List.replicate (8 * n) (.Init 0 none) := by
  simp only [fillTo, List.replicate_zero, List.nil_append, Nat.sub_zero]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, show i64Data (0 :: List.replicate n 0) = i64Bytes 0 ++ i64Data (List.replicate n 0) from by simp [i64Data, i64Bytes], ih,
      show 8 * (n + 1) = 8 + 8 * n by omega, List.replicate_add]; rfl

/-- The distances at the start. -/
def start0 (n s : Nat) : List Int := (List.replicate n INF).set s 0

theorem fillTo_end (n s : Nat) : (fillTo n n).set s 0 = start0 n s := by simp [fillTo, start0]

/-- The first loop. -/
theorem fill_loop (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (k i5 i7 i8 i11 : Nat) (x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 : Int) (kd : Nat) (ad : Int) (n : Nat)
    (hord : k + 28 < i5 ∧ i5 < kd ∧ kd < i11) (hn : 24 * n ≤ 9223372036854775807) (a12 : LocalAddr x12 1 0) (a17 : LocalAddr x17 8 8) (a18 : LocalAddr x18 1 0) (a5 : LocalAddr x5 8 24) (a11 : LocalAddr x11 8 16) :
    ∀ (m t : Nat) (P : List Allocation) (acc : List Access) (c : Nat), t + m = n → RetSlot P (k + 3) x12 0 1 → RetSlot P (k + 4) x17 8 8 → RetSlot P (k + 5) x18 0 1 → P[i5]? = some ⟨(vecHdr n (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ →
    P[i11]? = some ⟨u64Bytes t ++ u64Bytes n, x11, 8, .Stack, true, ()⟩ → VecBuf 8 8 P n (some (kd, ad)) (i64Data (fillTo n t)) →
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧
      Ext (fun i => i = i11 ∨ i = kd ∨ (k + 3 ≤ i ∧ i < k + 28)) No No P P' ∧ P'[i11]? = some ⟨u64Bytes n ++ u64Bytes n, x11, 8, .Stack, true, ()⟩ ∧
      VecBuf 8 8 P' n (some (kd, ad)) (i64Data (fillTo n n)))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨7⟩, ⟨x7, some (⟨i7⟩, ())⟩), (⟨8⟩, ⟨x8, some (⟨i8⟩, ())⟩), (⟨11⟩, ⟨x11, some (⟨i11⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨4⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  intro m
  induction m with
  | zero =>
    intro t P acc c hm h12 h17 h18 h5 h11 hD
    obtain rfl : t = n := by omega
    exact Reaches.here ⟨P, acc, c, rfl, Ext.refl _ _ _, h11, hD⟩
  | succ m ih =>
    intro t P acc c hm h12 h17 h18 h5 h11 hD
    have ht : t < n := by omega
    have hord' := hord
    obtain ⟨o0, o1, o2⟩ := hord
    refine Reaches.post_var fun J hJ => ?_
    refine Reaches.bind (fill_step o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k i5 i7 i8 i11 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 kd ad n (fillTo n t) [] n t hord' ht hn h12 h17 h18 a12 a17 a18 a5 a11 h5 h11
      (by rw [List.append_nil]; exact hD) (fillTo_length (by omega))) fun m' h => ?_
    obtain ⟨P1, acc1, c1, rfl, hE, g11, hD1⟩ := h
    rw [show (9223372036854775807 : Int) = INF from rfl, fillTo_set ht, List.append_nil] at hD1
    refine Reaches.mono (ih (t + 1) P1 acc1 c1 (by omega) (hE.slot h12 (fun h => h)) (hE.slot h17 (fun h => h)) (hE.slot h18 (fun h => h)) (hE.get h5 (by (try beta_reduce); omega) (fun h => h)) (by rw [Nat.cast_add, Nat.cast_one]; exact g11) hD1) ?_ (fun _ _ h => h)
    rintro m'' ⟨P2, acc2, c2, rfl, hE2, g, hD2⟩
    exact hJ _ ⟨P2, acc2, c2, rfl, hE.trans hE2 (fun i _ h _ => h.elim id id) (fun i _ => ⟨fun h => h.elim, fun h => h.elim id id⟩) (fun _ _ _ h _ => h) (fun _ _ h => h), g, hD2⟩

theorem slot_lt {P : List Allocation} {i : Nat} {a : Int} {s al : Nat} (h : RetSlot P i a s al) : i < P.length := by
  obtain ⟨-, -, h, -⟩ := h.elim; exact h

/-- **The run up to the end of the final pass**: no edge relaxes any more, or `None` is in the return place. -/
theorem to_end (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (hz : RefCallTo o prog gp fp vp ns.FromElem.usize_is_zero 8 8 .Bool 1 1 (i64Bytes 0) [.Init 1 none])
    (P : List Allocation) (acc : List Access) (c k : Nat) (x0 x1 x2 : Int) (n s ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row)
    (hk : P.length = k + 3) (hs : s < n) (hn : 24 * n ≤ 9223372036854775807) (a0 : LocalAddr x0 8 24) (a1 : LocalAddr x1 8 16) (a2 : LocalAddr x2 8 8) (h0 : RetSlot P k x0 24 8)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩) (h2 : P[k + 2]? = some ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩) (hA : Adj k P ka aa kk rows) (hr : rows.length = n) (hok : RowsOk rows)
    (hf : ∀ t, t + 1 < n → PassFits rows (roundsOf rows (start0 n s) t)) (hI : ∀ t, t < n → ∀ x ∈ roundsOf rows (start0 n s) t, I64 x)
    (hl : ∀ u, u < n → ∀ e ∈ rowE rows u, (roundsOf rows (start0 n s) (n - 1))[u]! ≠ INF →
      -9223372036854775808 ≤ (roundsOf rows (start0 n s) (n - 1))[u]! + e.2 ∧ (roundsOf rows (start0 n s) (n - 1))[u]! + e.2 < 9223372036854775808) :
    Reaches o (fun m' => ((∃ (P' : List Allocation) (acc' : List Access) (c' i5 kd i89 i90 i93 : Nat) (x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 ad : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩), (⟨89⟩, ⟨x89, some (⟨i89⟩, ())⟩), (⟨90⟩, ⟨x90, some (⟨i90⟩, ())⟩), (⟨93⟩, ⟨x93, some (⟨i93⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨41⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ (k + 28 < i5 ∧ i5 < kd ∧ kd < i89 ∧ i89 < i90 ∧ i90 < i93) ∧ (LocalAddr x12 1 0 ∧ LocalAddr x17 8 8 ∧ LocalAddr x18 1 0 ∧ LocalAddr x35 8 8 ∧ LocalAddr x36 1 0 ∧ LocalAddr x46 8 8 ∧ LocalAddr x47 1 0 ∧ LocalAddr x52 8 8 ∧ LocalAddr x53 1 1 ∧ LocalAddr x59 8 8 ∧ LocalAddr x60 1 0 ∧ LocalAddr x75 8 16 ∧ LocalAddr x85 8 16 ∧ LocalAddr x98 8 8 ∧ LocalAddr x99 1 0 ∧ LocalAddr x104 8 8 ∧ LocalAddr x105 1 1 ∧ LocalAddr x111 8 8 ∧ LocalAddr x112 1 0 ∧ LocalAddr x127 8 16 ∧ LocalAddr x132 1 0 ∧ LocalAddr x140 8 8 ∧ LocalAddr x141 8 8 ∧ LocalAddr x142 8 8 ∧ LocalAddr x143 8 8 ∧ LocalAddr x3 8 8 ∧ LocalAddr x5 8 24 ∧ LocalAddr x93 8 16) ∧ (RetSlot P' (k + 3) x12 0 1 ∧ RetSlot P' (k + 4) x17 8 8 ∧ RetSlot P' (k + 5) x18 0 1 ∧ RetSlot P' (k + 6) x35 8 8 ∧ RetSlot P' (k + 7) x36 0 1 ∧ RetSlot P' (k + 8) x46 8 8 ∧ RetSlot P' (k + 9) x47 0 1 ∧ RetSlot P' (k + 10) x52 8 8 ∧ RetSlot P' (k + 11) x53 1 1 ∧ RetSlot P' (k + 12) x59 8 8 ∧ RetSlot P' (k + 13) x60 0 1 ∧ RetSlot P' (k + 14) x75 16 8 ∧ RetSlot P' (k + 15) x85 16 8 ∧ RetSlot P' (k + 16) x98 8 8 ∧ RetSlot P' (k + 17) x99 0 1 ∧ RetSlot P' (k + 18) x104 8 8 ∧ RetSlot P' (k + 19) x105 1 1 ∧ RetSlot P' (k + 20) x111 8 8 ∧ RetSlot P' (k + 21) x112 0 1 ∧ RetSlot P' (k + 22) x127 16 8 ∧ RetSlot P' (k + 23) x132 0 1 ∧ RetSlot P' (k + 24) x140 8 8 ∧ RetSlot P' (k + 25) x141 8 8 ∧ RetSlot P' (k + 26) x142 8 8 ∧ RetSlot P' (k + 27) x143 8 8 ∧ RetSlot P' (k + 28) x3 8 8 ∧ RetSlot P' i5 x5 24 8 ∧ RetSlot P' i89 x89 0 1 ∧ RetSlot P' i90 x90 16 8) ∧
          Ext No (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93) No P P' ∧ P'[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩ ∧ P'[i5]? = some ⟨(vecHdr n (vecPtr 8 (some (kd, ad))) n).toArray, x5, 8, .Stack, true, ()⟩ ∧ P'[i93]? = some ⟨u64Bytes n ++ u64Bytes n, x93, 8, .Stack, true, ()⟩ ∧
          VecBuf 8 8 P' n (some (kd, ad)) (i64Data (roundsOf rows (start0 n s) (n - 1)))) ∧
        ∀ v, v < n → ∀ e ∈ rowE rows v, ¬ BadE v (roundsOf rows (start0 n s) (n - 1)) e) ∨
      ((∃ (P' : List Allocation) (acc' : List Access) (c' i5 : Nat) (x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 : Int), m' = (soloMachine prog gp fp vp P' acc' ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩), (⟨12⟩, ⟨x12, some (⟨(k + 3)⟩, ())⟩), (⟨17⟩, ⟨x17, some (⟨(k + 4)⟩, ())⟩), (⟨18⟩, ⟨x18, some (⟨(k + 5)⟩, ())⟩), (⟨35⟩, ⟨x35, some (⟨(k + 6)⟩, ())⟩), (⟨36⟩, ⟨x36, some (⟨(k + 7)⟩, ())⟩), (⟨46⟩, ⟨x46, some (⟨(k + 8)⟩, ())⟩), (⟨47⟩, ⟨x47, some (⟨(k + 9)⟩, ())⟩), (⟨52⟩, ⟨x52, some (⟨(k + 10)⟩, ())⟩), (⟨53⟩, ⟨x53, some (⟨(k + 11)⟩, ())⟩), (⟨59⟩, ⟨x59, some (⟨(k + 12)⟩, ())⟩), (⟨60⟩, ⟨x60, some (⟨(k + 13)⟩, ())⟩), (⟨75⟩, ⟨x75, some (⟨(k + 14)⟩, ())⟩), (⟨85⟩, ⟨x85, some (⟨(k + 15)⟩, ())⟩), (⟨98⟩, ⟨x98, some (⟨(k + 16)⟩, ())⟩), (⟨99⟩, ⟨x99, some (⟨(k + 17)⟩, ())⟩), (⟨104⟩, ⟨x104, some (⟨(k + 18)⟩, ())⟩), (⟨105⟩, ⟨x105, some (⟨(k + 19)⟩, ())⟩), (⟨111⟩, ⟨x111, some (⟨(k + 20)⟩, ())⟩), (⟨112⟩, ⟨x112, some (⟨(k + 21)⟩, ())⟩), (⟨127⟩, ⟨x127, some (⟨(k + 22)⟩, ())⟩), (⟨132⟩, ⟨x132, some (⟨(k + 23)⟩, ())⟩), (⟨140⟩, ⟨x140, some (⟨(k + 24)⟩, ())⟩), (⟨141⟩, ⟨x141, some (⟨(k + 25)⟩, ())⟩), (⟨142⟩, ⟨x142, some (⟨(k + 26)⟩, ())⟩), (⟨143⟩, ⟨x143, some (⟨(k + 27)⟩, ())⟩), (⟨3⟩, ⟨x3, some (⟨(k + 28)⟩, ())⟩), (⟨5⟩, ⟨x5, some (⟨i5⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨65⟩, next_stmt := 0, extra := () } :: cf :: callers) out c') ∧ k + 28 < i5 ∧
          (RetSlot P' (k + 1) x1 16 8 ∧ RetSlot P' (k + 2) x2 8 8 ∧ RetSlot P' (k + 3) x12 0 1 ∧ RetSlot P' (k + 4) x17 8 8 ∧ RetSlot P' (k + 5) x18 0 1 ∧ RetSlot P' (k + 6) x35 8 8 ∧ RetSlot P' (k + 7) x36 0 1 ∧ RetSlot P' (k + 8) x46 8 8 ∧ RetSlot P' (k + 9) x47 0 1 ∧ RetSlot P' (k + 10) x52 8 8 ∧ RetSlot P' (k + 11) x53 1 1 ∧ RetSlot P' (k + 12) x59 8 8 ∧ RetSlot P' (k + 13) x60 0 1 ∧ RetSlot P' (k + 14) x75 16 8 ∧ RetSlot P' (k + 15) x85 16 8 ∧ RetSlot P' (k + 16) x98 8 8 ∧ RetSlot P' (k + 17) x99 0 1 ∧ RetSlot P' (k + 18) x104 8 8 ∧ RetSlot P' (k + 19) x105 1 1 ∧ RetSlot P' (k + 20) x111 8 8 ∧ RetSlot P' (k + 21) x112 0 1 ∧ RetSlot P' (k + 22) x127 16 8 ∧ RetSlot P' (k + 23) x132 0 1 ∧ RetSlot P' (k + 24) x140 8 8 ∧ RetSlot P' (k + 25) x141 8 8 ∧ RetSlot P' (k + 26) x142 8 8 ∧ RetSlot P' (k + 27) x143 8 8 ∧ RetSlot P' (k + 28) x3 8 8 ∧ RetSlot P' i5 x5 24 8) ∧ P'[k]? = some ⟨noneBytes.toArray, x0, 8, .Stack, true, ()⟩ ∧ Ext (fun i => i = k) (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5) No P P') ∧
        ∃ v, v < n ∧ ∃ e ∈ rowE rows v, BadE v (roundsOf rows (start0 n s) (n - 1)) e))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨69⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  have hAr : SliceRef 24 8 P n (some (ka, aa)) := by
    have h := hA.addr
    rw [hr] at h
    refine ⟨aa, 8, kk, [], rows.flatMap Row.hdr, [], by simpa using hA.get, by rw [hdrs_length, hr], by simp, h.1, ?_, hn⟩
    rw [hdrs_length, hr]
    exact ⟨by omega, h.2.1, by have := h.2.2; simp only [List.length_nil]; omega⟩
  refine Reaches.post_var fun J hJ => ?_
  refine Reaches.bind (start o prog gp fp vp ns hb hp cf callers nb ub r raddr out P acc c k x0 x1 x2 n ka aa hk hA.lt hn a1 h1 hAr) fun m' h => ?_
  obtain ⟨P1, acc1, c1, i4, x12, x17, x18, x35, x36, x46, x47, x52, x53, x59, x60, x75, x85, x98, x99, x104, x105, x111, x112, x127, x132, x140, x141, x142, x143, x3, x4, rfl, hi4, ⟨a12, a17, a18, a35, a36, a46, a47, a52, a53, a59, a60, a75, a85, a98, a99, a104, a105, a111, a112, a127, a132, a140, a141, a142, a143, a3⟩, ⟨h12, h17, h18, h35, h36, h46, h47, h52, h53, h59, h60, h75, h85, h98, h99, h104, h105, h111, h112, h127, h132, h140, h141, h142, h143, h4⟩, h3, hE1⟩ := h
  have g1 := hE1.get h1 (fun h => h) (fun h => h)
  have g2 := hE1.get h2 (fun h => h) (fun h => h)
  have hl1 := hE1.len
  have h4l := slot_lt h4
  refine Reaches.bind (zeros o prog gp fp vp ns hb hp cf callers nb ub r raddr out hz P1 acc1 c1 k i4 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x4 n (by omega) (by omega) hn a3 h4 h3) fun m' h => ?_
  obtain ⟨P2, acc2, c2, i5, kd, i7, i8, i11, x5, ad, x7, x8, x11, rfl, ⟨o1, o2, o3, o4, o5⟩, ⟨a5, a11⟩, ⟨g7, g8⟩, g5, hD, g11, hE2⟩ := h
  rw [← zeros_data] at hD
  have hP2 := slot_lt g8
  have hP2' := (List.getElem?_eq_some_iff.mp g11).1
  refine Reaches.bind (fill_loop o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i7 i8 i11 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 kd ad n ⟨by omega, o2, by omega⟩ hn a12 a17 a18 a5 a11
    n 0 P2 acc2 c2 (by omega) (hE2.slot h12 (by (try beta_reduce); omega)) (hE2.slot h17 (by (try beta_reduce); omega)) (hE2.slot h18 (by (try beta_reduce); omega)) g5 g11 hD) fun m' h => ?_
  obtain ⟨P3, acc3, c3, rfl, hE3, g11', hD3⟩ := h
  have kp3 : ∀ i, i < k + 3 → P3[i]? = P[i]? := fun i hi =>
    (hE3.keep i (by omega) (by (try beta_reduce); omega) (fun h => h)).trans ((hE2.keep i (by omega) (fun h => h) (by (try beta_reduce); omega)).trans (hE1.keep i (by omega) (fun h => h) (fun h => h)))
  have hE13 := hE1.trans (S'' := No) (K'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ (i = i5 ∨ i = kd ∨ i = i7 ∨ i = i8 ∨ i = i11))) hE2 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  have hE14 := hE13.trans (S'' := No) (K'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ (i = i5 ∨ i = kd ∨ i = i7 ∨ i = i8 ∨ i = i11))) hE3 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  refine Reaches.bind (fill_done o prog gp fp vp ns hb hp cf callers nb ub r raddr out P3 acc3 c3 k i5 i7 i8 i11 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x7 x8 x11 kd ad n (fillTo n n) [] n s ⟨by omega, o2, o3, o4, o5⟩ hs hn
    (hE3.slot (hE2.slot h12 (by (try beta_reduce); omega)) (fun h => h)) (hE3.slot (hE2.slot h17 (by (try beta_reduce); omega)) (fun h => h)) (hE3.slot (hE2.slot h18 (by (try beta_reduce); omega)) (fun h => h)) (hE3.slot g7 (fun h => h)) (hE3.slot g8 (fun h => h)) a2 a3 a12 a17 a18 a5 a11
    ((kp3 _ (by omega)).trans h2) (hE3.get (hE2.get h3 (fun h => h) (by (try beta_reduce); omega)) (by (try beta_reduce); omega) (fun h => h)) (hE3.get g5 (by (try beta_reduce); omega) (fun h => h)) g11'
    (by rw [List.append_nil]; exact hD3) (fillTo_length (Nat.le_refl _))) fun m' h => ?_
  obtain ⟨P4, acc4, c4, i26, i27, i30, x26, x27, x30, rfl, ⟨q1, q2, q3⟩, a30, ⟨g26, g27⟩, g30, hD4, hE4⟩ := h
  rw [fillTo_end] at hD4
  have hl3 := hE3.len
  have hP4 := (List.getElem?_eq_some_iff.mp g30).1
  have hE15 := hE14.trans (S'' := No) (K'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i26 ∨ i = i27 ∨ i = i30)) hE4 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  -- the slots of the scratch locals and the values in `P4`
  have sl4 : ∀ {i : Nat} {x : Int} {sz al : Nat}, k + 3 ≤ i → i < k + 29 → RetSlot P1 i x sz al → RetSlot P4 i x sz al := fun h h' hh =>
    hE4.slot (hE3.slot (hE2.slot hh (by (try beta_reduce); omega)) (fun h => h)) (by (try beta_reduce); omega)
  have w1 := (hE15.get h1 (fun h => h) (fun h => h))
  have w3 : P4[k + 28]? = some ⟨u64Bytes n, x3, 8, .Stack, true, ()⟩ := hE4.get (hE3.get (hE2.get h3 (fun h => h) (by (try beta_reduce); omega)) (by (try beta_reduce); omega) (fun h => h)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
  have w5 := hE4.get (hE3.get g5 (by (try beta_reduce); omega) (fun h => h)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
  have hA4 := hA.ext hE15 fun i hi => ⟨(fun h => h), (fun h => h)⟩
  refine Reaches.bind (rounds_loop o prog gp fp vp ns hb hp cf callers nb ub r raddr out k i5 i26 i27 i30 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 kd ad n [] n ka aa kk rows (start0 n s) ⟨by omega, o2, by omega⟩ hn
    a35 a36 a12 a46 a52 a53 a59 a60 a75 a85 a140 a141 a1 a3 a5 a30 hr hok (by simp [start0]) hf hI (n - 1) 0 P4 acc4 c4 (by omega)
    (sl4 (by omega) (by omega) h35) (sl4 (by omega) (by omega) h36) (sl4 (by omega) (by omega) h12) (sl4 (by omega) (by omega) h46) (sl4 (by omega) (by omega) h52) (sl4 (by omega) (by omega) h53) (sl4 (by omega) (by omega) h59) (sl4 (by omega) (by omega) h60) (sl4 (by omega) (by omega) h75) (sl4 (by omega) (by omega) h85) (sl4 (by omega) (by omega) h140) (sl4 (by omega) (by omega) h141) w1 w3 w5 (by rw [Nat.zero_add]; exact g30) hD4 hA4) fun m' h => ?_
  obtain ⟨P5, acc5, c5, rfl, hE5, g30', hD5⟩ := h
  have hE16 := hE15.trans (S'' := No) (K'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i26 ∨ i = i27 ∨ i = i30)) hE5 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  have hP5 := (List.getElem?_eq_some_iff.mp g30').1
  have hl4 := hE4.len
  have hl5 := hE5.len
  refine Reaches.bind (rounds_done o prog gp fp vp ns hb hp cf callers nb ub r raddr out P5 acc5 c5 k i5 i26 i27 i30 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x26 x27 x30 n ⟨by omega, q2, q3⟩ hn
    (hE5.slot (sl4 (by omega) (by omega) h12) (fun h => h)) (hE5.slot (sl4 (by omega) (by omega) h35) (fun h => h)) (hE5.slot (sl4 (by omega) (by omega) h36) (fun h => h)) (hE5.slot g26 (fun h => h)) (hE5.slot g27 (fun h => h)) a3 a12 a35 a36 a30
    (hE5.get w3 (by (try beta_reduce); omega) (fun h => h)) g30') fun m' h => ?_
  obtain ⟨P6, acc6, c6, i89, i90, i93, x89, x90, x93, rfl, ⟨r1, r2, r3⟩, a93, ⟨g89, g90⟩, g93, hE6⟩ := h
  have hP6 := (List.getElem?_eq_some_iff.mp g93).1
  have hl6 := hE6.len
  have hE17 := hE16.trans (S'' := No) (K'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i89 ∨ i = i90 ∨ i = i93)) hE6 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  have sl6 : ∀ {i : Nat} {x : Int} {sz al : Nat}, k + 3 ≤ i → i < k + 29 → RetSlot P1 i x sz al → RetSlot P6 i x sz al := fun h h' hh =>
    hE6.slot (hE5.slot (sl4 h h' hh) (fun h => h)) (by (try beta_reduce); omega)
  have v5 := hE6.get (hE5.get w5 (by (try beta_reduce); omega) (fun h => h)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
  have v3 := hE6.get (hE5.get w3 (by (try beta_reduce); omega) (fun h => h)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
  have hD6 := hE6.buf hD5 (fun i a e => by cases e; exact ⟨by (try beta_reduce); omega, by (try beta_reduce); omega⟩)
  have hA6 := hA.ext hE17 fun i hi => ⟨(fun h => h), (fun h => h)⟩
  have t3 : RetSlot P6 (k + 28) x3 8 8 := by unfold RetSlot; rw [v3]; rfl
  have t5 : RetSlot P6 i5 x5 24 8 := by unfold RetSlot; rw [v5]; simp [vecHdr, vecPtr, u64Bytes, ptrBytes]
  refine Reaches.bind (final_loop o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd k i5 i89 i90 i93 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 kd ad n [] n ka aa kk rows (roundsOf rows (start0 n s) (n - 1)) ⟨by omega, o2, by omega, r2, r3⟩ hn
    a0 a12 a98 a104 a105 a111 a112 a127 a85 a142 a143 a1 a5 a93 hr hok (hI _ (by omega)) (by rw [roundsOf_length]; simp [start0]) hl n 0 P6 acc6 c6 (by omega)
    (hE17.slot h0 (fun h => h)) (sl6 (by omega) (by omega) h12) (sl6 (by omega) (by omega) h98) (sl6 (by omega) (by omega) h104) (sl6 (by omega) (by omega) h105) (sl6 (by omega) (by omega) h111) (sl6 (by omega) (by omega) h112) (sl6 (by omega) (by omega) h127) (sl6 (by omega) (by omega) h85) (sl6 (by omega) (by omega) h142) (sl6 (by omega) (by omega) h143) g89 g90 (hE17.get h1 (fun h => h) (fun h => h)) v5 g93 hD6 hA6) fun m' h => ?_
  rcases h with ⟨P7, acc7, c7, rfl, hE7, g93', hD7, hno⟩ | ⟨P7, acc7, c7, rfl, gN, hE7, hbad⟩
  · refine Reaches.here (hJ _ (.inl ⟨⟨P7, acc7, c7, i5, kd, i89, i90, i93, x12, x17, x18, x35, x36, x46, x47, x52, x53, x59, x60, x75, x85, x98, x99, x104, x105, x111, x112, x127, x132, x140, x141, x142, x143, x3, x5, x89, x90, x93, ad, rfl, ⟨by omega, o2, by omega, r2, r3⟩, ⟨a12, a17, a18, a35, a36, a46, a47, a52, a53, a59, a60, a75, a85, a98, a99, a104, a105, a111, a112, a127, a132, a140, a141, a142, a143, a3, a5, a93⟩,
      ⟨hE7.slot (sl6 (by omega) (by omega) h12) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h17) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h18) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h35) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h36) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h46) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h47) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h52) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h53) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h59) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h60) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h75) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h85) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h98) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h99) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h104) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h105) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h111) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h112) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h127) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h132) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h140) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h141) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h142) (fun h => h), hE7.slot (sl6 (by omega) (by omega) h143) (fun h => h), hE7.slot t3 (fun h => h), hE7.slot t5 (fun h => h), hE7.slot g89 (fun h => h), hE7.slot g90 (fun h => h)⟩,
      ?_, hE7.get v3 (by (try beta_reduce); omega) (fun h => h), hE7.get v5 (by (try beta_reduce); omega) (fun h => h), g93', by rw [List.append_nil] at hD7; exact hD7⟩, fun v hv => hno v (Nat.zero_le _) hv⟩))
    exact hE17.trans hE7 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
  · refine Reaches.here (hJ _ (.inr ⟨⟨P7, acc7, c7, i5, x12, x17, x18, x35, x36, x46, x47, x52, x53, x59, x60, x75, x85, x98, x99, x104, x105, x111, x112, x127, x132, x140, x141, x142, x143, x3, x5, rfl, by omega,
      ⟨hE7.slot (hE17.slot (by unfold RetSlot; rw [h1]; rfl) (fun h => h)) (by (try beta_reduce); omega), hE7.slot (hE17.slot (by unfold RetSlot; rw [h2]; rfl) (fun h => h)) (by (try beta_reduce); omega),
       hE7.slot (sl6 (by omega) (by omega) h12) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h17) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h18) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h35) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h36) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h46) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h47) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h52) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h53) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h59) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h60) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h75) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h85) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h98) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h99) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h104) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h105) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h111) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h112) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h127) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h132) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h140) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h141) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h142) (by (try beta_reduce); omega), hE7.slot (sl6 (by omega) (by omega) h143) (by (try beta_reduce); omega), hE7.slot t3 (by (try beta_reduce); omega), hE7.slot t5 (by (try beta_reduce); omega)⟩, gN, ?_⟩, hbad⟩))
    exact hE17.trans hE7 (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi => ⟨fun h => h.elim, fun h => by (try beta_reduce at h); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h <;> omega)⟩) (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h hk ⊢ <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true] at h ⊢ <;> omega))
/-- **The run of `bellman_ford`**: the collected distances if no edge relaxes any more, else `None`. -/
theorem bf_run (o : Oracle) (prog : Program) (gp : Map GlobalName (ThinPointer BasicProvenance)) (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : BF.Names) (hb : BF.Body prog ns) (hp : BF.Ptrs fp ns)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (r : Nat) (raddr : Int) (out : String)
    (hd : ∀ (pre : List Allocation) (p : Option (Nat × Int)) (cap : Nat) (n : Int) (d : Bytes), VecBuf 8 8 pre cap p d → 0 ≤ n → n ≤ cap →
      DropsSliceTo o prog gp fp vp ns.DropVec.ptr_drop_in_place_103 (vecPtr 8 p) n pre pre)
    (hz : RefCallTo o prog gp fp vp ns.FromElem.usize_is_zero 8 8 .Bool 1 1 (i64Bytes 0) [.Init 1 none])
    (hmap : MapTo o prog gp fp vp ns.Iter_map) (hcol : CollectTo o prog gp fp vp ns.Map_collect)
    (P : List Allocation) (acc : List Access) (c k : Nat) (x0 x1 x2 : Int) (n s ka : Nat) (aa : Int) (kk : AllocationKind) (rows : List Row)
    (hk : P.length = k + 3) (hs : s < n) (hn : 24 * n ≤ 9223372036854775807) (a0 : LocalAddr x0 8 24) (a1 : LocalAddr x1 8 16) (a2 : LocalAddr x2 8 8) (h0 : RetSlot P k x0 24 8)
    (h1 : P[k + 1]? = some ⟨(ptrBytes ka aa ++ (u64Bytes n).toList).toArray, x1, 8, .Stack, true, ()⟩) (h2 : P[k + 2]? = some ⟨u64Bytes s, x2, 8, .Stack, true, ()⟩) (hA : Adj k P ka aa kk rows) (hr : rows.length = n) (hok : RowsOk rows)
    (hf : ∀ t, t + 1 < n → PassFits rows (roundsOf rows (start0 n s) t)) (hI : ∀ t, t < n → ∀ x ∈ roundsOf rows (start0 n s) t, I64 x)
    (hl : ∀ u, u < n → ∀ e ∈ rowE rows u, (roundsOf rows (start0 n s) (n - 1))[u]! ≠ INF →
      -9223372036854775808 ≤ (roundsOf rows (start0 n s) (n - 1))[u]! + e.2 ∧ (roundsOf rows (start0 n s) (n - 1))[u]! + e.2 < 9223372036854775808)
    (hn2 : (16 : Int) * n < 4611686018427387904) (hrk : r < k) (hrs : RetSlot P r raddr 24 8) (har : LocalAddr raddr 8 24) :
    Reaches o (fun m' => ∃ (P' : List Allocation) (acc' : List Access) (c' : Nat), m' = (soloMachine prog gp fp vp P' acc' ({ cf with next_block := nb, next_stmt := 0 } :: callers) out c') ∧ (((∀ v, v < n → ∀ e ∈ rowE rows v, ¬ BadE v (roundsOf rows (start0 n s) (n - 1)) e) ∧ ∃ (kv : Nat) (av : Int), P.length ≤ kv ∧
          (av % 8 = 0 ∧ 0 < av ∧ av + 16 * n < 18446744073709551616) ∧ P'[r]? = some ⟨(vecHdr n (vecPtr 8 (some (kv, av))) n).toArray, raddr, 8, .Stack, true, ()⟩ ∧
          P'[kv]? = some ⟨(outB (roundsOf rows (start0 n s) (n - 1))).toArray, av, 8, .Heap, true, ()⟩ ∧ Ext (fun i => i = r) (fun i => i = kv) (fun i => k ≤ i ∧ i < k + 3) P P') ∨
        ((∃ v, v < n ∧ ∃ e ∈ rowE rows v, BadE v (roundsOf rows (start0 n s) (n - 1)) e) ∧ P'[r]? = some ⟨noneBytes.toArray, raddr, 8, .Stack, true, ()⟩ ∧
          Ext (fun i => i = r) No (fun i => k ≤ i ∧ i < k + 3) P P')))
      (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
      (soloMachine prog gp fp vp P acc ({ func := BF.translation_bellman_ford ns, locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨(k + 1)⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨(k + 2)⟩, ())⟩)], stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩, next_block := ⟨69⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.post_var fun J hJ => ?_
  have hDl : (roundsOf rows (start0 n s) (n - 1)).length = n := by rw [roundsOf_length]; simp [start0]
  have hDI := hI (n - 1) (by omega)
  refine Reaches.bind (to_end o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd hz P acc c k x0 x1 x2 n s ka aa kk rows hk hs hn a0 a1 a2 h0 h1 h2 hA hr hok hf hI hl) fun m' h => ?_
  rcases h with ⟨⟨P1, acc1, c1, i5, kd, i89, i90, i93, x12, x17, x18, x35, x36, x46, x47, x52, x53, x59, x60, x75, x85, x98, x99, x104, x105, x111, x112, x127, x132, x140, x141, x142, x143, x3, x5, x89, x90, x93, ad, rfl, ⟨o1, o2, o3, o4, o5⟩, ⟨a12, a17, a18, a35, a36, a46, a47, a52, a53, a59, a60, a75, a85, a98, a99, a104, a105, a111, a112, a127, a132, a140, a141, a142, a143, a3, a5, a93⟩,
      ⟨h12, h17, h18, h35, h36, h46, h47, h52, h53, h59, h60, h75, h85, h98, h99, h104, h105, h111, h112, h127, h132, h140, h141, h142, h143, h3, h5, h89, h90⟩, hE1, g3, g5, g93, hD⟩, hno⟩ | ⟨⟨P1, acc1, c1, i5, x12, x17, x18, x35, x36, x46, x47, x52, x53, x59, x60, x75, x85, x98, x99, x104, x105, x111, x112, x127, x132, x140, x141, x142, x143, x3, x5, rfl, o1,
      ⟨h1, h2, h12, h17, h18, h35, h36, h46, h47, h52, h53, h59, h60, h75, h85, h98, h99, h104, h105, h111, h112, h127, h132, h140, h141, h142, h143, h3, h5⟩, g0, hE1⟩, hbad⟩
  · generalize hDs : roundsOf rows (start0 n s) (n - 1) = Ds at *
    have hl1 := hE1.len
    have t1 : RetSlot P (k + 1) x1 16 8 := by unfold RetSlot; rw [h1]; rfl
    have t2 : RetSlot P (k + 2) x2 8 8 := by unfold RetSlot; rw [h2]; rfl
    rw [show i64Data Ds = i64Data Ds ++ [] by simp] at hD
    refine Reaches.bind (final_end o prog gp fp vp ns hb hp cf callers nb ub r raddr out P1 acc1 c1 k i5 i89 i90 i93 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x89 x90 x93 kd ad n Ds [] n ⟨o1, o2, o3, o4, o5⟩ hn h98 h99 h89 h90 a98 a99 a5 a93 g5 g93 hD hDl) fun m' h => ?_
    obtain ⟨P2, acc2, c2, i133, i134, i135, i137, i139, x133, x134, x135, x137, x139, rfl, ⟨q0, q1, q2, q3, q4⟩, ⟨a133, a134, a135, a137, a139⟩, ⟨s133, s134, s137, s139⟩, g135, hE2⟩ := h
    have hP1 : i93 < P1.length := (List.getElem?_eq_some_iff.mp g93).1
    have hP2 := slot_lt s139
    have hl2 := hE2.len
    have hE12 := Ext.trans hE1 hE2 (S'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i133 ∨ i = i134 ∨ i = i135 ∨ i = i137 ∨ i = i139)) (K'' := No)
        (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi => by (try beta_reduce); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
        (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
    refine Reaches.bind (map_collect o prog gp fp vp ns hb hp cf callers nb ub r raddr out hmap hcol P2 acc2 c2 k i5 i133 i134 i135 i137 i139 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x133 x134 x135 x137 x139 kd ad n Ds [] n ⟨o1, o2, by omega, q1, q2, q3, q4⟩ (by omega) (by omega) hDI
      s133 s134 s139 a133 a134 a135 a139 g135 (hE2.buf hD fun i a e => by cases e; exact ⟨(by (try beta_reduce); omega), (by (try beta_reduce); omega)⟩) hDl) fun m' h => ?_
    obtain ⟨P3, acc3, c3, kv, av, rfl, v0, ⟨v1, v2, v3⟩, g133, gv, hE3⟩ := h
    have hl3 := hE3.len
    have hE13 := Ext.trans hE12 hE3 (S'' := No) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kd ∨ i = i133 ∨ i = i134 ∨ i = i137 ∨ i = kv)) (K'' := No)
        (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi => by (try beta_reduce); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
        (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
    have hvl : kv < P3.length := (List.getElem?_eq_some_iff.mp gv).1
    have sl3 : ∀ {i : Nat} {x : Int} {sz al : Nat}, i < k + 29 → RetSlot P1 i x sz al → RetSlot P3 i x sz al := fun h hh =>
      hE3.slot (hE2.slot hh (by (try beta_reduce); omega)) (by (try beta_reduce); omega)
    refine Reaches.bind (some_vec o prog gp fp vp ns hb hp cf callers nb ub r raddr out hd P3 acc3 c3 k i5 i133 i134 i137 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 x133 x134 x137 kd ad n Ds [] n kv av ⟨o1, o2, by omega, q1, by omega⟩ hn
      (sl3 (by omega) (hE1.slot h0 (fun h => h))) (sl3 (by omega) h12) (hE3.slot s134 (by (try beta_reduce); omega)) (hE3.slot s137 (by (try beta_reduce); omega)) a0 a5 a12 a133
      (hE3.get (hE2.get g5 (by (try beta_reduce); omega) (by (try beta_reduce); omega)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)) g133 ⟨v2, by omega⟩ (hE3.buf (hE2.buf hD fun i a e => by cases e; exact ⟨(by (try beta_reduce); omega), (by (try beta_reduce); omega)⟩) fun i a e => by cases e; exact ⟨(by (try beta_reduce); omega), (by (try beta_reduce); omega)⟩) hDl) fun m' h => ?_
    obtain ⟨P4, acc4, c4, rfl, g0, hE4⟩ := h
    have hl4 := hE4.len
    have hE14 := Ext.trans hE13 hE4 (S'' := (fun i => i = k)) (N'' := (fun i => (k + 3 ≤ i ∧ i < k + 29) ∨ i = i5 ∨ i = kv)) (K'' := No)
        (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi => by (try beta_reduce); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
        (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
    have sl4 : ∀ {i : Nat} {x : Int} {sz al : Nat}, i < k + 29 → RetSlot P1 i x sz al → RetSlot P4 i x sz al := fun h hh => hE4.slot (sl3 h hh) (by (try beta_reduce); omega)
    refine Reaches.bind (leave_some o prog gp fp vp ns hb hp cf callers nb ub r raddr out P4 acc4 c4 k i5 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 n kv av hn ⟨v2, by omega⟩ ⟨hrk, o1⟩ g0 a0 (sl4 (by omega) (hE1.slot hrs (fun h => h))) har
      (sl4 (by omega) (hE1.slot t1 (fun h => h))) (sl4 (by omega) (hE1.slot t2 (fun h => h))) (sl4 (by omega) h12) (sl4 (by omega) h17) (sl4 (by omega) h18) (sl4 (by omega) h35) (sl4 (by omega) h36) (sl4 (by omega) h46) (sl4 (by omega) h47) (sl4 (by omega) h52) (sl4 (by omega) h53) (sl4 (by omega) h59) (sl4 (by omega) h60) (sl4 (by omega) h75) (sl4 (by omega) h85) (sl4 (by omega) h98) (sl4 (by omega) h99) (sl4 (by omega) h104) (sl4 (by omega) h105) (sl4 (by omega) h111) (sl4 (by omega) h112) (sl4 (by omega) h127) (sl4 (by omega) h132) (sl4 (by omega) h140) (sl4 (by omega) h141) (sl4 (by omega) h142) (sl4 (by omega) h143) (sl4 (by omega) h3)
      (hE4.slot (hE3.slot (hE2.slot h5 (by (try beta_reduce); omega)) (by (try beta_reduce); omega)) (by (try beta_reduce); omega))) fun m' h => ?_
    obtain ⟨P5, acc5, c5, rfl, gr, hE5⟩ := h
    refine Reaches.here (hJ _ ⟨P5, acc5, c5, rfl, .inl ⟨hno, kv, av, by omega, ⟨v1, v2, v3⟩, gr, ?_, ?_⟩⟩)
    · exact hE5.get (hE4.get gv (by (try beta_reduce); omega) (by (try beta_reduce); omega)) (by (try beta_reduce); omega) (by (try beta_reduce); omega)
    · exact Ext.trans hE14 hE5 (S'' := (fun i => i = r)) (N'' := (fun i => i = kv)) (K'' := (fun i => k ≤ i ∧ i < k + 3))
        (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi => by (try beta_reduce); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
        (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
  · have hl1 := hE1.len
    refine Reaches.bind (leave_none o prog gp fp vp ns hb hp cf callers nb ub r raddr out P1 acc1 c1 k i5 x0 x1 x2 x12 x17 x18 x35 x36 x46 x47 x52 x53 x59 x60 x75 x85 x98 x99 x104 x105 x111 x112 x127 x132 x140 x141 x142 x143 x3 x5 ⟨hrk, o1⟩ g0 a0 (hE1.slot hrs (fun h => h)) har h1 h2 h12 h17 h18 h35 h36 h46 h47 h52 h53 h59 h60 h75 h85 h98 h99 h104 h105 h111 h112 h127 h132 h140 h141 h142 h143 h3 h5) fun m' h => ?_
    obtain ⟨P5, acc5, c5, rfl, gr, hE5⟩ := h
    refine Reaches.here (hJ _ ⟨P5, acc5, c5, rfl, .inr ⟨hbad, gr, ?_⟩⟩)
    exact Ext.trans hE1 hE5 (S'' := (fun i => i = r)) (N'' := No) (K'' := (fun i => k ≤ i ∧ i < k + 3))
        (fun i hi h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi => by (try beta_reduce); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))
        (fun i hi hi' h hk => by (try beta_reduce at h hk ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega)) (fun i hi h => by (try beta_reduce at h ⊢); first | omega | (simp only [No, false_or, or_false, not_false_eq_true, false_iff, iff_false] at * <;> omega))

end MiniRust.VGTest.AV0002
