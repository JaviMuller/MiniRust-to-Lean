import AV0029.P1
import AV0029.P2
import AV0029.P3
import AV0029.P4
import AV0029.P5
import AV0029.P6
import AV0029.KMath
/-! The two loops, from their steps. -/
namespace AV0029
open MiniRust MiniRust.Library
set_option linter.unusedVariables false

def dat (D : List Nat) : Bytes := u64Data (D.map Int.ofNat)

theorem dat_length (D : List Nat) : ((dat D).length : Int) = 8 * D.length := by simp [dat, u64Data_length]

theorem dat_split (D : List Nat) (i : Nat) (h : i < D.length) :
    dat D = dat (D.take i) ++ (u64Bytes (D[i] : Int)).toList ++ dat (D.drop (i + 1)) := by
  have := u64Data_split (D.map Int.ofNat) i (by simpa using h)
  simpa [dat, List.map_take, List.map_drop] using this

theorem dat_get (D : List Nat) (i : Nat) (h : i < D.length) (z : Int) (hz : z = i) :
    List.take 8 (List.drop (8 * z).toNat (dat D)) = (u64Bytes (D[i] : Int)).toList := by
  subst hz
  have hl : (dat (D.take i)).length = 8 * i := by
    have := dat_length (D.take i); simp only [List.length_take] at this; omega
  rw [dat_split D i h, List.append_assoc, show (8 * (i : Int)).toNat = (dat (D.take i)).length by omega, List.drop_left,
    show 8 = ((u64Bytes (D[i] : Int)).toList).length from (u64Bytes_toList_length _).symm, List.take_left]

theorem dat_set (D : List Nat) (i : Nat) (h : i < D.length) (v : Nat) (z : Int) (hz : z = i) :
    List.take (8 * z).toNat (dat D) ++ ((u64Bytes (v : Int)).toList ++ List.drop (8 * z + 8).toNat (dat D)) = dat (D.set i v) := by
  subst hz
  have hl : (dat (D.take i)).length = 8 * i := by
    have := dat_length (D.take i); simp only [List.length_take] at this; omega
  have e := u64Data_set (D.map Int.ofNat) i (by simpa using h) v
  have e' : dat (D.set i v) = dat (D.take i) ++ (u64Bytes (v : Int)).toList ++ dat (D.drop (i + 1)) := by
    simp only [dat, List.map_set, List.map_take, List.map_drop]; exact e
  rw [e']
  have h1 : List.take (8 * (i : Int)).toNat (dat D) = dat (D.take i) := by
    rw [dat_split D i h, List.append_assoc, show (8 * (i : Int)).toNat = (dat (D.take i)).length by omega, List.take_left]
  have h2 : List.drop (8 * (i : Int) + 8).toNat (dat D) = dat (D.drop (i + 1)) := by
    conv_lhs => rw [dat_split D i h]
    rw [show (8 * (i : Int) + 8).toNat = (dat (D.take i) ++ (u64Bytes (D[i] : Int)).toList).length by
      rw [List.length_append, u64Bytes_toList_length]; omega, List.drop_left]
  rw [h1, h2, List.append_assoc]

/-- The program's data. -/
structure Dat (C : Ctx) (ws vs : List Nat) (cap : Nat) : Prop where
  n : C.n = ws.length
  cap : C.cap = cap
  dW : C.dW = dat ws
  dV : C.dV = dat vs
  hcap' : C.cap ≤ 1000
  hw : ∀ i (h : i < ws.length), ws[i] ≤ 1000
  hI : Input ws vs

theorem oDepth {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Knap.Names} {C : Ctx} {A : List Allocation} {s : Int} {x : Bool} {d : Bytes}
    {m : Machine BasicMemory} (h : OInv prog gp fp vp ns C A s x d m) : Entry.depth m = C.callers.length + 2 := by
  obtain ⟨M, acc, ch, -, -, -, rfl⟩ := h; rfl

theorem iDepth {prog : Program} {gp : Map GlobalName (ThinPointer BasicProvenance)} {fp : Map FnName (ThinPointer BasicProvenance)}
    {vp : Map VTableName (ThinPointer BasicProvenance)} {ns : Knap.Names} {C : Ctx} {A : List Allocation} {I : Inn} {s c j : Int} {x : Bool} {d : Bytes}
    {m : Machine BasicMemory} (h : IInv prog gp fp vp ns C A I s x c j d m) : Entry.depth m = C.callers.length + 2 := by
  obtain ⟨M, acc, ch, -, -, -, -, rfl⟩ := h; rfl

section
variable (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance)) (ns : Knap.Names)
    (hb : Knap.Body prog ns) (hp : Knap.Ptrs fp ns)
include hb hp

theorem inner_loop (C : Ctx) (hC : C.Ok) (A : List Allocation) (I : Inn) (hI : I.Ok C) (s : Int) (xx : Bool) {ws vs : List Nat} {cap : Nat}
    (hd : Dat C ws vs cap) (c : Nat) (hc : c ≤ cap) (R : Machine BasicMemory → Prop)
    (hR : ∀ D m, Table ws vs cap (c + 1) 0 D → OInv prog gp fp vp ns C A s xx (dat D) m → R m) :
    ∀ (p : Nat × List Nat) (m : Machine BasicMemory),
      (p.1 ≤ ws.length ∧ Table ws vs cap c p.1 p.2 ∧ IInv prog gp fp vp ns C A I s xx c p.1 (dat p.2) m) →
      ReachesF o (C.callers.length + 2) R (fun _ _ => False) m := by
  refine Reaches.cycleEx (d := C.callers.length + 2) (fun (p : Nat × List Nat) m => p.1 ≤ ws.length ∧ Table ws vs cap c p.1 p.2 ∧ IInv prog gp fp vp ns C A I s xx c p.1 (dat p.2) m)
    (fun (p : Nat × List Nat) => ws.length - p.1) ?_ (fun p m h => by rw [iDepth h.2.2]) 
  rintro ⟨i, D⟩ m ⟨hi, hT, hm⟩
  simp only at hi hT hm
  have hn := hd.n
  have hcap := hd.cap
  have hcl : cap ≤ 1000 := by have := hd.hcap'; have := hd.cap; omega
  have hDl := hT.len
  rcases Nat.lt_or_ge i ws.length with h | h
  · have h' : i < vs.length := by have := hd.hI.len; omega
    have hw1 := hd.hw i h
    have hv1 := hd.hI.val i h'
    have hl : ((dat (ws.take i)).length : Int) = 8 * i := by
      rw [dat_length, List.length_take]; omega
    have hl' : ((dat (vs.take i)).length : Int) = 8 * i := by
      rw [dat_length, List.length_take]; omega
    rcases Nat.lt_or_ge c ws[i] with h1 | h1
    · refine inner_skip o prog gp fp vp ns hb hp _ C hC A I hI s xx c i (dat D) m hm (by omega) (by omega) (by omega) (by omega)
        (dat (ws.take i)) (dat (ws.drop (i + 1))) ws[i] (hd.dW.trans (dat_split ws i h)) hl (by omega) (by omega) ?_
      intro m' hm'
      exact .inl ⟨(i + 1, D), ⟨h, hT.skip h h1, by simpa using hm'⟩, by simp only; omega⟩
    · have hx := hT.le hd.hI hc c (by omega)
      have hy := hT.le hd.hI hc (c - ws[i]) (by omega)
      refine inner_take o prog gp fp vp ns hb hp _ C hC A I hI s xx c i (dat D) m hm (by omega) (by omega) (by omega) (by omega)
        (dat (ws.take i)) (dat (ws.drop (i + 1))) ws[i] (hd.dW.trans (dat_split ws i h)) hl (by omega) (by omega)
        (dat (vs.take i)) (dat (vs.drop (i + 1))) vs[i] D[c] D[c - ws[i]] (hd.dV.trans (dat_split vs i h')) hl' (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (dat_get D c (by omega) _ rfl) (dat_get D (c - ws[i]) (by omega) _ (by omega)) ?_
      intro m' hm'
      rw [show max (D[c] : Int) (D[c - ws[i]] + vs[i]) = ((max D[c] (D[c - ws[i]] + vs[i]) : Nat) : Int) by push_cast; rfl,
        dat_set D c (by omega) _ _ rfl] at hm'
      exact .inl ⟨(i + 1, _), ⟨h, hT.take hd.hI (by omega) h h' h1, by simpa using hm'⟩, by simp only; omega⟩
  · obtain rfl : i = ws.length := by omega
    exact inner_exit o prog gp fp vp ns hb hp _ C hC A I hI s xx c _ (dat D) m hm (by omega) (by omega) hn.symm
      fun m' hm' => .inr (hR D m' (hT.next hd.hI) hm')

/-- The range at the head of the outer loop, at capacity `c`. -/
def Rg (cap c : Nat) (s : Int) (x : Bool) : Prop :=
  (c ≤ cap ∧ s = c ∧ x = false) ∨ (c = cap + 1 ∧ ((s = cap ∧ x = true) ∨ (s = c ∧ x = false)))

theorem outer_loop (C : Ctx) (hC : C.Ok) (A : List Allocation) {ws vs : List Nat} {cap : Nat}
    (hd : Dat C ws vs cap) (hs : SliceNop o prog gp fp vp ns.DropVec.ptr_drop_in_place_103)
    (hr8 : Any A C.r C.raddr 8 8) (hra : LocalAddr C.raddr 8 8) (hrk : C.r < C.k) (R : Machine BasicMemory → Prop)
    (hR : ∀ (D : List Nat) (h : cap < D.length) M' acc ch, Table ws vs cap (cap + 1) 0 D → (∀ j, j < C.k → j ≠ C.r → M'[j]? = A[j]?) → C.k ≤ M'.length →
      LiveIn (fun j => j < C.k) 0 M' → M'[C.r]? = some ⟨u64Bytes (D[cap] : Int), C.raddr, 8, .Stack, true, ()⟩ →
      R (soloMachine prog gp fp vp M' acc ({ C.cf with next_block := C.nb, next_stmt := 0 } :: C.callers) C.out ch)) :
    ∀ (p : Nat × List Nat) (m : Machine BasicMemory),
      (p.1 ≤ cap + 1 ∧ Table ws vs cap p.1 0 p.2 ∧ ∃ s x, Rg cap p.1 s x ∧ OInv prog gp fp vp ns C A s x (dat p.2) m) →
      ReachesF o (C.callers.length + 2) R (fun _ _ => False) m := by
  refine Reaches.cycleEx (d := C.callers.length + 2) (fun (p : Nat × List Nat) m => p.1 ≤ cap + 1 ∧ Table ws vs cap p.1 0 p.2 ∧ ∃ s x, Rg cap p.1 s x ∧ OInv prog gp fp vp ns C A s x (dat p.2) m)
    (fun (p : Nat × List Nat) => cap + 1 - p.1) ?_ (fun p m ⟨_, _, _, _, _, h⟩ => by rw [oDepth h])
  rintro ⟨c, D⟩ m ⟨hc, hT, s, x, hg, hm⟩
  simp only at hc hT hg hm
  have hcap := hd.cap
  have hcl : cap ≤ 1000 := by have := hd.hcap'; have := hd.cap; omega
  have hDl := hT.len
  rcases hg with ⟨h1, rfl, rfl⟩ | ⟨rfl, hg⟩
  · have key : ∀ (s' : Int) (x' : Bool), ((c : Int) < C.cap ∧ s' = c + 1 ∧ x' = false) ∨ ((c : Int) = C.cap ∧ s' = C.cap ∧ x' = true) → Rg cap (c + 1) s' x' →
        Reaches o (fun m' => (∃ y : Nat × List Nat, (y.1 ≤ cap + 1 ∧ Table ws vs cap y.1 0 y.2 ∧ ∃ s x, Rg cap y.1 s x ∧ OInv prog gp fp vp ns C A s x (dat y.2) m') ∧
          cap + 1 - y.1 < cap + 1 - c) ∨ R m') (fun _ _ => False) m := by
      intro s' x' hn hg'
      have h2 := outer_step o prog gp fp vp ns hb hp (fun m' => ∃ I : Inn, I.Ok C ∧ IInv prog gp fp vp ns C A I s' x' c 0 (dat D) m') C hC A c s' x' (dat D) m hm
        (by omega) hn fun I m' hI hm' => ⟨I, hI, hm'⟩
      refine Reaches.bind h2 ?_
      rintro m' ⟨I, hI, hm'⟩
      rw [oDepth hm]
      refine inner_loop o prog gp fp vp ns hb hp C hC A I hI s' x' hd c h1 _ ?_ (0, D) m' ⟨by omega, hT, hm'⟩
      intro D' m'' hT' hm''
      exact .inl ⟨(c + 1, D'), ⟨by simp only; omega, hT', s', x', hg', hm''⟩, by simp only; omega⟩
    rcases Nat.lt_or_ge c cap with h3 | h3
    · exact key (c + 1) false (.inl ⟨by omega, rfl, rfl⟩) (.inl ⟨h3, by push_cast; rfl, rfl⟩)
    · exact key C.cap true (.inr ⟨by omega, rfl, rfl⟩) (.inr ⟨by omega, .inl ⟨hcap, rfl⟩⟩)
  · have hx := hT.le (c := cap + 1) hd.hI
    have hy : D[cap]'(by omega) ≤ 1000 * cap := (hT.done cap (by omega) (by omega)).1.le hd.hI
    refine outer_exit o prog gp fp vp ns hb hp _ C hC A s x (dat D) m hm (by omega) (by omega) (by rcases hg with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact .inl h; (right; omega)])
      hs hr8 hra hrk (D[cap]'(by omega)) (by omega) (by omega) (dat_get D cap (by omega) _ hcap) ?_
    intro M' acc ch h1 h2 h3 h4
    exact .inr (hR D (by omega) M' acc ch hT h1 h2 h3 h4)

/-- The whole function, from its call to its return. -/
theorem knap (R : Machine BasicMemory → Prop)
    (A : List Allocation) (k r : Nat) (raddr x0 x1 x2 x3 : Int) (acc : List Access)
    (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory)) (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
    (hk : A.length = k) (h0 : LocalAddr x0 8 8) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 16) (h3 : LocalAddr x3 8 8)
    (kw kv : Nat) (aw av : Int) {ws vs : List Nat} {cap : Nat} (hI : Input ws vs) (hcap : cap ≤ 1000) (hw1 : ∀ i (h : i < ws.length), ws[i] ≤ 1000)
    (hn1 : ws.length < 576460752303423488)
    (hw : A[kw]? = some ⟨(dat ws).toArray, aw, 8, .Heap, true, ()⟩) (haw : LocalAddr aw 8 (dat ws).length)
    (hv : A[kv]? = some ⟨(dat vs).toArray, av, 8, .Heap, true, ()⟩) (hav : LocalAddr av 8 (dat vs).length)
    (hT : TypedBytes (.Int ⟨.Unsigned, 8⟩) (.Int 0) (u64Bytes 0).toList)
    (hz : RefCallTo o prog gp fp vp ns.FromElem.usize_is_zero 8 8 .Bool 1 1 (u64Bytes 0).toList [.Init 1 none])
    (hs : SliceNop o prog gp fp vp ns.DropVec.ptr_drop_in_place_103)
    (hr8 : Any A r raddr 8 8) (hra : LocalAddr raddr 8 8) (hrk : r < k)
    (hR : ∀ (D : List Nat) (h : cap < D.length) M' acc ch, Table ws vs cap (cap + 1) 0 D → (∀ j, j < k → j ≠ r → M'[j]? = A[j]?) → k ≤ M'.length →
      LiveIn (fun j => j < k) 0 M' → M'[r]? = some ⟨u64Bytes (D[cap] : Int), raddr, 8, .Stack, true, ()⟩ →
      R (soloMachine prog gp fp vp M' acc ({ cf with next_block := nb, next_stmt := 0 } :: callers) out ch)) :
    Reaches o R (fun _ _ => False)
      (soloMachine prog gp fp vp
        (A ++ [⟨Array.replicate 8 .Uninit, x0, 8, .Stack, true, ()⟩,
               ⟨(ptrBytes kw aw ++ (u64Bytes ws.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
               ⟨(ptrBytes kv av ++ (u64Bytes ws.length).toList).toArray, x2, 8, .Stack, true, ()⟩,
               ⟨u64Bytes cap, x3, 8, .Stack, true, ()⟩])
        acc ({ func := Knap.translation_solve_knapsack_unbounded ns
               locals := [(⟨0⟩, ⟨x0, some (⟨k⟩, ())⟩), (⟨1⟩, ⟨x1, some (⟨k + 1⟩, ())⟩), (⟨2⟩, ⟨x2, some (⟨k + 2⟩, ())⟩),
                 (⟨3⟩, ⟨x3, some (⟨k + 3⟩, ())⟩)]
               stack_pop_action := .BackToCaller (some nb) ub ⟨raddr, some (⟨r⟩, ())⟩
               next_block := ⟨32⟩, next_stmt := 0, extra := () } :: cf :: callers) out c) := by
  refine Reaches.bind (R := fun m => ∃ C : Ctx, C.Ok ∧ C.k = k ∧ C.r = r ∧ C.raddr = raddr ∧ Dat C ws vs cap ∧ C.nb = nb ∧ C.ub = ub ∧ C.cf = cf ∧ C.callers = callers ∧
      C.out = out ∧ OInv prog gp fp vp ns C A 1 false (dat (List.replicate (cap + 1) 0)) m) ?_ ?_
  · refine start_ok o prog gp fp vp ns hb hp _ A k r raddr x0 x1 x2 x3 acc cf callers nb ub c out hk h0 h1 h2 h3 kw kv aw av (dat ws) (dat vs) ws.length cap
      (by omega) (by omega) hw haw hv hav (dat_length ws) (by rw [dat_length, hI.len]) hT hz (by omega) (by omega) ?_
    intro C m hC e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 hm
    refine ⟨C, hC, e1, e2, e3, ⟨e4, e5, e6, e7, by omega, hw1, hI⟩, e8, e9, e10, e11, e12, ?_⟩
    have e : List.replicate (8 * ((cap : Int) + 1)).toNat (AbstractByte.Init 0 none) = dat (List.replicate (cap + 1) 0) := by
      simp only [dat, List.map_replicate]
      rw [show (8 * ((cap : Int) + 1)).toNat = 8 * (cap + 1) by omega]
      exact (u64Data_zeros (cap + 1)).symm
    rw [← e]; exact hm
  · rintro m' ⟨C, hC, rfl, rfl, rfl, hd, rfl, rfl, rfl, rfl, rfl, hm⟩
    refine ReachesF.floor (outer_loop o prog gp fp vp ns hb hp C hC A hd hs hr8 hra hrk R hR (1, List.replicate (cap + 1) 0) m'
      ⟨by simp only; omega, hd.hI |> Table.start, 1, false, ?_, hm⟩) (Nat.le_refl _)
    rcases Nat.lt_or_ge cap 1 with h | h
    · exact .inr ⟨by simp only; omega, .inr ⟨rfl, rfl⟩⟩
    · exact .inl ⟨h, rfl, rfl⟩
end
end AV0029
