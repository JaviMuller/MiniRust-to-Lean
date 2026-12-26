import MiniRustStd.Str.EncodeUtf8
import MiniRustStd.Str.InStr
import MiniRustTools.Speed.Seal

/-!
# `str::contains::<char>`, for a character above ASCII and a short string

The character's UTF-8 bytes are searched in the string.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign
open scoped MiniRust.Library.Rules.SliceHas
open scoped MiniRust.Library.Rules.GlobalIn

attribute [local minirust_unfold] int_compare_lt int_compare_eq int_compare_gt
attribute [local minirust_simps] List.drop_eq_nil_of_le Int.natCast_nonneg natCast_lt_zero

/-- **`str::contains(c)`** for a character `c` above ASCII and a string of fewer than 16 bytes at any place of any allocation: whether its
bytes have the encoding of `c` in a row. -/
theorem strContains_wide (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : StrContainsWide.Names) (hb : StrContainsWide.Body prog ns) (hp : StrContainsWide.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kh : Nat) (ph : Int) (hs : List UInt8) (ch : Nat),
      pre.length = k →
      RetSlot pre r raddr 1 1 → LocalAddr raddr 1 1 → LocalAddr x0 1 1 → LocalAddr x1 8 16 → LocalAddr x2 4 4 →
      SliceHas 1 1 pre hs.length hs (some (kh, ph)) → kh ≠ r →
      hs.length < 16 → 128 ≤ ch → ch < 1114112 →
      GlobalIn gp pre r ns.StrInStr.SimdContains.g1 windowsMsg → GlobalIn gp pre r ns.StrInStr.SimdContains.g2 [.Init 1 none] →
      Reaches o (CallExit prog gp fp vp pre r raddr 1 #[.Init (if hasSub (utf8Of ch) hs then 1 else 0) none] cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 1 .Uninit, x0, 1, .Stack, true, ()⟩,
                   ⟨(ptrBytes kh ph ++ (u64Bytes hs.length).toList).toArray, x1, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes ch, x2, 4, .Stack, true, ()⟩])
          acc (callFrame2 (StrContainsWide.str_contains ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  minirust_sealed
    intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kh ph hs ch hk hslot hr h0 h1 h2 hH hhr h16 g3 g4 G1 G2
    subst hk
    minirust_open hb hp
    obtain ⟨b0, hrl, hR, hR'⟩ := hslot.elim1
    have hpha : 0 < ph ∧ ph + (hs.length : Int) < 18446744073709551616 := by
      obtain ⟨na, nal, nkd, nl, nr, -, -, e, -, hNa, -⟩ := hH
      have := hNa.2.1; have := hNa.2.2; omega
    obtain ⟨hph0, hph1⟩ := hpha
    obtain ⟨u2, u4⟩ := utf8Of_length g3
    have hends := utf8Of_ends g3 g4
    have hE := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 => encodeUtf8_any o prog gp fp vp ns.EncodeUtf8 h_EncodeUtf8 p_EncodeUtf8
      pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch
    -- the search, for a haystack longer than the needle or not
    have hC := fun pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn (hk : pre.length = k) (hslot : RetSlot pre r raddr 1 1)
        (hr : LocalAddr raddr 1 1) (h0 : LocalAddr x0 1 1) (h1 : LocalAddr x1 8 16) (h2 : LocalAddr x2 8 16)
        (hn : pre[kn]? = some ⟨(strBytes (utf8Of ch) ++ (List.drop (utf8Of ch).length [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] : Bytes)).toArray, pn, 1, .Stack, true, ()⟩) (ha : LocalAddr pn 1 4)
        (hnr : kn ≠ r) (hH : SliceHas 1 1 pre hs.length hs (some (kh, ph))) (hhr : kh ≠ r)
        (G1 : GlobalIn gp pre r ns.StrInStr.SimdContains.g1 windowsMsg) (G2 : GlobalIn gp pre r ns.StrInStr.SimdContains.g2 [.Init 1 none]) =>
      (have hN : SliceHas 1 1 pre (utf8Of ch).length (utf8Of ch) (some (kn, pn)) :=
          ⟨pn, 1, .Stack, [], (List.drop (utf8Of ch).length [.Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] : Bytes), by simpa using hn, by simp, by simp, by simp, by simpa [show (utf8Of ch).length + (4 - (utf8Of ch).length) = 4 by omega] using ha, by omega⟩
        if hle : hs.length ≤ (utf8Of ch).length then
          strInStr_long o prog gp fp vp ns.StrInStr h_StrInStr p_StrInStr pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn (utf8Of ch) kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr
            (by omega) hle
        else strInStr_mid o prog gp fp vp ns.StrInStr h_StrInStr p_StrInStr pre k r raddr x0 x1 x2 acc cf callers nb ub c out kn pn (utf8Of ch) kh ph hs hk hslot hr h0 h1 h2 hN hnr hH hhr
            u2 u4 hends (by omega) h16 G1 G2)
    generalize utf8Of ch = nd at *
    have h2n' : (2 : Int) ≤ nd.length := by omega
    have hn4' : (nd.length : Int) ≤ 4 := by omega
    have hnz : ¬ nd = [] := by rintro rfl; simp at u2
    have hsl : (strBytes nd).length = nd.length := by simp [strBytes]
    have hsl' : ((strBytes nd).length : Int) = nd.length := by rw [hsl]
    have hHr := hH.ref
    obtain ⟨ha, hal, hkd, hl, HS, hr2, hHs, hHl, hHp, -, hHa, -⟩ := hHr
    subst hHp
    have hb8 : u64Bytes ((hs : List UInt8).length : Int) = #[.Init (UInt8.ofNat (hs : List UInt8).length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    have hn8 : u64Bytes (nd.length : Int) = #[.Init (UInt8.ofNat nd.length) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none,
        .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none, .Init (UInt8.ofNat 0) none] := by minirust_bytes_eq
    simp only [ptrBytes, hb8, hn8, List.toList_toArray, List.cons_append, List.nil_append, i32Bytes_char g4, show u64Bytes 4 = #[.Init 4 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] from rfl] at hC hE ⊢
    obtain ⟨v, hv⟩ : ∃ v, v = (if hasSub nd hs then (1 : UInt8) else 0) := ⟨_, rfl⟩
    have hv1 : Unit → (v = 0 ∨ v = 1) := fun _ => by rw [hv]; split <;> simp
    simp only [← hv] at hC ⊢
    clear hv
    minirust_facts
    simp only [callFrame2, soloMachine, Array.replicate, List.replicate_succ, List.replicate_zero] at ⊢
    minirust_walk_at [EncodeUtf8.methods_encode_utf8] hE entering 3
    minirust_walk_at [StrInStr._str_is_contained_in] hC entering 3
    clear hC
    rcases hv1 () with rfl | rfl
    all_goals
      minirust_walk_to []
      minirust_exit

/-- An ASCII string has no character above ASCII. -/
theorem hasSub_ascii {ch : Nat} (h : 128 ≤ ch) (h' : ch < 1114112) : ∀ {hs : List UInt8}, (∀ b ∈ hs, b.toNat < 128) → hasSub (utf8Of ch) hs = false
  | [], _ => rfl
  | b :: t, hb => by
    rw [hasSub, hasSub_ascii h h' (fun x hx => hb x (List.mem_cons_of_mem _ hx)), Bool.or_false, decide_eq_false_iff_not]
    intro e
    have hd : ∃ c l, utf8Of ch = UInt8.ofNat c :: l ∧ 192 ≤ c ∧ c < 256 := by
      unfold utf8Of; rw [ite_eq_right (by omega)]
      split
      · exact ⟨_, _, rfl, by omega, by omega⟩
      · split
        · exact ⟨_, _, rfl, by omega, by omega⟩
        · exact ⟨_, _, rfl, by omega, by omega⟩
    obtain ⟨c, l, hc, h1, h2⟩ := hd
    rw [hc, List.length_cons, List.take_succ_cons, List.cons.injEq] at e
    have h3 := hb b List.mem_cons_self
    rw [e.1, UInt8.toNat_ofNat'] at h3
    omega

end MiniRust.Library
