import MiniRustStd.Bundles.Int
import MiniRustStd.Str.Utf8
import MiniRustTools.Calls.Walk

/-!
# `char::encode_utf8` for a character of 4 bytes

Into a buffer of four bytes in the caller's memory.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`c.encode_utf8(&mut buf)`** for a character of 4 bytes, `buf` a local `[u8; 4]`: the slice of `buf` with the encoding. -/
theorem encodeUtf8_4 (o : Oracle) (prog : Program)
    (gp : Map GlobalName (ThinPointer BasicProvenance))
    (fp : Map FnName (ThinPointer BasicProvenance))
    (vp : Map VTableName (ThinPointer BasicProvenance))
    (ns : EncodeUtf8.Names) (hb : EncodeUtf8.Body prog ns) (hp : EncodeUtf8.Ptrs fp ns) :
    ∀ (pre : List Allocation) (k r : Nat) (raddr x0 x1 x2 : Int) (acc : List Access)
      (cf : StackFrame BasicMemory) (callers : List (StackFrame BasicMemory))
      (nb : BbName) (ub : Option BbName) (c : Nat) (out : String)
      (kb : Nat) (ab : Int) (z0 z1 z2 z3 : AbstractByte BasicProvenance) (ch : Nat),
      pre.length = k →
      RetSlot pre r raddr 16 8 →
      LocalAddr raddr 8 16 →
      LocalAddr x0 8 16 →
      LocalAddr x1 4 4 →
      LocalAddr x2 8 16 →
      pre[kb]? = some ⟨#[z0, z1, z2, z3], ab, 1, .Stack, true, ()⟩ →
      LocalAddr ab 1 4 →
      kb ≠ r →
      65536 ≤ ch →
      ch < 1114112 →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨(strBytes (utf8Of ch) ++ []).toArray, ab, 1, .Stack, true, ()⟩) r raddr 8
          (ptrBytes kb ab ++ (u64Bytes 4).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes ch, x1, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab ++ (u64Bytes 4).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (EncodeUtf8.methods_encode_utf8 ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch hk hslot hr h0 h1 h2 g0 g1 g2 g3 g4
  subst hk
  minirust_open hb hp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hrl, hR, hR'⟩ := hslot.elim16
  have hb1 : (UInt8.ofNat (Int.lor' ((((ch : Int).shiftRight 18) % 4294967296 / 256 * 256 + ((ch : Int).shiftRight 18) % 256) % 64) 240 % 256).toNat) = 240 + UInt8.ofNat (ch / 262144) := by
    rw [shr_nat, red32 (by omega) (by omega), lor_240 (by omega) (by omega)]; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hb2 : (UInt8.ofNat (Int.lor' ((((ch : Int).shiftRight 12) % 4294967296 / 256 * 256 + ((ch : Int).shiftRight 12) % 256) % 64) 128 % 256).toNat) = 128 + UInt8.ofNat (ch / 4096 % 64) := by
    rw [shr_nat, red32 (by omega) (by omega), lor_128 (by omega) (by omega)]; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hb3 : (UInt8.ofNat (Int.lor' ((((ch : Int).shiftRight 6) % 4294967296 / 256 * 256 + ((ch : Int).shiftRight 6) % 256) % 64) 128 % 256).toNat) = 128 + UInt8.ofNat (ch / 64 % 64) := by
    rw [shr_nat, red32 (by omega) (by omega), lor_128 (by omega) (by omega)]; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hb4 : (UInt8.ofNat (Int.lor' ((((ch : Int).shiftRight 0) % 4294967296 / 256 * 256 + ((ch : Int).shiftRight 0) % 256) % 64) 128 % 256).toNat) = 128 + UInt8.ofNat (ch % 64) := by
    rw [shr_nat, red32 (by omega) (by omega), lor_128 (by omega) (by omega)]; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hd1 : UInt8.ofNat (240 + (ch : Int) / 262144).toNat = 240 + UInt8.ofNat (ch / 262144) := by
    apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hd2 : UInt8.ofNat (128 + (ch : Int) / 4096 % 64).toNat = 128 + UInt8.ofNat (ch / 4096 % 64) := by
    apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hd3 : UInt8.ofNat (128 + (ch : Int) / 64 % 64).toNat = 128 + UInt8.ofNat (ch / 64 % 64) := by
    apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hd4 : UInt8.ofNat (128 + (ch : Int) % 64).toNat = 128 + UInt8.ofNat (ch % 64) := by
    apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat, UInt8.toNat_add, UInt8.toNat_ofNat']; omega
  have hu : utf8Of ch = [240 + .ofNat (ch / 262144), 128 + .ofNat (ch / 4096 % 64), 128 + .ofNat (ch / 64 % 64), 128 + .ofNat (ch % 64)] := by
    unfold utf8Of; repeat (first | rw [if_neg (by omega)] | rw [if_pos (by omega)])
    simp only [UInt8.ofNat_add]; rfl
  have hl : u64Bytes 4 = #[.Init 4 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none, .Init 0 none] := rfl
  rw [hu, hl]
  minirust_facts
  simp only [strBytes] at ⊢
  simp only [callFrame0, callFrame1, callFrame2, soloMachine, optU64Bytes, optI64Bytes, u64Bytes, i64Bytes, i64LE, i32Bytes, byteOf, ptrBytes, Array.replicate, List.replicate_succ, List.replicate_zero, List.append_toArray, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toList_toArray, List.append_assoc] at ⊢
  minirust_walk_to_block 2 0
  minirust_walk_to []
  all_goals
    try simp only [hb1, hb2, hb3, hb4, hd1, hd2, hd3, hd4]
    minirust_exit

#print axioms encodeUtf8_4

end MiniRust.Library
