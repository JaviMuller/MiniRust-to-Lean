import MiniRustStd.Str.EncodeUtf8Two
import MiniRustStd.Str.EncodeUtf8Three
import MiniRustStd.Str.EncodeUtf8Four

/-!
# `char::encode_utf8` for a character above ASCII

Into a buffer of four bytes in the caller's memory.
-/

namespace MiniRust.Library
open MiniRust

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped MiniRust.Simps.Field MiniRust.Simps.Sublist MiniRust.Simps.VecLayout MiniRust.Simps.ElemAlign

/-- **`c.encode_utf8(&mut buf)`** for a character of 2 to 4 bytes, `buf` a local `[u8; 4]`: the slice of `buf` with the encoding. -/
theorem encodeUtf8_any (o : Oracle) (prog : Program)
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
      128 ≤ ch →
      ch < 1114112 →
      Reaches o (CallExit prog gp fp vp (pre.set kb ⟨(strBytes (utf8Of ch) ++ [z0, z1, z2, z3].drop (utf8Of ch).length).toArray, ab, 1, .Stack, true, ()⟩) r raddr 8
          (ptrBytes kb ab ++ (u64Bytes (utf8Of ch).length).toList).toArray cf callers nb out)
        (fun (_ : Outcome) (_ : Machine BasicMemory) => False)
        (soloMachine prog gp fp vp
          (pre ++ [⟨Array.replicate 16 .Uninit, x0, 8, .Stack, true, ()⟩,
                   ⟨i32Bytes ch, x1, 4, .Stack, true, ()⟩,
                   ⟨(ptrBytes kb ab ++ (u64Bytes 4).toList).toArray, x2, 8, .Stack, true, ()⟩])
          acc (callFrame2 (EncodeUtf8.methods_encode_utf8 ns) 3 k x0 x1 x2 nb ub r raddr :: cf :: callers) out c) := by
  intro pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch hk hslot hr h0 h1 h2 g0 g1 g2 g3 g4
  have hu : (ch < 2048 ∧ (utf8Of ch).length = 2) ∨ (2048 ≤ ch ∧ ch < 65536 ∧ (utf8Of ch).length = 3) ∨ (65536 ≤ ch ∧ (utf8Of ch).length = 4) := by
    unfold utf8Of; rw [ite_eq_right (by omega)]
    split
    · exact .inl ⟨by omega, rfl⟩
    · split
      · exact .inr (.inl ⟨by omega, by omega, rfl⟩)
      · exact .inr (.inr ⟨by omega, rfl⟩)
  rcases hu with ⟨h, hl⟩ | ⟨h, h', hl⟩ | ⟨h, hl⟩ <;> rw [hl]
  · exact encodeUtf8_2 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch hk hslot hr h0 h1 h2 g0 g1 g2 g3 h
  · exact encodeUtf8_3 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch hk hslot hr h0 h1 h2 g0 g1 g2 h h'
  · exact encodeUtf8_4 o prog gp fp vp ns hb hp pre k r raddr x0 x1 x2 acc cf callers nb ub c out kb ab z0 z1 z2 z3 ch hk hslot hr h0 h1 h2 g0 g1 g2 h g4

end MiniRust.Library
