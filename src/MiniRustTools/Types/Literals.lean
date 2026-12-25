import MiniRustCore.Logic.Call
import MiniRustCore.Values.Pointer

/-!
# Bytes of a known number as variables

Symbolic execution reads and writes literals. A value or a local of which only the number of bytes is known becomes one here: a list (`Bytes.eight`, …), the
bytes of an allocation (`Bytes.eightArray`, …), a return place (`RetSlot.elim2`, `RetSlot.elim32`; the common sizes are in `MiniRustCore/Logic/Call.lean`).
-/

namespace MiniRust

/-- A 2-byte return place (`u16`, `Result<u8, _>`), its bytes variables. -/
theorem RetSlot.elim2 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 2 align) :
    ∃ b0 b1, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1], _, h1, h2 => exact ⟨b0, b1, hr, h1, h2⟩

/-- A 32-byte return place (a pair of slices), its bytes variables. -/
theorem RetSlot.elim32 {pre : List Allocation} {r : Nat} {addr : Int} {align : Nat}
    (h : RetSlot pre r addr 32 align) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, r < pre.length ∧
      pre[r]? = some ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], addr, align, .Stack, true, ()⟩ ∧
      ∀ hr : r < pre.length, pre[r] = ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], addr, align, .Stack, true, ()⟩ := by
  obtain ⟨bs, hs, hr, h1, h2⟩ := h.elim_bytes
  match bs, hs, h1, h2 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _, h1, h2 => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hr, h1, h2⟩

end MiniRust

namespace MiniRust.Library
open MiniRust

theorem Bytes.eight {l : List (AbstractByte BasicProvenance)} (h : l.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, l = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem Bytes.sixteen {l : List (AbstractByte BasicProvenance)} (h : l.length = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩

theorem Bytes.twentyfour {l : List (AbstractByte BasicProvenance)} (h : l.length = 24) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

theorem Bytes.oneArray {d : Array (AbstractByte BasicProvenance)} (h : d.size = 1) :
    ∃ b0, d = #[b0] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0], _ => exact ⟨b0, rfl⟩

theorem Bytes.fourArray {d : Array (AbstractByte BasicProvenance)} (h : d.size = 4) :
    ∃ b0 b1 b2 b3, d = #[b0, b1, b2, b3] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem Bytes.eightArray {d : Array (AbstractByte BasicProvenance)} (h : d.size = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, d = #[b0, b1, b2, b3, b4, b5, b6, b7] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem Bytes.sixteenArray {d : Array (AbstractByte BasicProvenance)} (h : d.size = 16) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, d = #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  obtain ⟨l⟩ := d
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩

end MiniRust.Library
