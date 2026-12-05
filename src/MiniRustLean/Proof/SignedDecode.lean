import MiniRustLean.Proof.SimpSet

/-!
# Signed integer decode in one rewrite

Loading a signed integer whose bytes encode a symbolic value `v` (the bytes `encodeInt` produces,
`UInt8.ofNat ((v % 2^N).toNat / 256^k % 256)`) used to be decoded byte by byte: `simp` asked the
`omega` simprocs about every byte piece and about the sign of the top byte. With many address
facts in the context (a loop over a slice: dozens of allocations), each such `omega` call took
over a second, and one load of an `i64` over 100 s (`docs/PERFORMANCE.md`, 2026-12-05).

For each width (1, 2, 4, 8, 16 bytes: every signed Rust integer, and signed enum discriminants):
* `decode_signedN_emod` (a pre-rewrite, `↓`): the whole `Endianness.decode` fold over those bytes
  is `if 2^(N-1) ≤ v % 2^N then v % 2^N - 2^N else v % 2^N`, with no hypothesis;
* `signedN_emod_of_bounds`: that is `v` when `v` fits in the signed type.
(The unsigned decode already collapses without `omega`: `reduceIntByteRecompose`.)
-/

namespace MiniRust
/-- The signed decode of the byte of `v % 2^8` (an `i8`; see the module doc). -/
theorem decode_signed8_emod (v : Int) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat ((v % 256).toNat)).toNat
        then ((UInt8.ofNat ((v % 256).toNat)).toNat : Int) - 256
        else ((UInt8.ofNat ((v % 256).toNat)).toNat : Int))
      [] =
    if 128 ≤ v % 256 then v % 256 - 256 else v % 256 := by
  have h0 : 0 ≤ v % 256 := Int.emod_nonneg _ (by decide)
  have h1 : v % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  generalize v % 256 = y at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast, UInt8.toNat_ofNat', List.foldl_nil, Nat.mod_eq_of_lt (by omega : n < 256)]
  split <;> split <;> omega

/-- `decode_signed8_emod` of a value that fits in an `i8` is the value. -/
theorem signed8_emod_of_bounds (v : Int) (h0 : -128 ≤ v) (h1 : v < 128) :
    (if 128 ≤ v % 256 then v % 256 - 256 else v % 256) = v := by
  split <;> omega

/-- The signed decode of the 2 bytes of `v % 2^16` (see the module doc). -/
theorem decode_signed16_emod (v : Int) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat ((v % 65536).toNat / 256)).toNat
        then ((UInt8.ofNat ((v % 65536).toNat / 256)).toNat : Int) - 256
        else ((UInt8.ofNat ((v % 65536).toNat / 256)).toNat : Int))
      [UInt8.ofNat ((v % 65536).toNat % 256)] =
    if 32768 ≤ v % 65536 then v % 65536 - 65536 else v % 65536 := by
  have h0 : 0 ≤ v % 65536 := Int.emod_nonneg _ (by decide)
  have h1 : v % 65536 < 65536 := Int.emod_lt_of_pos _ (by decide)
  generalize v % 65536 = y at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 65536 := by omega
  have lvl : ∀ c : Nat, 0 < c → n / (c * 256) * 256 + n / c % 256 = n / c := by
    intro c _
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod' (n / c) 256
  have etop : n / 256 % 256 = n / 256 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))

  have l0 : n / 256 * 256 + n % 256 = n := Nat.div_add_mod' n 256
  simp only [Int.toNat_natCast, UInt8.toNat_ofNat', List.foldl_cons, List.foldl_nil, Nat.reduceMul,
    Nat.mod_mod, etop] at *
  generalize n / 256 = q1 at *
  have b0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize n % 256 = r0 at *
  split <;> split <;> omega

/-- `decode_signed16_emod` of a value that fits in an `i16` is the value. -/
theorem signed16_emod_of_bounds (v : Int) (h0 : -32768 ≤ v) (h1 : v < 32768) :
    (if 32768 ≤ v % 65536 then v % 65536 - 65536 else v % 65536) = v := by
  split <;> omega

/-- The signed decode of the 4 bytes of `v % 2^32` (see the module doc). -/
theorem decode_signed32_emod (v : Int) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat ((v % 4294967296).toNat / 16777216)).toNat
        then ((UInt8.ofNat ((v % 4294967296).toNat / 16777216)).toNat : Int) - 256
        else ((UInt8.ofNat ((v % 4294967296).toNat / 16777216)).toNat : Int))
      [UInt8.ofNat ((v % 4294967296).toNat / 65536 % 256),
       UInt8.ofNat ((v % 4294967296).toNat / 256 % 256),
       UInt8.ofNat ((v % 4294967296).toNat % 256)] =
    if 2147483648 ≤ v % 4294967296 then v % 4294967296 - 4294967296 else v % 4294967296 := by
  have h0 : 0 ≤ v % 4294967296 := Int.emod_nonneg _ (by decide)
  have h1 : v % 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  generalize v % 4294967296 = y at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 4294967296 := by omega
  have lvl : ∀ c : Nat, 0 < c → n / (c * 256) * 256 + n / c % 256 = n / c := by
    intro c _
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod' (n / c) 256
  have etop : n / 16777216 % 256 = n / 16777216 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  have l2 := lvl 65536 (by decide)
  have l1 := lvl 256 (by decide)
  have l0 : n / 256 * 256 + n % 256 = n := Nat.div_add_mod' n 256
  simp only [Int.toNat_natCast, UInt8.toNat_ofNat', List.foldl_cons, List.foldl_nil, Nat.reduceMul,
    Nat.mod_mod, etop] at *
  generalize n / 16777216 = q3 at *
  generalize n / 65536 = q2 at *
  generalize n / 256 = q1 at *
  have b2 : q2 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b1 : q1 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize q2 % 256 = r2 at *
  generalize q1 % 256 = r1 at *
  generalize n % 256 = r0 at *
  split <;> split <;> omega

/-- `decode_signed32_emod` of a value that fits in an `i32` is the value. -/
theorem signed32_emod_of_bounds (v : Int) (h0 : -2147483648 ≤ v) (h1 : v < 2147483648) :
    (if 2147483648 ≤ v % 4294967296 then v % 4294967296 - 4294967296 else v % 4294967296) = v := by
  split <;> omega

/-- The signed decode of the 8 bytes of `v % 2^64` (see the module doc). -/
theorem decode_signed64_emod (v : Int) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat ((v % 18446744073709551616).toNat / 72057594037927936)).toNat
        then ((UInt8.ofNat ((v % 18446744073709551616).toNat / 72057594037927936)).toNat : Int) - 256
        else ((UInt8.ofNat ((v % 18446744073709551616).toNat / 72057594037927936)).toNat : Int))
      [UInt8.ofNat ((v % 18446744073709551616).toNat / 281474976710656 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat / 1099511627776 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat / 4294967296 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat / 16777216 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat / 65536 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat / 256 % 256),
       UInt8.ofNat ((v % 18446744073709551616).toNat % 256)] =
    if 9223372036854775808 ≤ v % 18446744073709551616 then v % 18446744073709551616 - 18446744073709551616 else v % 18446744073709551616 := by
  have h0 : 0 ≤ v % 18446744073709551616 := Int.emod_nonneg _ (by decide)
  have h1 : v % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos _ (by decide)
  generalize v % 18446744073709551616 = y at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 18446744073709551616 := by omega
  have lvl : ∀ c : Nat, 0 < c → n / (c * 256) * 256 + n / c % 256 = n / c := by
    intro c _
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod' (n / c) 256
  have etop : n / 72057594037927936 % 256 = n / 72057594037927936 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  have l6 := lvl 281474976710656 (by decide)
  have l5 := lvl 1099511627776 (by decide)
  have l4 := lvl 4294967296 (by decide)
  have l3 := lvl 16777216 (by decide)
  have l2 := lvl 65536 (by decide)
  have l1 := lvl 256 (by decide)
  have l0 : n / 256 * 256 + n % 256 = n := Nat.div_add_mod' n 256
  simp only [Int.toNat_natCast, UInt8.toNat_ofNat', List.foldl_cons, List.foldl_nil, Nat.reduceMul,
    Nat.mod_mod, etop] at *
  generalize n / 72057594037927936 = q7 at *
  generalize n / 281474976710656 = q6 at *
  generalize n / 1099511627776 = q5 at *
  generalize n / 4294967296 = q4 at *
  generalize n / 16777216 = q3 at *
  generalize n / 65536 = q2 at *
  generalize n / 256 = q1 at *
  have b6 : q6 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b5 : q5 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b4 : q4 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b3 : q3 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b2 : q2 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b1 : q1 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize q6 % 256 = r6 at *
  generalize q5 % 256 = r5 at *
  generalize q4 % 256 = r4 at *
  generalize q3 % 256 = r3 at *
  generalize q2 % 256 = r2 at *
  generalize q1 % 256 = r1 at *
  generalize n % 256 = r0 at *
  split <;> split <;> omega

/-- `decode_signed64_emod` of a value that fits in an `i64` is the value. -/
theorem signed64_emod_of_bounds (v : Int) (h0 : -9223372036854775808 ≤ v) (h1 : v < 9223372036854775808) :
    (if 9223372036854775808 ≤ v % 18446744073709551616 then v % 18446744073709551616 - 18446744073709551616 else v % 18446744073709551616) = v := by
  split <;> omega

/-- The signed decode of the 16 bytes of `v % 2^128` (see the module doc). -/
theorem decode_signed128_emod (v : Int) :
    List.foldl (fun acc (b : UInt8) => acc * 256 + (b.toNat : Int))
      (if 128 ≤ (UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 1329227995784915872903807060280344576)).toNat
        then ((UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 1329227995784915872903807060280344576)).toNat : Int) - 256
        else ((UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 1329227995784915872903807060280344576)).toNat : Int))
      [UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 5192296858534827628530496329220096 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 20282409603651670423947251286016 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 79228162514264337593543950336 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 309485009821345068724781056 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 1208925819614629174706176 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 4722366482869645213696 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 18446744073709551616 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 72057594037927936 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 281474976710656 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 1099511627776 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 4294967296 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 16777216 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 65536 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat / 256 % 256),
       UInt8.ofNat ((v % 340282366920938463463374607431768211456).toNat % 256)] =
    if 170141183460469231731687303715884105728 ≤ v % 340282366920938463463374607431768211456 then v % 340282366920938463463374607431768211456 - 340282366920938463463374607431768211456 else v % 340282366920938463463374607431768211456 := by
  have h0 : 0 ≤ v % 340282366920938463463374607431768211456 := Int.emod_nonneg _ (by decide)
  have h1 : v % 340282366920938463463374607431768211456 < 340282366920938463463374607431768211456 := Int.emod_lt_of_pos _ (by decide)
  generalize v % 340282366920938463463374607431768211456 = y at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 340282366920938463463374607431768211456 := by omega
  have lvl : ∀ c : Nat, 0 < c → n / (c * 256) * 256 + n / c % 256 = n / c := by
    intro c _
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod' (n / c) 256
  have etop : n / 1329227995784915872903807060280344576 % 256 = n / 1329227995784915872903807060280344576 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  have l14 := lvl 5192296858534827628530496329220096 (by decide)
  have l13 := lvl 20282409603651670423947251286016 (by decide)
  have l12 := lvl 79228162514264337593543950336 (by decide)
  have l11 := lvl 309485009821345068724781056 (by decide)
  have l10 := lvl 1208925819614629174706176 (by decide)
  have l9 := lvl 4722366482869645213696 (by decide)
  have l8 := lvl 18446744073709551616 (by decide)
  have l7 := lvl 72057594037927936 (by decide)
  have l6 := lvl 281474976710656 (by decide)
  have l5 := lvl 1099511627776 (by decide)
  have l4 := lvl 4294967296 (by decide)
  have l3 := lvl 16777216 (by decide)
  have l2 := lvl 65536 (by decide)
  have l1 := lvl 256 (by decide)
  have l0 : n / 256 * 256 + n % 256 = n := Nat.div_add_mod' n 256
  simp only [Int.toNat_natCast, UInt8.toNat_ofNat', List.foldl_cons, List.foldl_nil, Nat.reduceMul,
    Nat.mod_mod, etop] at *
  generalize n / 1329227995784915872903807060280344576 = q15 at *
  generalize n / 5192296858534827628530496329220096 = q14 at *
  generalize n / 20282409603651670423947251286016 = q13 at *
  generalize n / 79228162514264337593543950336 = q12 at *
  generalize n / 309485009821345068724781056 = q11 at *
  generalize n / 1208925819614629174706176 = q10 at *
  generalize n / 4722366482869645213696 = q9 at *
  generalize n / 18446744073709551616 = q8 at *
  generalize n / 72057594037927936 = q7 at *
  generalize n / 281474976710656 = q6 at *
  generalize n / 1099511627776 = q5 at *
  generalize n / 4294967296 = q4 at *
  generalize n / 16777216 = q3 at *
  generalize n / 65536 = q2 at *
  generalize n / 256 = q1 at *
  have b14 : q14 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b13 : q13 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b12 : q12 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b11 : q11 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b10 : q10 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b9 : q9 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b8 : q8 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b7 : q7 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b6 : q6 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b5 : q5 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b4 : q4 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b3 : q3 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b2 : q2 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b1 : q1 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b0 : n % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize q14 % 256 = r14 at *
  generalize q13 % 256 = r13 at *
  generalize q12 % 256 = r12 at *
  generalize q11 % 256 = r11 at *
  generalize q10 % 256 = r10 at *
  generalize q9 % 256 = r9 at *
  generalize q8 % 256 = r8 at *
  generalize q7 % 256 = r7 at *
  generalize q6 % 256 = r6 at *
  generalize q5 % 256 = r5 at *
  generalize q4 % 256 = r4 at *
  generalize q3 % 256 = r3 at *
  generalize q2 % 256 = r2 at *
  generalize q1 % 256 = r1 at *
  generalize n % 256 = r0 at *
  split <;> split <;> omega

/-- `decode_signed128_emod` of a value that fits in an `i128` is the value. -/
theorem signed128_emod_of_bounds (v : Int) (h0 : -170141183460469231731687303715884105728 ≤ v) (h1 : v < 170141183460469231731687303715884105728) :
    (if 170141183460469231731687303715884105728 ≤ v % 340282366920938463463374607431768211456 then v % 340282366920938463463374607431768211456 - 340282366920938463463374607431768211456 else v % 340282366920938463463374607431768211456) = v := by
  split <;> omega

attribute [minirust_simps ↓] decode_signed8_emod decode_signed16_emod decode_signed32_emod decode_signed64_emod
  decode_signed128_emod
attribute [minirust_simps] signed8_emod_of_bounds signed16_emod_of_bounds signed32_emod_of_bounds signed64_emod_of_bounds
  signed128_emod_of_bounds

end MiniRust
