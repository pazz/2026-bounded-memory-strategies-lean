module

public import FMS.Sec8.ZeroSumValue
public import FMS.Defs.Applications.OneSidedSearch

/-!
# Encoding lengths for Corollary 8.7(2)

Crude linear bounds on the binary encodings used by the one-sided searches in the
proof of Corollary 8.7(2): sums and small integer multiples of binary rationals, the
tolerance `δ = memorylessDelta ε`, the value estimate `z` of the nested Corollary 8.6 run, and
the game size of the rescaled input `G.memorylessInput ε`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec7

theorem four_le_bitSize (q : ℚ) (hq : q ≠ 0) : 4 ≤ (InputNumber.binary q).bitSize := by
  rw [bitSize_binary_eq]
  have h1 : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
  have h2 : 0 < q.den := q.den_pos
  have := Nat.size_pos.mpr h1
  have := Nat.size_pos.mpr h2
  omega

theorem bitSize_add_le (x y : ℚ) :
    (InputNumber.binary (x + y)).bitSize ≤
      2 * ((InputNumber.binary x).bitSize + (InputNumber.binary y).bitSize) := by
  have hx := natAbs_num_lt x
  have hy := natAbs_num_lt y
  have hdx := Nat.lt_size_self x.den
  have hdy := Nat.lt_size_self y.den
  set A := x.num.natAbs.size
  set B := y.num.natAbs.size
  set C := x.den.size
  set D := y.den.size
  have h := bitSize_binary_le_of_eq (q := x + y) (x.num * y.den + y.num * x.den) (x.den * y.den)
    (by have := x.den_ne_zero; have := y.den_ne_zero; positivity)
    (by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      have := x.den_ne_zero; have := y.den_ne_zero
      push_cast
      field_simp)
    (A := A + B + C + D + 1) (B := C + D)
    (by
      have e1 : (x.num * y.den).natAbs < 2 ^ (A + D) := by
        rw [Int.natAbs_mul, pow_add]
        simpa using Nat.mul_lt_mul'' hx hdy
      have e2 : (y.num * x.den).natAbs < 2 ^ (B + C) := by
        rw [Int.natAbs_mul, pow_add]
        simpa using Nat.mul_lt_mul'' hy hdx
      have e3 := Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
      have e4 : 2 ^ (A + D) ≤ 2 ^ (A + B + C + D) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e5 : 2 ^ (B + C) ≤ 2 ^ (A + B + C + D) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega)
    (by
      rw [Int.natAbs_mul, pow_add]
      simpa using Nat.mul_lt_mul'' hdx hdy)
  simp only [bitSize_binary_eq] at h ⊢
  omega

theorem bitSize_neg (x : ℚ) :
    (InputNumber.binary (-x)).bitSize = (InputNumber.binary x).bitSize := by
  simp [bitSize_binary_eq]

theorem bitSize_natMul_le (n : ℕ) (hn : n < 32) (q : ℚ) :
    (InputNumber.binary (n * q)).bitSize ≤ (InputNumber.binary q).bitSize + 5 := by
  have h := bitSize_binary_le_of_eq (q := n * q) (n * q.num) q.den
    (by exact_mod_cast q.den_ne_zero)
    (by conv_lhs => rw [← Rat.num_div_den q]
        push_cast; ring)
    (A := q.num.natAbs.size + 5) (B := q.den.size)
    (by
      rw [Int.natAbs_mul, pow_add]
      have := natAbs_num_lt q
      simp only [Int.natAbs_natCast]
      have : n < 2 ^ 5 := by norm_num; omega
      calc n * q.num.natAbs < 2 ^ 5 * 2 ^ q.num.natAbs.size := by
            rcases Nat.eq_zero_or_pos q.num.natAbs with h0 | h0
            · rw [h0]; simp
            · exact Nat.mul_lt_mul'' this (natAbs_num_lt q)
        _ = _ := by ring)
    (den_lt q)
  simp only [bitSize_binary_eq] at h ⊢
  omega

/-! ### The tolerance -/

theorem memorylessScale_pos {ε : ℚ} : 0 < memorylessScale ε := by
  unfold memorylessScale; have := le_max_left 1 ε; linarith

theorem memorylessScale_ge_four {ε : ℚ} : 4 ≤ memorylessScale ε := by
  unfold memorylessScale; have := le_max_left 1 ε; linarith

theorem memorylessTarget_mul {ε : ℚ} : memorylessTarget ε * memorylessScale ε = ε := by
  unfold memorylessTarget
  rw [div_mul_cancel₀ _ memorylessScale_pos.ne']

theorem memorylessDelta_eq {ε : ℚ} : memorylessTarget ε = 16 * memorylessDelta ε := by
  unfold memorylessDelta; ring

theorem memorylessTarget_pos {ε : ℚ} (hε : 0 < ε) : 0 < memorylessTarget ε := by
  unfold memorylessTarget; exact div_pos hε memorylessScale_pos

theorem memorylessTarget_le {ε : ℚ} (_hε : 0 < ε) : memorylessTarget ε ≤ 1 / 4 := by
  unfold memorylessTarget memorylessScale
  rw [div_le_iff₀ (by have := le_max_left 1 ε; linarith)]
  have := le_max_right 1 ε
  linarith

theorem memorylessDelta_pos {ε : ℚ} (hε : 0 < ε) : 0 < memorylessDelta ε := by
  unfold memorylessDelta; have := memorylessTarget_pos hε; positivity

theorem memorylessDelta_le {ε : ℚ} (hε : 0 < ε) : memorylessDelta ε ≤ 1 / 64 := by
  unfold memorylessDelta; have := memorylessTarget_le hε; linarith

theorem bitSize_memorylessDelta {ε : ℚ} (hε : 0 < ε) :
    (InputNumber.binary (memorylessDelta ε)).bitSize ≤ (InputNumber.binary ε).bitSize + 10 := by
  unfold memorylessDelta memorylessTarget memorylessScale
  rcases le_total ε 1 with h | h
  · rw [max_eq_left h]
    have hb := bitSize_binary_le_of_eq (q := ε / (4 * 1) / 16) ε.num (64 * ε.den)
      (by have := ε.den_ne_zero; omega)
      (by conv_lhs => rw [← Rat.num_div_den ε]
          push_cast; ring)
      (A := ε.num.natAbs.size) (B := ε.den.size + 6) (natAbs_num_lt ε)
      (by
        have := Nat.lt_size_self ε.den
        rw [pow_add]
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        have : (64 : ℤ).natAbs = 64 := rfl
        rw [this]; omega)
    simp only [bitSize_binary_eq] at hb ⊢
    omega
  · rw [max_eq_right h]
    have he : ε / (4 * ε) / 16 = (1 : ℤ) / (64 : ℤ) := by
      have : ε ≠ 0 := hε.ne'
      push_cast; field_simp; ring
    have hb := bitSize_binary_le_of_eq (q := ε / (4 * ε) / 16) 1 64 (by norm_num) he
      (A := 1) (B := 7) (by norm_num) (by norm_num)
    omega

theorem zeroSumDelta_memoryless {ε : ℚ} (hε : 0 < ε) :
    zeroSumDelta (memorylessDelta ε) = memorylessDelta ε / 8 := by
  unfold zeroSumDelta
  rw [min_eq_left (by have := memorylessDelta_le hε; linarith)]

/-! ### The value estimate -/

theorem bitSize_value_floorTo_le {t : ℕ} {w : ℚ} {ℓ : ℕ} (hw : |w| ≤ 2 ^ ℓ + 1) :
    (InputNumber.binary (ApproxDyadic.floorTo t w).value).bitSize ≤ ℓ + 2 * t + 5 := by
  have h0 := bitSize_valueOutput_le (δ := 1 / 2 ^ t) (ℓ := ℓ) hw
  have ht : valueOutputBits (1 / 2 ^ t) = t := by
    unfold valueOutputBits
    simp only [one_div, inv_inv]
    have h1 : ApproxPrecision.ceilLog₂ ((2 : ℚ) ^ t) ≤ t := ceilLog₂_le le_rfl
    have h2 := le_two_pow_ceilLog₂ ((2 : ℚ) ^ t)
    have h3 : t ≤ ApproxPrecision.ceilLog₂ ((2 : ℚ) ^ t) := by
      by_contra hc
      push Not at hc
      have : (2 : ℚ) ^ ApproxPrecision.ceilLog₂ ((2 : ℚ) ^ t) < 2 ^ t :=
        pow_lt_pow_right₀ (by norm_num) hc
      linarith
    omega
  rw [valueOutput, ht] at h0
  unfold ApproxDyadic.bitSize at h0
  set n := (ApproxDyadic.floorTo t w).numerator
  have hb := bitSize_binary_le_of_eq (q := (ApproxDyadic.floorTo t w).value) n ((2 : ℤ) ^ t)
    (by positivity) (by simp [ApproxDyadic.value, n, ApproxDyadic.floorTo])
    (A := n.natAbs.size) (B := t + 1) (Nat.lt_size_self _)
    (by
      rw [Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  change 2 + n.natAbs.size + (ApproxDyadic.floorTo t w).fractionalBits ≤ _ at h0
  have : (ApproxDyadic.floorTo t w).fractionalBits = t := rfl
  omega

/-! ### The rescaled input -/

theorem bitSize_div_memorylessScale (q ε : ℚ) (hε : 0 < ε) :
    (InputNumber.binary (q / memorylessScale ε)).bitSize ≤
      (InputNumber.binary q).bitSize + (InputNumber.binary ε).bitSize + 4 := by
  set m := max 1 ε with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmb : (InputNumber.binary m).bitSize ≤ (InputNumber.binary ε).bitSize := by
    rcases le_total ε 1 with h | h
    · rw [hm, max_eq_left h]
      have := four_le_bitSize ε hε.ne'
      have : (InputNumber.binary 1).bitSize = 4 := by decide
      omega
    · rw [hm, max_eq_right h]
  have hn : 0 < m.num := Rat.num_pos.mpr hm0
  have hb := bitSize_binary_le_of_eq (q := q / (4 * m)) (q.num * m.den)
    (q.den * (4 * m.num)) (by have := q.den_ne_zero; positivity)
    (by
      conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den m]
      have := q.den_ne_zero; have := m.den_ne_zero
      have : (m.num : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp)
    (A := q.num.natAbs.size + m.den.size) (B := q.den.size + 2 + m.num.natAbs.size)
    (by
      rw [Int.natAbs_mul, pow_add]
      simpa using Nat.mul_lt_mul'' (natAbs_num_lt q) (Nat.lt_size_self m.den))
    (by
      rw [Int.natAbs_mul, Int.natAbs_mul, pow_add, pow_add]
      have h1 := Nat.lt_size_self q.den
      have h2 := natAbs_num_lt m
      simp only [Int.natAbs_natCast]
      have : (4 : ℤ).natAbs = 2 ^ 2 := rfl
      rw [this, ← mul_assoc]
      exact Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) h2)
  unfold memorylessScale
  rw [← hm]
  simp only [bitSize_binary_eq] at hb hmb ⊢
  omega

variable {k states actions signals rewards entries : ℕ}

theorem gameSize_memoryless_le (G : GameInput k states actions signals rewards entries) {ε : ℚ}
    (hε : 0 < ε) (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    (G.memorylessInput ε).gameSize ≤
      G.gameSize + rewards * ((InputNumber.binary ε).bitSize + 4) := by
  have hr : ∀ r : Fin rewards,
      ((G.memorylessInput ε).reward r).bitSize ≤
        (G.reward r).bitSize + ((InputNumber.binary ε).bitSize + 4) := by
    intro r
    obtain ⟨q, hq⟩ := hrew r
    change (InputNumber.binary ((G.reward r).value / memorylessScale ε)).bitSize ≤ _
    rw [hq]
    have := bitSize_div_memorylessScale q ε hε
    simp only [InputNumber.value]
    omega
  have hsum : (List.ofFn fun r => ((G.memorylessInput ε).reward r).bitSize).sum ≤
      (List.ofFn fun r => (G.reward r).bitSize).sum +
        rewards * ((InputNumber.binary ε).bitSize + 4) := by
    rw [List.sum_ofFn, List.sum_ofFn]
    calc _ ≤ ∑ r : Fin rewards, ((G.reward r).bitSize + ((InputNumber.binary ε).bitSize + 4)) :=
          Finset.sum_le_sum fun r _ => hr r
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  unfold GameInput.gameSize
  have : (G.memorylessInput ε).precision = G.precision := rfl
  rw [this]
  change _ + (List.ofFn fun r => ((G.memorylessInput ε).reward r).bitSize).sum +
    (List.ofFn fun t => 1 + 2 * (1 + states.size) +
      k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize).sum ≤ _
  omega

end FMS.Sec8.ZeroSum

end
