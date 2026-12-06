module

public import FMS.Sec8.MemorylessBits
public import FMS.Sec8.LiminfScale

/-!
# Corollary 8.8: encoding lengths of the rescaled input

Crude bounds on the binary encodings of `x ↦ (x - r_min)/c`:
`r_min` and `r_max` are reward literals (or `0`), `c = max (r_max - r_min) (4ε)`, and every
rescaled number has encoding length linear in those of `x`, the reward literals and `ε`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Liminf

open FMS FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec7 FMS.Sec8.ZeroSum


theorem bitSize_div_le (x y : ℚ) : (InputNumber.binary ((x / y))).bitSize ≤ (InputNumber.binary (x)).bitSize + (InputNumber.binary (y)).bitSize := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [div_zero]
    have : (InputNumber.binary ((0 : ℚ))).bitSize = 3 := by decide
    have := bitSize_binary_eq x
    omega
  have hn : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have h := bitSize_binary_le_of_eq (q := x / y) (x.num * y.den) (x.den * y.num)
    (by have := x.den_ne_zero; exact mul_ne_zero (by exact_mod_cast this) hn)
    (by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      have := x.den_ne_zero; have := y.den_ne_zero
      have : (y.num : ℚ) ≠ 0 := by exact_mod_cast hn
      push_cast
      field_simp)
    (A := x.num.natAbs.size + y.den.size) (B := x.den.size + y.num.natAbs.size)
    (by
      rw [Int.natAbs_mul, pow_add]
      simpa using Nat.mul_lt_mul'' (natAbs_num_lt x) (Nat.lt_size_self y.den))
    (by
      rw [Int.natAbs_mul, pow_add]
      simpa using Nat.mul_lt_mul'' (Nat.lt_size_self x.den) (natAbs_num_lt y))
  simp only [bitSize_binary_eq] at h ⊢
  omega

theorem bitSize_sub_le' (x y : ℚ) : (InputNumber.binary ((x - y))).bitSize ≤ 2 * ((InputNumber.binary (x)).bitSize + (InputNumber.binary (y)).bitSize) := by
  have := bitSize_add_le x (-y)
  rw [bitSize_neg, ← sub_eq_add_neg] at this
  exact this

theorem bitSize_max_le (x y : ℚ) : (InputNumber.binary ((max x y))).bitSize ≤ (InputNumber.binary (x)).bitSize + (InputNumber.binary (y)).bitSize := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem foldl_min_mem {ι : Type*} (h : ι → ℚ) (l : List ι) (init : ℚ) :
    l.foldl (fun m r => min m (h r)) init = init ∨
      ∃ r ∈ l, l.foldl (fun m r => min m (h r)) init = h r := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min init (h x)) with e | ⟨r, hr, e⟩
    · rw [e]
      rcases min_choice init (h x) with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨x, Or.inl rfl, e'⟩
    · exact Or.inr ⟨r, Or.inr hr, e⟩

theorem foldl_max_mem {ι : Type*} (h : ι → ℚ) (l : List ι) (init : ℚ) :
    l.foldl (fun m r => max m (h r)) init = init ∨
      ∃ r ∈ l, l.foldl (fun m r => max m (h r)) init = h r := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max init (h x)) with e | ⟨r, hr, e⟩
    · rw [e]
      rcases max_choice init (h x) with e' | e'
      · exact Or.inl e'
      · exact Or.inr ⟨x, Or.inl rfl, e'⟩
    · exact Or.inr ⟨r, Or.inr hr, e⟩

variable {k states actions signals rewards entries : ℕ}
  (G : GameInput k states actions signals rewards entries)

/-- The extreme reward values are reward values (or `0`). -/
theorem bitSize_minRewardValue {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R) :
    (InputNumber.binary (G.minRewardValue)).bitSize ≤ R + 3 := by
  unfold GameInput.minRewardValue
  split_ifs with h
  · rcases foldl_min_mem (fun r => (G.reward r).value) (List.finRange rewards)
      (G.reward ⟨0, h⟩).value with e | ⟨r, -, e⟩
    · rw [e]; have := hR ⟨0, h⟩; omega
    · rw [e]; have := hR r; omega
  · have : (InputNumber.binary ((0 : ℚ))).bitSize = 3 := by decide
    omega

theorem bitSize_maxRewardValue {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R) :
    (InputNumber.binary (G.maxRewardValue)).bitSize ≤ R + 3 := by
  unfold GameInput.maxRewardValue
  split_ifs with h
  · rcases foldl_max_mem (fun r => (G.reward r).value) (List.finRange rewards)
      (G.reward ⟨0, h⟩).value with e | ⟨r, -, e⟩
    · rw [e]; have := hR ⟨0, h⟩; omega
    · rw [e]; have := hR r; omega
  · have : (InputNumber.binary ((0 : ℚ))).bitSize = 3 := by decide
    omega

theorem bitSize_liminfScale {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R) (ε : ℚ) :
    (InputNumber.binary (G.liminfScale ε)).bitSize ≤ 5 * R + (InputNumber.binary (ε)).bitSize + 30 := by
  unfold GameInput.liminfScale
  have h1 := bitSize_max_le (G.maxRewardValue - G.minRewardValue) (4 * ε)
  have h2 := bitSize_sub_le' G.maxRewardValue G.minRewardValue
  have h3 := bitSize_minRewardValue G hR
  have h4 := bitSize_maxRewardValue G hR
  have h5 := bitSize_natMul_le 4 (by norm_num) ε
  push_cast at h5
  omega

theorem bitSize_liminfMap {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R) (ε x : ℚ) :
    (InputNumber.binary (G.liminfMap ε x)).bitSize ≤ 2 * (InputNumber.binary (x)).bitSize + 7 * R + (InputNumber.binary (ε)).bitSize + 40 := by
  unfold GameInput.liminfMap
  have h1 := bitSize_div_le (x - G.minRewardValue) (G.liminfScale ε)
  have h2 := bitSize_sub_le' x G.minRewardValue
  have h3 := bitSize_minRewardValue G hR
  have h4 := bitSize_liminfScale G hR ε
  omega

theorem bitSize_liminfError {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R) (ε : ℚ) :
    (InputNumber.binary (G.liminfError ε)).bitSize ≤ 5 * R + 2 * (InputNumber.binary (ε)).bitSize + 30 := by
  unfold GameInput.liminfError
  have h1 := bitSize_div_le ε (G.liminfScale ε)
  have h4 := bitSize_liminfScale G hR ε
  omega

theorem gameSize_liminf_le {ε : ℚ} {R : ℕ} (hR : ∀ r, (InputNumber.binary ((G.reward r).value)).bitSize ≤ R)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    (G.liminfInput ε).gameSize ≤ G.gameSize + rewards * (8 * R + (InputNumber.binary (ε)).bitSize + 40) := by
  have hr : ∀ r : Fin rewards,
      ((G.liminfInput ε).reward r).bitSize ≤ (G.reward r).bitSize + (8 * R + (InputNumber.binary (ε)).bitSize + 40) := by
    intro r
    obtain ⟨q, hq⟩ := hrew r
    change (InputNumber.binary (G.liminfMap ε (G.reward r).value)).bitSize ≤ _
    have := bitSize_liminfMap G hR ε (G.reward r).value
    have := hR r
    have e : (G.reward r).bitSize = (InputNumber.binary (G.reward r).value).bitSize := by
      rw [hq]; rfl
    omega
  have hsum : (List.ofFn fun r => ((G.liminfInput ε).reward r).bitSize).sum ≤
      (List.ofFn fun r => (G.reward r).bitSize).sum + rewards * (8 * R + (InputNumber.binary (ε)).bitSize + 40) := by
    rw [List.sum_ofFn, List.sum_ofFn]
    calc _ ≤ ∑ r : Fin rewards, ((G.reward r).bitSize + (8 * R + (InputNumber.binary (ε)).bitSize + 40)) :=
          Finset.sum_le_sum fun r _ => hr r
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  unfold GameInput.gameSize
  have : (G.liminfInput ε).precision = G.precision := rfl
  rw [this]
  change _ + (List.ofFn fun r => ((G.liminfInput ε).reward r).bitSize).sum +
    (List.ofFn fun t => 1 + 2 * (1 + states.size) +
      k * (3 + actions.size + signals.size + rewards.size) + (G.entry t).coeff.bitSize).sum ≤ _
  omega

end FMS.Sec8.Liminf

end
