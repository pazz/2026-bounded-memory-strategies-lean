module

public import FMS.Defs.ReachabilityInput
public import FMS.Statements.Sec4.Irredundant

/-!
# Coefficients and thresholds for the simple irredundancy reduction

The initial row of the simple arena has equal coefficients. `uniformCoeff` supplies
such a coefficient at precision two, so normalisation gives the uniform distribution
exactly. `irLower` and `irUpper` are the binary rational endpoints of the gap.
-/

@[expose] public section

namespace FMS

open FOR.ExFOR Statements.IrredundantLB

/-! ## Generic facts -/

theorem RowTable.card_index {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A]
    (tab : RowTable k S A Sig) :
    Fintype.card tab.Index = ∑ s, ∑ a, tab.len s a := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp

namespace FOR.ExFOR

/-- The power-of-two coefficient `2 · 2^(-size r) = 2^(1 - size r)` of a uniform row over `r`
outcomes, at precision `2`. -/
def uniformCoeff (r : ℕ) : ANRCoeff := .positive 2 (r.size : ℤ)

theorem uniformCoeff_value (r : ℕ) :
    (uniformCoeff r).number.value = 2 * (2 : ℚ) ^ (-(r.size : ℤ)) := by
  simp [uniformCoeff, ANRCoeff.number, InputNumber.value]

theorem uniformCoeff_value_pos (r : ℕ) : 0 < (uniformCoeff r).number.value := by
  rw [uniformCoeff_value]
  positivity

end FOR.ExFOR

/-- `x ∈ [1, 2]` is `(2, t)`-close to `1` for `t ≥ 1`. -/
theorem uclose_two_of_mem_Icc {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    UClose 2 t x 1 := by
  refine ⟨le_rfl, by linarith, zero_le_one, ?_⟩
  have hmin : min x 1 = 1 := min_eq_right h1
  have hmax : max x 1 = x := max_eq_left h1
  unfold rdist
  rw [hmin, hmax, ite_eq_right one_ne_zero, div_one]
  apply ENNReal.ofReal_le_ofReal
  have hg : gamma 2 t = 2 ^ t - 1 := by
    unfold gamma
    norm_num
  rw [hg]
  have : (2 : ℝ) ≤ 2 ^ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
  linarith

/-! ## The row table of `G_φ` -/

namespace IrredundantInput

variable {n m k : ℕ}

/-- Numbering of the signals of `G_φ`. -/
noncomputable def irSigEquiv (n m : ℕ) : IRSig n m ≃ Fin (Fintype.card (IRSig n m)) :=
  Fintype.equivFin _

/-- The lower threshold `l = p - η = 1/(2m) - 1/(m·2^(m+1))` of the reduction. -/
def irLower (m : ℕ) : ℚ := 1 / (2 * m) - 1 / (m * 2 ^ (m + 1))

/-- The upper threshold `u = p = 1/(2m)` of the reduction. -/
def irUpper (m : ℕ) : ℚ := 1 / (2 * m)

/-- `l` as a real number, in the form of the frozen Theorem 3.5 statements. -/
theorem irLower_cast (m : ℕ) :
    ((irLower m : ℚ) : ℝ) = 1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) := by
  simp [irLower]

/-- `u` as a real number, in the form of the frozen Theorem 3.5 statements. -/
theorem irUpper_cast (m : ℕ) : ((irUpper m : ℚ) : ℝ) = 1 / (2 * m) := by
  simp [irUpper]

/-! ## The encoding is valid and represents `G_φ` -/

/-- The uniform image of `f` is the normalised table of `r` equal coefficients. -/
theorem uniformImage_eq_normalised {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) (c : ℚ) (hc : 0 < c) (o : X) :
    uniformImage f o = (((∑ j with f j = o, c) / ∑ _j : Fin r, c : ℚ) : ℝ) := by
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  change (∑ i, if f i = o then (1 / r : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end IrredundantInput

end FMS

end
