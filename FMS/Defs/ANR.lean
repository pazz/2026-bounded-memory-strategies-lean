module

public import FMS.Defs.Floats
public import FMS.Defs.Induced

/-!
# Approximately normalised distributions and represented profiles

An ANR stores the coefficients, with a positive sum that is close to one at
an index equal to the full row cardinality. Its decoded probabilities divide
by the exact coefficient sum (Section 2). Membership
in `𝒫(u)` means that such an encoding exists. Definition 7.1 requires every
action and update row of the bounded strategy to admit an ANR whose exponents
also fit in `u` bits.

`Game.jointProb` already defines the product `J_σ`. To compare two profiles on
the same memory modes, `profileRdist` takes an explicit equivalence for each
player's memory type, transporting both memory vectors to the second profile.
-/

@[expose] public section

namespace FMS

open scoped ENNReal

variable {X : Type*} [Fintype X]

/-- The exact sum of the coefficients in a row. -/
noncomputable def UFloat.coeffSum {u : ℕ} (a : X → UFloat u) : ℝ := ∑ i, (a i).toReal

/-- A `u`-bit approximately normalised representation of a distribution on `X`. -/
structure ANR (u : ℕ) (X : Type*) [Fintype X] where
  /-- The stored floating-point coefficients. -/
  coeff : X → UFloat u
  sum_pos : 0 < UFloat.coeffSum coeff
  sum_close : UClose u (Fintype.card X) (UFloat.coeffSum coeff) 1

namespace ANR

variable {u : ℕ}

/-- The exact distribution encoded by the ANR. -/
noncomputable def toDistr (a : ANR u X) : Distr X where
  prob i := (a.coeff i).toReal / UFloat.coeffSum a.coeff
  nonneg i := div_nonneg (a.coeff i).toReal_nonneg a.sum_pos.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self a.sum_pos.ne'

/-- The class `𝒫(u)` on the finite index type `X`. -/
def distributions (u : ℕ) : Set (Distr X) := {p | ∃ a : ANR u X, a.toDistr = p}

/-- The exact distribution admits a representation with the stated exponent
width on every coefficient. -/
def HasBoundedRepresentation (u bits : ℕ) (p : Distr X) : Prop :=
  ∃ a : ANR u X, a.toDistr = p ∧ ∀ i, (a.coeff i).HasExponentBits bits

end ANR

variable {k : ℕ} {A Sig : Type*} [Fintype A]

/-- Definition 7.1 for a strategy with memory bound `b`. -/
def FMStrategy.IsUBitRepresented (τ : FMStrategy A Sig) (u b : ℕ) : Prop :=
  τ ∈ boundedStrategies b ∧
    (∀ m s, ANR.HasBoundedRepresentation u u (τ.act m s)) ∧
    (∀ m s a, ANR.HasBoundedRepresentation u u (τ.up m s a))

/-- Definition 7.1 for a profile with memory bounds `b`. -/
def FMProfile.IsUBitRepresented (σ : FMProfile k A Sig) (u : ℕ) (b : Fin k → ℕ) : Prop :=
  ∀ j, (σ j).IsUBitRepresented u (b j)

/-- Definition 7.1's maximum relative distance, taken over common memory
coordinates via `e`. The supremum of an empty family of distances is zero. -/
noncomputable def profileRdist (σ σ' : FMProfile k A Sig)
    (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem) : ℝ≥0∞ :=
  ⨆ (m : ∀ j, (σ j).Mem) (s : Fin k → Sig) (a : Fin k → A) (m' : ∀ j, (σ j).Mem),
    rdist (Game.jointProb σ m s a m')
      (Game.jointProb σ' (fun j => e j (m j)) s a (fun j => e j (m' j)))

private def exampleCoefficients (i : Fin 2) : UFloat 4 :=
  if i = 0 then .positive 8 4 (by decide) (by decide)
  else .positive 9 4 (by decide) (by decide)

private noncomputable def exampleDistr : Distr (Fin 2) where
  prob i := if i = 0 then 8 / 17 else 9 / 17
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_two]

example : exampleDistr ∈ ANR.distributions 4 := by
  have hsum : UFloat.coeffSum exampleCoefficients = 17 / 16 := by
    norm_num [UFloat.coeffSum, Fin.sum_univ_two, exampleCoefficients, UFloat.toReal, zpow_neg]
  refine ⟨⟨exampleCoefficients, ?_, ?_⟩, ?_⟩
  · rw [hsum]
    norm_num
  · rw [hsum]
    refine ⟨by decide, by norm_num, zero_le_one, ?_⟩
    have h : (1 : ℝ) ≤ 17 / 16 := by norm_num
    rw [rdist, min_eq_right h, max_eq_left h]
    have h₁ : (17 : ℝ) / 16 / 1 - 1 ≤ gamma 4 (Fintype.card (Fin 2)) := by
      norm_num [gamma, show (1 : ℤ) - 4 = -3 by decide, zpow_neg]
    simpa only [ite_eq_right one_ne_zero] using ENNReal.ofReal_le_ofReal h₁
  · apply Distr.ext
    intro i
    change (exampleCoefficients i).toReal / UFloat.coeffSum exampleCoefficients = _
    rw [hsum]
    fin_cases i <;> norm_num [exampleCoefficients, UFloat.toReal, exampleDistr, zpow_neg]

end FMS

end
