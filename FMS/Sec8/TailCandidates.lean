module

public import FMS.Sec8.TailSmallProbs
public import FMS.Sec7.SmallCandidates

/-!
# Lemma 7.5 for parity payoffs

The proof of Lemma 7.5 (`FMS/Sec7/SmallCandidates.lean`) with the parity payoff: Lemma 7.2 for
parity (`parity_small_probs_nash`, `parity_small_probs_achieve`) gives a witness with
probabilities at least `2^{-2^{u₀}}`; rounding to `u` bits changes every parity payoff by at most
`9 N D` (`parity_payoff_close`, from the tail perturbation bound `tail_solan` with component
values in `{0, 1}`, so `C = 1`), and `18 N D ≤ ε` (`rounding_error_bounds`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec7 Finset

section Payoff

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- The parity component value is `0` or `1`. -/
theorem abs_parity_value_le (Gm : Game k S A Sig) (i : Fin k)
    (l : Finset (Fin k → Gm.rewards)) :
    |(if Even (l.sup fun r => ((r i : ℚ).floor).toNat) then (1 : ℝ) else 0)| ≤ 1 := by
  split_ifs <;> simp

/-- **Lemma 7.3 for parity payoffs applied to rounding** (`payoff_close` with `C = 1`). -/
theorem parity_payoff_close {u : ℕ} (hu : 2 ≤ u) (Gm : Game k S A Sig) (b : Fin k → ℕ)
    (ρ ρ' : FMProfile k A Sig) (hρ : ρ ∈ boundedProfiles b)
    (h : ∀ j, ρ' j = ρ j ∨ ρ' j = roundStrat u (ρ j))
    (hsmall : 4 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
      (Sec7.G u ^ (2 * k) - 1) < 1) (i : Fin k) :
    |Gm.parityPayoff ρ' i - Gm.parityPayoff ρ i| ≤
      9 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
        (Sec7.G u ^ (2 * k) - 1) * 1 := by
  choose e he hcl using fun j => exists_stratClose hu (ρ j) (ρ' j) (h j)
  set N := Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j with hN
  set D := Sec7.G u ^ (2 * k) - 1 with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith [one_le_G_pow hu (2 * k)]
  have hd : profileRdist ρ ρ' e ≤ ENNReal.ofReal D := by
    have := profileRdist_le_of_stratClose ρ ρ' e (one_le_G_pow hu 2) hcl
    rwa [← pow_mul] at this
  have hlt : profileRdist ρ ρ' e < ((4 * N : ℕ) : ENNReal)⁻¹ := by
    refine lt_of_le_of_lt hd ?_
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; simp
    · have h4N : (0 : ℝ) < ((4 * N : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h4N,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h4N), inv_eq_one_div, lt_div_iff₀ h4N]
      push_cast
      linarith
  have h73 := tail_solan Gm b ρ ρ' e _ zero_le_one (abs_parity_value_le Gm i) hρ he hlt i
  have hγ : (profileRdist ρ ρ' e).toReal ≤ D := ENNReal.toReal_le_of_le_ofReal hD0 hd
  have hγ' : 9 * (N : ℝ) * (profileRdist ρ ρ' e).toReal * 1 ≤ 9 * (N : ℝ) * D * 1 := by
    gcongr
  exact h73.trans hγ'

end Payoff

/-- **Lemma 7.5 for parity payoffs**, `ε`-Nash case. -/
theorem parity_small_candidates_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_nash_stmt) (k : ℕ) (hk1 : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → game.HasNaturalPriorities →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b ![ε] + 1) ^ e ≤ u →
          (∃ σ : FMProfile k (Fin actions) (Fin signals),
            IsEpsNashWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
              (ε.value : ℝ) σ) →
          ∃ σ : FMProfile k (Fin actions) (Fin signals),
            FMProfile.IsUBitRepresented σ u b ∧
            IsEpsNashWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) σ := by
  obtain ⟨c₀, e₀, h72⟩ := parity_small_probs_nash hQE hS htail hexact k hk1
  refine ⟨c₀ + 2 * k + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hnat hεbin hε u hu
    ⟨σ₀, hσ₀⟩
  obtain ⟨σ, hσ, hp⟩ := h72 states actions signals rewards entries G game b ε hv hRep hnat
    hε.le ⟨σ₀, hσ₀⟩
  set n := G.inputSize b ![ε] with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, -, hnum⟩ := inputSize_bounds G b ![ε]
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 0
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) * 1 * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin, mul_one]
    refine le_trans ?_ ((big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun))
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig le_rfl
  set σ' : FMProfile k (Fin actions) (Fin signals) := fun j => roundStrat u (σ j) with hσ'
  refine ⟨σ', fun j => roundStrat_isUBitRepresented hu2 hK (hσ.1 j) (hp j), ?_⟩
  refine ⟨fun j => roundStrat_mem (hσ.1 j), ?_⟩
  intro σ'' hσ'' j hagree
  have hρ : Function.update σ j (σ'' j) ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = j
    · subst hl; rw [Function.update_self]; exact hσ'' l
    · rw [Function.update_of_ne hl]; exact hσ.1 l
  have h1 := hσ.2 _ hρ j (fun l hl => Function.update_of_ne hl _ _)
  have h2 := parity_payoff_close hu2 game b _ σ'' hρ (fun l => by
    by_cases hl : l = j
    · left; subst hl; rw [Function.update_self]
    · right; rw [Function.update_of_ne hl, hagree l hl]) hsmall j
  have h3 := parity_payoff_close hu2 game b σ σ' hσ.1 (fun l => Or.inr rfl) hsmall j
  simp only [Nat.cast_one, mul_one] at herr h2 h3
  rw [abs_le] at h2 h3
  linarith [h2.2, h3.1]

/-- **Lemma 7.5 for parity payoffs**, `ε`-achieving case: only player 1's strategy is
rounded. -/
theorem parity_small_candidates_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_achieve_stmt) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → game.HasNaturalPriorities →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
            EpsAchievesWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
              (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            τ.IsUBitRepresented u (b 0) ∧
            EpsAchievesWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) (θ.value : ℝ) τ := by
  obtain ⟨c₀, e₀, h72⟩ := parity_small_probs_achieve hQE hS htail hexact
  refine ⟨c₀ + 2 * 2 + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hnat hεbin hε u hu
    ⟨τ₀, hτ₀⟩
  obtain ⟨τ, hτ, hp⟩ := h72 states actions signals rewards entries G game b θ ε hv hRep hnat
    hε.le ⟨τ₀, hτ₀⟩
  set n := G.inputSize b (decisionNumbers θ ε) with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds (k := 2) hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, -, hnum⟩ := inputSize_bounds G b (decisionNumbers θ ε)
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 1
  have hbig : 512 * (2 + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ 2 * ∏ j, b j + 1) * 1 * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin, mul_one]
    refine le_trans ?_ ((big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun))
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig le_rfl
  obtain ⟨π₀, hπ₀⟩ := hτ.1
  refine ⟨roundStrat u τ, roundStrat_isUBitRepresented hu2 hK (hπ₀ 0) hp, ⟨π₀, ?_⟩, ?_⟩
  · intro l
    fin_cases l
    · exact roundStrat_mem (hπ₀ 0)
    · exact hπ₀ 1
  · intro π hπ
    have hmem : ![τ, π] ∈ boundedProfiles b := by
      intro l
      fin_cases l
      · exact hπ 0
      · exact hπ 1
    have h1 := hτ.2 π hmem
    have h2 := parity_payoff_close hu2 game b ![τ, π] ![roundStrat u τ, π] hmem (by
      intro l
      fin_cases l
      · exact Or.inr rfl
      · exact Or.inl rfl) hsmall 0
    simp only [Nat.cast_one, mul_one] at herr h2
    rw [abs_le] at h2
    linarith [h2.1]

end FMS.Sec8

end
