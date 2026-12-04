module

public import FMS.Sec8.TailBestResponse
public import FMS.Sec8.ParityExact
public import FMS.Sec8.TailFormula

/-!
# Lemmas 7.2, 7.5 and 7.6 for liminf payoffs (Corollary 8.8)

The parity versions (`FMS/Sec8/TailSmallProbs.lean`, `TailCandidates.lean`,
`TailBestResponse.lean`) with the liminf payoff. The exact transfer is
`liminf_transfer_exact_achieve` (`FMS/Sec8/ParityExact.lean`). The rounding step uses the
tail perturbation bound `tail_solan` with `C = 1`, which holds when every reward has absolute
value at most `1` (`abs_liminf_value_le`): Corollary 8.8 first rescales the rewards into `[0,1]`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

section Payoff

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- The liminf component value is a reward or `0`, so it is bounded by `1` when the rewards are. -/
theorem abs_liminf_value_le (Gm : Game k S A Sig) (hR : ∀ q ∈ Gm.rewards, |q| ≤ 1) (i : Fin k)
    (l : Finset (Fin k → Gm.rewards)) :
    |sInf ((fun r : Fin k → Gm.rewards => ((r i : ℚ) : ℝ)) '' ↑l)| ≤ 1 := by
  rcases (Set.image (fun r : Fin k → Gm.rewards => ((r i : ℚ) : ℝ)) (l : Set _)).eq_empty_or_nonempty
    with h | h
  · rw [h, Real.sInf_empty]; simp
  · obtain ⟨r, -, hr⟩ := h.csInf_mem ((l.finite_toSet).image _)
    rw [← hr]
    have := hR _ (r i).2
    change |((r i : ℚ) : ℝ)| ≤ 1
    rw [← Rat.cast_abs]
    exact_mod_cast this

/-- **Lemma 7.3 for liminf payoffs applied to rounding** (`payoff_close` with `C = 1`). -/
theorem liminf_payoff_close {u : ℕ} (hu : 2 ≤ u) (Gm : Game k S A Sig)
    (hR : ∀ q ∈ Gm.rewards, |q| ≤ 1) (b : Fin k → ℕ)
    (ρ ρ' : FMProfile k A Sig) (hρ : ρ ∈ boundedProfiles b)
    (h : ∀ j, ρ' j = ρ j ∨ ρ' j = roundStrat u (ρ j))
    (hsmall : 4 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
      (Sec7.G u ^ (2 * k) - 1) < 1) (i : Fin k) :
    |Gm.liminfPayoff ρ' i - Gm.liminfPayoff ρ i| ≤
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
  have h73 := tail_solan Gm b ρ ρ' e _ zero_le_one (abs_liminf_value_le Gm hR i) hρ he hlt i
  have hγ : (profileRdist ρ ρ' e).toReal ≤ D := ENNReal.toReal_le_of_le_ofReal hD0 hd
  have hγ' : 9 * (N : ℝ) * (profileRdist ρ ρ' e).toReal * 1 ≤ 9 * (N : ℝ) * D * 1 := by
    gcongr
  exact h73.trans hγ'

end Payoff

variable {k states actions signals rewards entries : ℕ}

theorem liminfThresholdSentence_eq (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) (hb : ∀ i, 0 < b i) :
    G.liminfThresholdSentence b θ ε =
      existsForall (GThr.matrix G b (G.tailBlock .liminf b) θ ε hb) :=
  GThr.thresholdSentenceWith_eq G b _ θ ε hb

/-- The liminf payoff is the tail payoff of kind `liminf`. -/
theorem liminf_payoff_eq (game : Game k (Fin states) (Fin actions) (Fin signals)) :
    (fun σ j => game.liminfPayoff σ j) = TailKind.liminf.payoff game := rfl

/-- **Lemma 7.2 for liminf payoffs**, `ε`-achieving case. -/
theorem liminf_small_probs_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        (∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ) →
        ∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ ∧
          Statements.positiveProbsAtLeast τ
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := liminf_transfer_exact_achieve
  refine ⟨(1 + 2 * max 2 6 * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hε ⟨τ₀, hτ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · obtain ⟨π, hπ⟩ := hτ₀.1
    exact absurd hπ (not_bounded_of_zero hb _)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G b θ ε
  have hreal := (hcorr game hv hRep hε).mpr ⟨τ₀, hτ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  rw [liminfThresholdSentence_eq G b θ ε hb] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G θ ε; simp only [GThr.Ew, GThr.Cw]; omega)
      (by simp only [GThr.Uw]; omega)) hmb hreal
  obtain ⟨τ, hτ, hvals⟩ := thr_sound_small_with hv (tailBlock_correct tail_payoff_formula hv hRep
    .liminf b) (tailKind_simInvariant .liminf game) hb exv hexv
  refine ⟨τ, hτ, positiveProbsAtLeast_of_valuesIn hvals (range_small ?_ hsmall)⟩
  set B := Cs * (G.inputSize b (decisionNumbers θ ε) + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-- **Lemma 7.5 for liminf payoffs**, `ε`-achieving case: only player 1's strategy is
rounded. -/
theorem liminf_small_candidates_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → (∀ q ∈ game.rewards, |q| ≤ 1) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
            EpsAchievesWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
              (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            τ.IsUBitRepresented u (b 0) ∧
            EpsAchievesWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) (θ.value : ℝ) τ := by
  obtain ⟨c₀, e₀, h72⟩ := liminf_small_probs_achieve hQE hS
  refine ⟨c₀ + 2 * 2 + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hR hεbin hε u hu
    ⟨τ₀, hτ₀⟩
  obtain ⟨τ, hτ, hp⟩ := h72 states actions signals rewards entries G game b θ ε hv hRep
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
    have h2 := liminf_payoff_close hu2 game hR b ![τ, π] ![roundStrat u τ, π] hmem (by
      intro l
      fin_cases l
      · exact Or.inr rfl
      · exact Or.inl rfl) hsmall 0
    simp only [Nat.cast_one, mul_one] at herr h2
    rw [abs_le] at h2
    linarith [h2.1]


/-- **Lemma 7.6 for liminf payoffs**: with the liminf payoff in place of the mean payoff, the
statement of `lemma_7_6_stmt` (without the binary-reward premise, as `C = 1`). -/
theorem liminf_best_response (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (k : ℕ) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game → (∀ q ∈ game.rewards, |q| ≤ 1) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.liminfPayoff ρ l + θ.value) →
      0 < ε →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < game.liminfPayoff (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                t - ε < game.liminfPayoff (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), game.liminfPayoff (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                game.liminfPayoff (Function.update σ i τ) j < t + ε) := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  refine ⟨(4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) * (22000000 * 5 ^ 35) *
    5 ^ (35 * (2 * k + 6)) + 2 * k + 16, 35 * (2 * k + 6) + 1, ?_⟩
  intro states actions signals rewards entries G game b u i j σ θ t ε hv hRep hR hσ ht hε u' hu'
  obtain ⟨hu₀, hun⟩ := BestResponse.threshold_arith hu'
  have hexp : BestResponse.smallExp k CF (G.inputSize b ![θ]) u + 3 ≤ u' := hu₀
  have hu2 : 2 ≤ u' := by omega
  have hK := exponent_room hexp
  obtain ⟨hk, hs, hsig, hbn, -, -⟩ := inputSize_bounds G b ![θ]
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) *
        1 * 2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) ≤ 2 ^ u' := by
    simp only [Fintype.card_fin, mul_one]
    have h1 := big_bound b hk hs hsig hbn
    calc 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) *
          2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊)
        ≤ 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ G.inputSize b ![θ] *
          2 ^ G.inputSize b ![θ] * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ := by
          rw [pow_add]
          have := Nat.one_le_two_pow (n := G.inputSize b ![θ])
          calc _ = 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 1 *
                2 ^ G.inputSize b ![θ] * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ := by ring
            _ ≤ _ := by gcongr
      _ ≤ 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ]) * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ u' := Nat.pow_le_pow_right (by norm_num) hun
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds
    (BestResponse.one_le_mul_two_pow_ceil hε (G.inputSize b ![θ])) hu2 hbig le_rfl
  simp only [Nat.cast_one, mul_one] at herr
  have key : ∀ up : Bool, (∃ τ ∈ boundedStrategies (b i),
      if up then t < game.liminfPayoff (Function.update σ i τ) j
      else game.liminfPayoff (Function.update σ i τ) j < t) →
      ∃ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b i) ∧
        (if up then t - ε < game.liminfPayoff (Function.update σ i τ) j
        else game.liminfPayoff (Function.update σ i τ) j < t + ε) := by
    rintro up ⟨τ, hτ, hcmp⟩
    have hb : ∀ l, 0 < b l := by
      by_contra hb
      refine not_bounded_of_zero hb (Function.update σ i τ) fun l => ?_
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    obtain ⟨τ', hτ', hpos, hcmp'⟩ :=
      GBR.exists_small_response (pay := TailKind.liminf.payoff game) hF hv
        (tailBlock_correct tail_payoff_formula hv hRep .liminf b) (tailKind_simInvariant .liminf game)
        (tail_uniformBounds G .liminf b) hb u i j σ θ t hσ ht up hτ hcmp
    refine ⟨roundStrat u' τ', roundStrat_isUBitRepresented hu2 hK hτ' hpos, ?_⟩
    have hmem : Function.update σ i τ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have h2 := liminf_payoff_close hu2 game hR b _ (Function.update σ i (roundStrat u' τ')) hmem
      (fun l => by
        by_cases hl : l = i
        · subst hl; right; simp
        · left; simp [Function.update_of_ne hl]) hsmall j
    simp only [mul_one] at h2
    rw [abs_le] at h2
    change if up then t < game.liminfPayoff (Function.update σ i τ') j
      else game.liminfPayoff (Function.update σ i τ') j < t at hcmp'
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp' ⊢
      linarith [h2.2]
    · simp only [↓reduceIte] at hcmp' ⊢
      linarith [h2.1]
  exact ⟨key true, key false⟩

end FMS.Sec8

end
