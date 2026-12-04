module

public import FMS.Sec8.BlockBestResponse
public import FMS.Sec8.TailCorrect
public import FMS.Sec8.TailBlockSize
public import FMS.Sec8.TailCandidates

/-!
# Lemma 7.6 for parity payoffs

The response formula of Lemma 7.6 with the tail block (`FMS/Sec8/BlockBestResponse.lean`): the
tail block is correct (`tailBlock_correct`), simulation invariant (`tailKind_simInvariant`), and
within the size bounds of the mean-payoff block (`tail_uniformBounds`, from
`degree_tailPayoffConstraints` and `qshape_tailPayoffConstraints`). The rounding step uses the
parity perturbation bound with `C = 1` (`parity_payoff_close`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

theorem tailWitnessWidth_le {N R M : ℕ} (hM : 1 ≤ M) (hN : N ≤ M) (hR : R ≤ M) :
    tailWitnessWidth N R ≤ 7 * M ^ 3 := by
  unfold tailWitnessWidth
  have hs : closureRounds N ≤ M := closureRounds_le hM hN hR
  have h1 : N * N * R ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul hN hN) hR
  have h2 : (closureRounds N + 1) * (N * N) ≤ (M + 1) * (M * M) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul hN hN)
  have h3 : N * R ≤ M * M := Nat.mul_le_mul hN hR
  have e1 : M * M * M = M ^ 3 := by ring
  have e2 : (M + 1) * (M * M) = M ^ 3 + M ^ 2 := by ring
  have e3 : M * M = M ^ 2 := by ring
  have e4 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega)
  have e5 : M ≤ M ^ 2 := by nlinarith
  omega

/-- The tail block is within the size bounds of the mean-payoff block. -/
theorem tail_uniformBounds (G : GameInput k states actions signals rewards entries)
    (kind : TailKind) (b : Fin k → ℕ) : GBR.UniformBounds G b (G.tailBlock kind b) := by
  intro extra numbers
  set N := GameInput.stateCount (states := states) (signals := signals) b
  set n := G.inputSize b numbers
  set M := n + N + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hgame : k + states + actions + signals + rewards + entries ≤ G.gameSize := by
    unfold GameInput.gameSize; omega
  have hin : G.gameSize ≤ n := by simp only [n]; unfold GameInput.inputSize; omega
  have hR : rewards ≤ M := by omega
  have hE : entries ≤ M := by omega
  have hk : k ≤ M := by omega
  have hN : N ≤ M := by omega
  have e35 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact (tailWitnessWidth_le hM hN hR).trans (by omega)
  · intro n' extra' numbers' hb i xI yI wI cI
    exact degree_tailPayoffConstraints G kind numbers' b hb i xI yI wI cI
  · intro n' extra' numbers' hb i xI yI wI cI
    exact (qshape_tailPayoffConstraints G hM hR hE hk kind numbers' b hb i hN xI yI wI cI).trans
      (by omega)

/-- **Lemma 7.6 for parity payoffs**: with the parity payoff in place of the mean payoff, the
statement of `lemma_7_6_stmt` (without the binary-reward premise, as `C = 1`). -/
theorem parity_best_response (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt) (k : ℕ) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.parityPayoff ρ l + θ.value) →
      0 < ε →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < game.parityPayoff (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                t - ε < game.parityPayoff (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), game.parityPayoff (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                game.parityPayoff (Function.update σ i τ) j < t + ε) := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  refine ⟨(4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) * (22000000 * 5 ^ 35) *
    5 ^ (35 * (2 * k + 6)) + 2 * k + 16, 35 * (2 * k + 6) + 1, ?_⟩
  intro states actions signals rewards entries G game b u i j σ θ t ε hv hRep hσ ht hε u' hu'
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
      if up then t < game.parityPayoff (Function.update σ i τ) j
      else game.parityPayoff (Function.update σ i τ) j < t) →
      ∃ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b i) ∧
        (if up then t - ε < game.parityPayoff (Function.update σ i τ) j
        else game.parityPayoff (Function.update σ i τ) j < t + ε) := by
    rintro up ⟨τ, hτ, hcmp⟩
    have hb : ∀ l, 0 < b l := by
      by_contra hb
      refine not_bounded_of_zero hb (Function.update σ i τ) fun l => ?_
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    obtain ⟨τ', hτ', hpos, hcmp'⟩ :=
      GBR.exists_small_response (pay := TailKind.parity.payoff game) hF hv
        (tailBlock_correct htail hv hRep .parity b) (tailKind_simInvariant .parity game)
        (tail_uniformBounds G .parity b) hb u i j σ θ t hσ ht up hτ hcmp
    refine ⟨roundStrat u' τ', roundStrat_isUBitRepresented hu2 hK hτ' hpos, ?_⟩
    have hmem : Function.update σ i τ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have h2 := parity_payoff_close hu2 game b _ (Function.update σ i (roundStrat u' τ')) hmem
      (fun l => by
        by_cases hl : l = i
        · subst hl; right; simp
        · left; simp [Function.update_of_ne hl]) hsmall j
    simp only [mul_one] at h2
    rw [abs_le] at h2
    change if up then t < game.parityPayoff (Function.update σ i τ') j
      else game.parityPayoff (Function.update σ i τ') j < t at hcmp'
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp' ⊢
      linarith [h2.2]
    · simp only [↓reduceIte] at hcmp' ⊢
      linarith [h2.1]
  exact ⟨key true, key false⟩

end FMS.Sec8

end
