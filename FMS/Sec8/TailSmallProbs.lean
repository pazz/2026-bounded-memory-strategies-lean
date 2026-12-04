module

public import FMS.Sec8.TailCorrect
public import FMS.Statements.Sec8.ParityExact

/-!
# Lemma 7.2 for parity payoffs

The proof of Lemma 7.2 (`FMS/Sec7/SmallProbs.lean`) with the parity sentences of Theorem 3.2:
truth, size and matrix bounds of the cleared sentences come from the frozen exact transfer
statements (`parity_transfer_exact_nash_stmt`, `parity_transfer_exact_achieve_stmt`), Lemma 6.5
(`lemma_6_5`, from the BPR hypotheses) gives a small valuation of the existential block, and the
soundness argument at that valuation (`nash_sound_small_with`, `thr_sound_small_with`, with the
tail block correct by `tailBlock_correct`) decodes a witness whose probabilities are
coordinates of that valuation.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

theorem parityNashSentence_eq (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (θ ε : InputNumber) (hb : ∀ i, 0 < b i) :
    G.parityNashSentence b θ ε =
      existsForall (GNash.matrix G b (G.tailBlock .parity b) θ ε hb) :=
  GNash.nashSentenceWith_eq G b _ θ ε hb

theorem parityThresholdSentence_eq (G : GameInput 2 states actions signals rewards entries)
    (b : Fin 2 → ℕ) (θ ε : InputNumber) (hb : ∀ i, 0 < b i) :
    G.parityThresholdSentence b θ ε =
      existsForall (GThr.matrix G b (G.tailBlock .parity b) θ ε hb) :=
  GThr.thresholdSentenceWith_eq G b _ θ ε hb

theorem constantWidth_pos (G : GameInput k states actions signals rewards entries)
    (θ ε : InputNumber) : 1 ≤ G.constantWidth (decisionNumbers θ ε) := by
  change 1 ≤ entries + ((entries + (rewards + 2)) + G.rawWidth (decisionNumbers θ ε))
  omega

theorem existsForall_prefix_pos {e u : ℕ} (M : QFMatrix (e + u)) (he : 1 ≤ e) (hu : 1 ≤ u) :
    ∀ q ∈ (existsForall M).prefixBlocks, 1 ≤ q.2 := by
  intro q hq
  have : (existsForall M).prefixBlocks = [(.ex, e), (.all, u)] := rfl
  rw [this] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem size_clear_existsForall_ge {e u : ℕ} (M : QFMatrix (e + u)) :
    e + u ≤ (existsForall M).clearDenominators.size := by
  have hp : (existsForall M).clearDenominators = .block .ex e
      (Formula.block .all u (.matrix (M.relabel (Fin.cast (by omega))))).clearDenominators :=
    rfl
  rw [hp]
  simp only [Formula.clearDenominators, Formula.size]
  omega

/-- The parity payoff is the tail payoff of kind `parity`. -/
theorem parity_payoff_eq (game : Game k (Fin states) (Fin actions) (Fin signals)) :
    (fun σ j => game.parityPayoff σ j) = TailKind.parity.payoff game := rfl

/-- **Lemma 7.2 for parity payoffs**, `ε`-Nash case. -/
theorem parity_small_probs_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_nash_stmt) (k : ℕ) (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → game.HasNaturalPriorities → 0 ≤ ε.value →
        (∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) σ) →
        ∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) σ ∧
          ∀ j, Statements.positiveProbsAtLeast (σ j)
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b ![ε] + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := hexact k hk
  refine ⟨(1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hnat hε ⟨σ₀, hσ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · exact absurd hσ₀.1 (not_bounded_of_zero hb σ₀)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G b ε
  have hreal := (hcorr game hv hRep hnat hε).mpr ⟨σ₀, hσ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  rw [parityNashSentence_eq G b _ ε hb] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G (.binary 0) ε; simp only [GNash.Ew, GNash.Cw]; omega)
      (by
        simp only [GNash.Uw]
        apply Nat.succ_le_of_lt
        apply Finset.sum_pos (fun _ _ => by simp only [GNash.devW]; omega)
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)) hmb hreal
  obtain ⟨σ, hσ, hvals⟩ := nash_sound_small_with hv (tailBlock_correct htail hv hRep .parity b)
    (tailKind_simInvariant .parity game) hb exv hexv
  refine ⟨σ, hσ, fun j => positiveProbsAtLeast_of_valuesIn (hvals j) (range_small ?_ hsmall)⟩
  set n := G.inputSize b ![ε]
  have hn : G.inputSize b (fun _ : Fin 1 => ε) = n := by
    simp only [n]; congr 1; funext i; fin_cases i; rfl
  rw [hn] at hpS hmb
  set B := Cs * (n + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-- **Lemma 7.2 for parity payoffs**, `ε`-achieving case. -/
theorem parity_small_probs_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_achieve_stmt) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → game.HasNaturalPriorities → 0 ≤ ε.value →
        (∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ) →
        ∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ ∧
          Statements.positiveProbsAtLeast τ
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := hexact
  refine ⟨(1 + 2 * max 2 6 * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hnat hε ⟨τ₀, hτ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · obtain ⟨π, hπ⟩ := hτ₀.1
    exact absurd hπ (not_bounded_of_zero hb _)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G b θ ε
  have hreal := (hcorr game hv hRep hnat hε).mpr ⟨τ₀, hτ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  rw [parityThresholdSentence_eq G b θ ε hb] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G θ ε; simp only [GThr.Ew, GThr.Cw]; omega)
      (by simp only [GThr.Uw]; omega)) hmb hreal
  obtain ⟨τ, hτ, hvals⟩ := thr_sound_small_with hv (tailBlock_correct htail hv hRep .parity b)
    (tailKind_simInvariant .parity game) hb exv hexv
  refine ⟨τ, hτ, positiveProbsAtLeast_of_valuesIn hvals (range_small ?_ hsmall)⟩
  set B := Cs * (G.inputSize b (decisionNumbers θ ε) + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

end FMS.Sec8

end
