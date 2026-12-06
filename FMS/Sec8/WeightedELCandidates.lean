module

public import FMS.Sec8.WeightedELExact
public import FMS.Sec8.BlockResponseSize
public import FMS.Sec8.TailApprox
public import FMS.Sec8.TailSmallProbs
public import FMS.Sec7.SmallCandidates

@[expose] public section

namespace FMS.Sec8.WeightedELCandidates

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

section Rounding

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- Rounding estimates for any bounded rational component values. -/
theorem payoff_close {u : ℕ} (hu : 2 ≤ u) (Gm : Game k S A Sig)
    (value : Fin k → Finset (Fin k → Gm.rewards) → ℚ) {C : ℝ}
    (hC0 : 0 ≤ C) (hR : ∀ j l, |(value j l : ℝ)| ≤ C)
    (b : Fin k → ℕ) (ρ ρ' : FMProfile k A Sig) (hρ : ρ ∈ boundedProfiles b)
    (h : ∀ j, ρ' j = ρ j ∨ ρ' j = roundStrat u (ρ j))
    (hsmall : 4 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
      (Sec7.G u ^ (2 * k) - 1) < 1) (i : Fin k) :
    |Gm.tailPayoff ρ' i (fun l => (value i l : ℝ)) -
      Gm.tailPayoff ρ i (fun l => (value i l : ℝ))| ≤
      9 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
        (Sec7.G u ^ (2 * k) - 1) * C := by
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
  have h73 := tail_solan Gm b ρ ρ' e _ hC0 (hR i) hρ he hlt i
  have hγ : (profileRdist ρ ρ' e).toReal ≤ D := ENNReal.toReal_le_of_le_ofReal hD0 hd
  have hγ' : 9 * (N : ℝ) * (profileRdist ρ ρ' e).toReal * C ≤ 9 * (N : ℝ) * D * C := by
    gcongr
  exact h73.trans hγ'

end Rounding

variable {k states actions signals rewards entries : ℕ}

abbrev length (cond : Fin k → WELCondition) : ℕ := ∑ j, (cond j).size

noncomputable abbrev pay (game : Game k (Fin states) (Fin actions) (Fin signals))
    (cond : Fin k → WELCondition) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) : ℝ :=
  game.welPayoff σ j (cond j)

private theorem absWeightSum_le_power (C : WELCondition) : C.absWeightSum ≤ (2 : ℝ) ^ C.size := by
  cases C with
  | mk terms =>
    change (((terms.map fun t => |t.1|).sum : ℚ) : ℝ) ≤
      (2 : ℝ) ^ (terms.map fun t => ratBits t.1 + t.2.bitSize ratBits).sum
    induction terms with
    | nil => norm_num
    | cons t terms ih =>
      have ht : (1 : ℕ) ≤ t.2.bitSize ratBits := by
        cases t.2 <;> simp [LabelFormula.bitSize] <;> omega
      have hweight := abs_value_le_two_pow (.binary t.1) ⟨_, rfl⟩
      change |(t.1 : ℝ)| ≤ 2 ^ ratBits t.1 at hweight
      have hpow : 2 * (2 : ℝ) ^ ratBits t.1 ≤ 2 ^ (ratBits t.1 + t.2.bitSize ratBits) := by
        rw [pow_add]
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) ht
        simp only [pow_one] at this
        nlinarith [show (0 : ℝ) ≤ 2 ^ ratBits t.1 by positivity]
      have hx : 1 ≤ (2 : ℝ) ^ (terms.map fun t => ratBits t.1 + t.2.bitSize ratBits).sum :=
        one_le_pow₀ (by norm_num)
      have hy : 1 ≤ (2 : ℝ) ^ (ratBits t.1 + t.2.bitSize ratBits) := one_le_pow₀ (by norm_num)
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_abs, pow_add] at ⊢
      rw [← pow_add (2 : ℝ) (ratBits t.1) (t.2.bitSize ratBits)]
      have ha2 : (2 : ℝ) ≤ 2 ^ (ratBits t.1 + t.2.bitSize ratBits) :=
        (by linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := ratBits t.1)] :
          (2 : ℝ) ≤ 2 * 2 ^ ratBits t.1).trans hpow
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show 0 ≤ (2 : ℝ) ^ (ratBits t.1 + t.2.bitSize ratBits) - 1 by linarith)]

private theorem value_le_power (game : Game k (Fin states) (Fin actions) (Fin signals))
    (cond : Fin k → WELCondition) {n : ℕ} (hn : length cond ≤ n) :
    ∀ j l, |(game.welValue j (cond j) l : ℝ)| ≤ ((2 ^ n : ℕ) : ℝ) := by
  intro j l
  have hsize : (cond j).size ≤ length cond :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (cond i).size) (Finset.mem_univ j)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact (by
    exact_mod_cast (cond j).abs_valueQ_le (game.infLabels j l) :
    |(game.welValue j (cond j) l : ℝ)| ≤ ((cond j).absWeightSum : ℝ)).trans
      ((absWeightSum_le_power (cond j)).trans (pow_le_pow_right₀ (by norm_num) (hsize.trans hn)))

theorem small_probs_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (cond : Fin k → WELCondition) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        (∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
            (ε.value : ℝ) σ) →
        ∃ σ : FMProfile k (Fin actions) (Fin signals),
          IsEpsNashWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
            (ε.value : ℝ) σ ∧
          ∀ j, Statements.positiveProbsAtLeast (σ j)
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b ![ε] + length cond + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := wel_transfer_exact_nash k hk
  refine ⟨(1 + 2 * max 2 (max 3 (2 * k + 2)) * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game cond b ε hv hRep hε ⟨σ₀, hσ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · exact absurd hσ₀.1 (not_bounded_of_zero hb σ₀)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G cond b ε
  have hreal := (hcorr game hv hRep hε).mpr ⟨σ₀, hσ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  have heq : G.welNashSentence cond b (.binary 0) ε =
      existsForall (GNash.matrix G b (G.welBlock cond b) (.binary 0) ε hb) :=
    GNash.nashSentenceWith_eq G b _ _ ε hb
  rw [heq] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G (.binary 0) ε; simp only [GNash.Ew, GNash.Cw]; omega)
      (by
        simp only [GNash.Uw]
        apply Nat.succ_le_of_lt
        apply Finset.sum_pos (fun _ _ => by simp only [GNash.devW]; omega)
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)) hmb hreal
  obtain ⟨σ, hσ, hvals⟩ := nash_sound_small_with hv
    (welBlock_correct hv hRep cond b) (wel_simInvariant game cond) hb
    exv hexv
  refine ⟨σ, hσ, fun j => positiveProbsAtLeast_of_valuesIn (hvals j) (range_small ?_ hsmall)⟩
  set n := G.inputSize b ![ε]
  have hn : G.inputSize b (fun _ : Fin 1 => ε) = n := by
    congr 1; funext i; fin_cases i; rfl
  rw [hn] at hpS hmb
  set B := Cs * (n + length cond + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-- **Lemma 7.2 for tail payoffs**, `ε`-achieving case. -/
theorem small_probs_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (cond : Fin 2 → WELCondition) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        (∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ) →
        ∃ τ : FMStrategy (Fin actions) (Fin signals),
          EpsAchievesWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
            (ε.value : ℝ) (θ.value : ℝ) τ ∧
          Statements.positiveProbsAtLeast τ
            ((2 : ℝ) ^ 2 ^ (c * (G.inputSize b (decisionNumbers θ ε) + length cond + 1) ^ e))⁻¹ := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  obtain ⟨Cs, es, hsize⟩ := wel_transfer_exact_achieve
  refine ⟨(1 + 2 * max 2 6 * CF ^ 2) * Cs ^ 2, 2 * es, ?_⟩
  intro states actions signals rewards entries G game cond b θ ε hv hRep hε ⟨τ₀, hτ₀⟩
  by_cases hb : ∀ i, 0 < b i
  swap
  · obtain ⟨π, hπ⟩ := hτ₀.1
    exact absurd hπ (not_bounded_of_zero hb _)
  obtain ⟨hpS, -, hmb, -, hcorr⟩ := hsize states actions signals rewards entries G cond b θ ε
  have hreal := (hcorr game hv hRep hε).mpr ⟨τ₀, hτ₀⟩
  rw [Sentence.realize_clearDenominators] at hreal
  have heq : G.welThresholdSentence cond b θ ε =
      existsForall (GThr.matrix G b (G.welBlock cond b) θ ε hb) :=
    GThr.thresholdSentenceWith_eq G b _ θ ε hb
  rw [heq] at hreal hpS hmb
  obtain ⟨exv, hexv, hsmall⟩ := small_existsForall hF _
    (existsForall_prefix_pos _
      (by have := constantWidth_pos G θ ε; simp only [GThr.Ew, GThr.Cw]; omega)
      (by simp only [GThr.Uw]; omega)) hmb hreal
  obtain ⟨τ, hτ, hvals⟩ := thr_sound_small_with hv
    (welBlock_correct hv hRep cond b) (wel_simInvariant game cond) hb
    exv hexv
  refine ⟨τ, hτ, positiveProbsAtLeast_of_valuesIn hvals (range_small ?_ hsmall)⟩
  set B := Cs * (G.inputSize b (decisionNumbers θ ε) + length cond + 1) ^ es
  refine (witnessExponent_le CF _ _ _ _ B le_rfl
    ((size_clear_existsForall_ge _).trans hpS)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply le_of_eq
  simp only [B]
  ring

/-! ### Lemma 7.5 -/

/-- **Lemma 7.5 for tail payoffs**, `ε`-Nash case. -/
theorem small_candidates_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (k : ℕ)
    (hk1 : 1 ≤ k) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (cond : Fin k → WELCondition) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b ![ε] + length cond + 1) ^ e ≤ u →
          (∃ σ : FMProfile k (Fin actions) (Fin signals),
            IsEpsNashWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
              (ε.value : ℝ) σ) →
          ∃ σ : FMProfile k (Fin actions) (Fin signals),
            FMProfile.IsUBitRepresented σ u b ∧
            IsEpsNashWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) σ := by
  obtain ⟨c₀, e₀, h72⟩ := small_probs_nash hQE hS k hk1
  refine ⟨c₀ + 2 * k + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game cond b ε hv hRep _hrewbin hεbin hε u hu
    ⟨σ₀, hσ₀⟩
  obtain ⟨σ, hσ, hp⟩ := h72 states actions signals rewards entries G game cond b ε hv hRep
    hε.le ⟨σ₀, hσ₀⟩
  set n := G.inputSize b ![ε] + length cond
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, -, hnum⟩ := inputSize_bounds G b ![ε]
  have hn : G.inputSize b ![ε] ≤ n := by dsimp [n]; omega
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact (hnum 0).trans hn
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b (hk.trans hn) (hs.trans hn) (hsig.trans hn) (fun j => (hb j).trans hn)).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hrew := value_le_power game cond (n := n) (by dsimp [n]; omega)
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
  have h2 := payoff_close hu2 game (fun j l => game.welValue j (cond j) l) hC0 hrew b _ σ'' hρ (fun l => by
    by_cases hl : l = j
    · left; subst hl; rw [Function.update_self]
    · right; rw [Function.update_of_ne hl, hagree l hl]) hsmall j
  have h3 := payoff_close hu2 game (fun j l => game.welValue j (cond j) l) hC0 hrew b σ σ' hσ.1 (fun l => Or.inr rfl)
    hsmall j
  change |pay game cond σ'' j - pay game cond (Function.update σ j (σ'' j)) j| ≤ _ at h2
  change |pay game cond σ' j - pay game cond σ j| ≤ _ at h3
  rw [abs_le] at h2 h3
  linarith [h2.2, h3.1]

/-- **Lemma 7.5 for tail payoffs**, `ε`-achieving case: only player 1's strategy is rounded. -/
theorem small_candidates_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (cond : Fin 2 → WELCondition) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + length cond + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
            EpsAchievesWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
              (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            τ.IsUBitRepresented u (b 0) ∧
            EpsAchievesWrtPayoff (fun σ j => pay game cond σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) (θ.value : ℝ) τ := by
  obtain ⟨c₀, e₀, h72⟩ := small_probs_achieve hQE hS
  refine ⟨c₀ + 2 * 2 + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game cond b θ ε hv hRep _hrewbin hεbin hε u hu
    ⟨τ₀, hτ₀⟩
  obtain ⟨τ, hτ, hp⟩ := h72 states actions signals rewards entries G game cond b θ ε hv hRep
    hε.le ⟨τ₀, hτ₀⟩
  set n := G.inputSize b (decisionNumbers θ ε) + length cond
  obtain ⟨hu₀, hun⟩ := threshold_bounds (k := 2) hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, -, hnum⟩ := inputSize_bounds G b (decisionNumbers θ ε)
  have hn : G.inputSize b (decisionNumbers θ ε) ≤ n := by dsimp [n]; omega
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact (hnum 1).trans hn
  have hbig : 512 * (2 + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ 2 * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b (hk.trans hn) (hs.trans hn) (hsig.trans hn) (fun j => (hb j).trans hn)).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hrew := value_le_power game cond (n := n) (by dsimp [n]; omega)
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
    have h2 := payoff_close hu2 game (fun j l => game.welValue j (cond j) l) hC0 hrew b ![τ, π] ![roundStrat u τ, π] hmem
      (by
        intro l
        fin_cases l
        · exact Or.inr rfl
        · exact Or.inl rfl) hsmall 0
    change |pay game cond ![roundStrat u τ, π] 0 - pay game cond ![τ, π] 0| ≤ _ at h2
    rw [abs_le] at h2
    linarith [h2.1]

/-! ### Lemma 7.6 -/

/-- **Lemma 7.6 for tail payoffs**: `lemma_7_6_stmt` with `kind.payoff` in place of the
mean payoff. -/
theorem best_response (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (k : ℕ) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (cond : Fin k → WELCondition) (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = pay game cond ρ l + θ.value) →
      0 < ε →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + length cond + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < pay game cond (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                t - ε < pay game cond (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), pay game cond (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                pay game cond (Function.update σ i τ) j < t + ε) := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  refine ⟨(4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) * (22000000 * 5 ^ 35) *
    5 ^ (35 * (2 * k + 6)) + 2 * k + 16, 35 * (2 * k + 6) + 1, ?_⟩
  intro states actions signals rewards entries G game cond b u i j σ θ t ε hv hRep _hrewbin hσ ht hε
    u' hu'
  let n := G.inputSize b ![θ] + length cond
  obtain ⟨hu₀, hun⟩ := BestResponse.threshold_arith hu'
  have hexp : BestResponse.smallExp k CF n u + 3 ≤ u' := hu₀
  have hu2 : 2 ≤ u' := by omega
  have hK := exponent_room hexp
  obtain ⟨hk, hs, hsig, hbn, -, -⟩ := inputSize_bounds G b ![θ]
  have hn : G.inputSize b ![θ] ≤ n := by dsimp [n]; omega
  have hrew := value_le_power game cond (n := n) (by dsimp [n]; omega)
  have hC0 : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) *
        2 ^ n * 2 ^ (n + ⌈Real.logb 2 ε⁻¹⌉₊) ≤ 2 ^ u' := by
    simp only [Fintype.card_fin, pow_add, ← mul_assoc]
    have h1 := big_bound b (hk.trans hn) (hs.trans hn) (hsig.trans hn) (fun j => (hbn j).trans hn)
    exact (Nat.mul_le_mul_right _ h1).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds
    (BestResponse.one_le_mul_two_pow_ceil hε n) hu2 hbig Nat.one_le_two_pow
  have key : ∀ up : Bool, (∃ τ ∈ boundedStrategies (b i),
      if up then t < pay game cond (Function.update σ i τ) j
      else pay game cond (Function.update σ i τ) j < t) →
      ∃ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b i) ∧
        (if up then t - ε < pay game cond (Function.update σ i τ) j
        else pay game cond (Function.update σ i τ) j < t + ε) := by
    rintro up ⟨τ, hτ, hcmp⟩
    have hb : ∀ l, 0 < b l := by
      by_contra hb
      refine not_bounded_of_zero hb (Function.update σ i τ) fun l => ?_
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    obtain ⟨τ', hτ', hpos, hcmp'⟩ :=
      GBR.exists_small_response_at (pay := pay game cond) hF hv
        (welBlock_correct hv hRep cond b) (wel_simInvariant game cond)
        (fun numbers => WeightedELSize.welBlock_bounds G numbers b cond) hb u i j σ θ t hσ ht up hτ hcmp
    refine ⟨roundStrat u' τ', roundStrat_isUBitRepresented hu2 hK hτ' hpos, ?_⟩
    have hmem : Function.update σ i τ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have h2 := payoff_close hu2 game (fun j l => game.welValue j (cond j) l) hC0 hrew b _
      (Function.update σ i (roundStrat u' τ')) hmem
      (fun l => by
        by_cases hl : l = i
        · subst hl; right; simp
        · left; simp [Function.update_of_ne hl]) hsmall j
    change |pay game cond (Function.update σ i (roundStrat u' τ')) j -
      pay game cond (Function.update σ i τ') j| ≤ _ at h2
    rw [abs_le] at h2
    change if up then t < pay game cond (Function.update σ i τ') j
      else pay game cond (Function.update σ i τ') j < t at hcmp'
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp' ⊢
      linarith [h2.2]
    · simp only [↓reduceIte] at hcmp' ⊢
      linarith [h2.1]
  exact ⟨key true, key false⟩

end FMS.Sec8.WeightedELCandidates

end
