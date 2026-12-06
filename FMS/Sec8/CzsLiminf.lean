module

public import FMS.Sec8.WeightedELCandidates
public import FMS.Sec8.WeightedELLiminf
public import FMS.Sec8.LiminfSecchi
public import FMS.Sec8.TailEvaluatorBound
public import FMS.Statements.Sec8.TailComplexity

/-!
# Corollary 8.8: liminf strategy search

`corollary_8_8`. The proof instantiates the weighted Emerson–Lei search of §8.1.

* **Rescaling.** `Gs = G.liminfInput ε` represents `gs = mapGame game f` for
  `f x = (x - r_min)/c` (`represents_mapGame`); its rewards lie in `[0,1]` and its liminf payoffs
  are `(liminfPayoff - r_min)/c` (`liminfPayoff_mapGame`). In units of `gs` the target error is
  `εs = ε/c ≤ 1/4` and the search tolerance `δ = εs/3`.
* **Weighted objective.** The guarded weighted liminf condition has the same component values
  and payoffs as liminf. At the input reward bound, the weighted evaluator satisfies the
  frozen `TailSearch.Implements` relation with the same row precisions.
* **Soundness.** An accepted `σ` is memoryless (memory bound one). If a memory-one opponent kept
  the liminf payoff of `gs` below `θs - εs`, weighted Lemma 7.6 (`WeightedELCandidates.best_response`,
  threshold `θs - εs`, error `εs/9`) would give a `u'`-bit opponent below `θs - 8εs/9`, whose
  estimate is below `θs - 7δ/3`, and the oracle would reject `σ`. So `σ` guarantees `θ - ε` in
  `game` against memory-one opponents, and by CH2008 (`guarantee_min_liminf`) against all.
* **Completeness.** Secchi's theorem (`exists_memoryless_near_value`) gives a memoryless strategy
  guaranteeing `val(G) - ε/8 ≥ θ - ε/8`; weighted Lemma 7.5 (`WeightedELCandidates.small_candidates_achieve`
  at `εs/3`) rounds it to a `u`-bit strategy guaranteeing `θs - 2εs/3 = θs - 2δ` against
  memory-one opponents, which no `u'`-bit opponent beats by more than `7δ/3` in the estimates.
* **Precisions.** The rescaled input and thresholds have quadratic encoding length in `L`.
  The weighted objective has cubic encoding length in `L`, so the same polynomial in
  `L + 1` and `L + u + 1` bounds the candidate and best-response precisions, respectively.

`Hypotheses.LimsupGameValue` is not used: the upper value of the swapped public game is at most
`-val(G)` directly (`exists_memoryless_near_value`), which is all that Secchi's bound needs. The
theorem takes the BPR hypotheses `QuantifierEliminationBound` and `SamplePointBound` of Lemmas
7.5 and 7.6, as Corollaries 8.6 and 8.7 do; no constant depends on a case split.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Liminf

open FMS FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6 FMS.Sec7 Filter

/-- `c X^e ≤ C Y^E` from `X ≤ 1000 Y³`. -/
theorem poly_cubic {c e X Y C E : ℕ} (hX : X ≤ 1000 * Y ^ 3) (hC : c * 1000 ^ e ≤ C)
    (hE : 3 * e ≤ E) (hY : 1 ≤ Y) : c * X ^ e ≤ C * Y ^ E := by
  calc c * X ^ e ≤ c * (1000 * Y ^ 3) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
    _ = c * 1000 ^ e * Y ^ (3 * e) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ C * Y ^ E := Nat.mul_le_mul hC (Nat.pow_le_pow_right hY hE)

theorem aux_sq1 (L : ℕ) : L * (9 * L + 40) + 60 * L + 200 ≤ 200 * (L + 1) ^ 2 := by nlinarith

theorem aux_sq2 (L u : ℕ) : (L + 1) ^ 2 + u ≤ (L + u + 1) ^ 2 := by
  have e : (L + u + 1) ^ 2 = (L + 1) ^ 2 + u * (2 * L + u + 2) := by ring
  rw [e]
  have : u ≤ u * (2 * L + u + 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem liminf_length_cubic (L : ℕ) :
    2 * ((L + 1) * (4 * (49 * (L + 1)) + 5 + 2 * (L * (49 * (L + 1) + 3) + 1))) ≤
      700 * (L + 1) ^ 3 := by
  nlinarith [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3)]

variable {k states actions signals rewards entries : ℕ}

/-- The liminf component value is a reward value or `0`. -/
private theorem abs_liminfValue_le_maxReward {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)} (hRep : G.Represents game)
    (j : Fin k) (l : Finset (Fin k → game.rewards)) :
    |game.liminfValue j l| ≤ InducedApprox.maxReward G := by
  obtain ⟨hR0, hR⟩ := induced_maxReward_spec G
  unfold Game.liminfValue
  split_ifs with h
  · obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf' h (fun r : Fin k → game.rewards => (r j : ℚ))
    rw [hr]
    obtain ⟨r', hr'⟩ := (hRep.2.2.1 _).1 (r j).2
    simpa only [hr'] using hR r'
  · simpa using hR0


/-- At the input reward bound the weighted liminf evaluator implements the frozen relation. -/
private theorem liminf_implements_iff (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals)) (b : Fin k → ℕ) (u u' : ℕ)
    (δ : ℚ) (eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)) :
    TailSearch.Implements G game game.liminfValue b u u' δ eval ↔
      TailSearch.ImplementsC G game (fun j l => game.welValue j (WELCondition.liminf game.rewards) l)
        (InducedApprox.maxReward G) b u u' δ eval := by
  have hvalue : game.liminfValue =
      fun j l => game.welValue j (WELCondition.liminf game.rewards) l := by
    funext j l
    exact game.liminfValue_eq_welValue j l
  rw [← hvalue]
  exact Iff.rfl

/-- **Corollary 8.8**. -/
theorem corollary_8_8 (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.corollary_8_8_stmt := by
  obtain ⟨c5, e5, h5⟩ := WeightedELCandidates.small_candidates_achieve hQE hS
  obtain ⟨c6, e6, h6⟩ := WeightedELCandidates.best_response hQE hS 2
  refine ⟨20 + (c5 + c6) * 1000 ^ (e5 + e6), 3 * (e5 + e6) + 6, ?_⟩
  intro states actions signals rewards entries G game θ ε one L u u' Gs θs δ obj value
  set C := 20 + (c5 + c6) * 1000 ^ (e5 + e6) with hCdef
  set E := 3 * (e5 + e6) + 6 with hEdef
  have hLdef : L = G.inputSize one (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary ε)) := rfl
  have hudef : u = C * (L + 1) ^ E := rfl
  have hu'def : u' = C * (L + u + 1) ^ E := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_decision G one (InputNumber.binary θ) (InputNumber.binary ε)
  have hone : (List.ofFn fun i : Fin 2 => 1 + one i).sum = 4 := by simp [one, List.ofFn_succ]
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ E := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hYc : 16 * (L + u' + 1) ^ E ≤ C * (L + u' + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
  have hY5 : (L + u' + 1) ^ 5 ≤ (L + u' + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hσ (le_refl u)
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hσ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · intro τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · have := strategyBits_le (a := actions) (sg := signals) (bb := 1) (v := u)
      (Y := L + u' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have := strategyBits_le (a := actions) (sg := signals) (bb := 1) (v := u')
      (Y := L + u' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  intro hSec _hLV hMDP hv _hanr hRep hPI hSR _hZS hrew hact hε
  have : Nonempty (Fin actions) := ⟨⟨0, hact⟩⟩
  -- the rescaling
  set m := G.minRewardValue with hm
  set cS := G.liminfScale ε with hcS
  set εs := G.liminfError ε with hεs
  have hc : 0 < cS := G.liminfScale_pos hε
  have hεsdef : εs = ε / cS := rfl
  have hθsdef : θs = (θ - m) / cS := rfl
  have hδdef : δ = εs / 3 := rfl
  have hεs0 : 0 < εs := div_pos hε hc
  have hεs4 : εs ≤ 1 / 4 := by
    rw [hεsdef, div_le_iff₀ hc]
    have : 4 * ε ≤ cS := le_max_right _ _
    linarith
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ2 : δ < 1 / 2 := by rw [hδdef]; linarith
  have hinj := G.liminfMap_injective hε
  set gs := mapGame game (G.liminfMap ε) with hgs
  have hRs : Gs.Represents gs := represents_mapGame G hRep hinj
  have hvs : Gs.Valid := G.valid_liminfInput hε hv
  let cond : Fin 2 → WELCondition := fun _ => WELCondition.liminf gs.rewards
  have hWel (ρ : FMProfile 2 (Fin actions) (Fin signals)) (j : Fin 2) :
      gs.liminfPayoff ρ j = gs.welPayoff ρ j (cond j) := gs.liminfPayoff_eq_welPayoff ρ j
  have hrewS (r : Fin rewards) : ∃ q, Gs.reward r = InputNumber.binary q :=
    G.mapRewards_binary (G.liminfMap ε) r
  have hpay : ∀ ρ : FMProfile 2 (Fin actions) (Fin signals),
      gs.liminfPayoff ρ 0 = (game.liminfPayoff ρ 0 - m) / cS :=
    fun ρ => liminfPayoff_mapGame game ρ hc (fun x => rfl) 0
  have hcR : (0 : ℝ) < cS := by exact_mod_cast hc
  -- play payoffs of finite-memory profiles
  have hplay : ∀ a b : FMStrategy (Fin actions) (Fin signals),
      game.playExpectedObjective (liminfObj game) ![a.toHistoryStrategy, b.toHistoryStrategy] =
        game.liminfPayoff ![a, b] 0 := by
    intro a b
    rw [← liminf_payoff_eq_play game ![a, b] 0]
    exact congrArg _ (by funext i; fin_cases i <;> rfl)
  -- sizes
  obtain ⟨-, -, -, -, hRbits, -⟩ := inputSize_bounds G one
    (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
  have hRL : ∀ r, (InputNumber.binary (G.reward r).value).bitSize ≤ L := by
    intro r
    obtain ⟨q, hq⟩ := hrew r
    have := hRbits r
    rw [hq] at this ⊢
    exact this
  have hθL : (InputNumber.binary θ).bitSize ≤ L := by omega
  have hεL : (InputNumber.binary ε).bitSize ≤ L := by omega
  have hgsize : Gs.gameSize ≤ G.gameSize + rewards * (8 * L + (InputNumber.binary ε).bitSize + 40) :=
    gameSize_liminf_le G (ε := ε) hRL hrew
  have hrL : rewards * (8 * L + (InputNumber.binary ε).bitSize + 40) ≤ L * (9 * L + 40) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hθs : (InputNumber.binary θs).bitSize ≤ 10 * L + 40 := by
    have := bitSize_liminfMap G hRL ε θ
    change (InputNumber.binary (G.liminfMap ε θ)).bitSize ≤ _
    omega
  have hεsb : (InputNumber.binary εs).bitSize ≤ 7 * L + 30 := by
    have := bitSize_liminfError G hRL ε
    rw [← hεs] at this
    omega
  have hcard : gs.rewards.card ≤ L := by
    have hr : gs.rewards = Finset.univ.image (fun r : Fin rewards => (Gs.reward r).value) := by
      ext q
      simpa using hRs.2.2.1 q
    rw [hr]
    exact Finset.card_image_le.trans (by simpa using (show rewards ≤ L by omega))
  have hbits (q : ℚ) (hq : q ∈ gs.rewards) : ratBits q ≤ 49 * (L + 1) := by
    obtain ⟨r, hr⟩ := (hRs.2.2.1 q).mp hq
    rw [← hr]
    change ratBits (G.liminfMap ε (G.reward r).value) ≤ _
    have h := bitSize_liminfMap G hRL ε (G.reward r).value
    have hr' := hRL r
    change (InputNumber.binary (G.liminfMap ε (G.reward r).value)).bitSize ≤ _
    omega
  have hcond : WeightedELCandidates.length cond ≤ 700 * (L + 1) ^ 3 := by
    have h := WELCondition.liminf_size_le gs.rewards hcard hbits
    simp only [WeightedELCandidates.length, Fin.sum_univ_two, cond]
    calc
      _ ≤ 2 * ((L + 1) * (4 * (49 * (L + 1)) + 5 +
          2 * (L * (49 * (L + 1) + 3) + 1))) := by omega
      _ ≤ _ := liminf_length_cubic L
  have hX5 : Gs.inputSize one (decisionNumbers (InputNumber.binary θs)
      (InputNumber.binary (εs / 3))) + WeightedELCandidates.length cond + 1 ≤
        1000 * (L + 1) ^ 3 := by
    rw [inputSize_decision, hone]
    have := bitSize_div_three εs
    have := aux_sq1 L
    have hp : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu5 : c5 * (Gs.inputSize one (decisionNumbers (InputNumber.binary θs)
      (InputNumber.binary (εs / 3))) + WeightedELCandidates.length cond + 1) ^ e5 ≤ u := by
    rw [hudef]
    refine poly_cubic hX5 ?_ (by omega) (by omega)
    have : 1000 ^ e5 ≤ 1000 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
    omega
  have hlog := ceil_logb_nine_le εs hεs0
  have hu'6 : c6 * (Gs.inputSize one ![InputNumber.binary (θs - εs)] + WeightedELCandidates.length cond + u +
      ⌈Real.logb 2 ((εs : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    refine poly_cubic ?_ ?_ (by omega) (by omega)
    · rw [inputSize_single, hone]
      have := bitSize_sub_le' θs εs
      have := aux_sq1 L
      have := aux_sq2 L u
      have hp : (L + u + 1) ^ 2 ≤ (L + u + 1) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hcub : (L + 1) ^ 3 ≤ (L + u + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) _
      omega
    · have : 1000 ^ e6 ≤ 1000 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul (show c6 ≤ c5 + c6 by omega) this
      omega
  -- The frozen evaluator uses the input's reward bound. At that bound the weighted
  -- evaluator has the same precision, and its component values agree with liminf.
  let Cv := InducedApprox.maxReward Gs
  have hCv : 0 ≤ Cv := (induced_maxReward_spec Gs).1
  have hEval := liminf_implements_iff Gs gs one u u' δ
  obtain ⟨eval, heval⟩ := tail_exists_implementsC hvs hRs
    (fun j l => gs.welValue j (cond j) l) hCv one u u' hδ hδ2
  refine ⟨gs, hRs, ⟨eval, (hEval eval).mpr heval⟩, fun eval heval => ?_⟩
  have hbd : ∀ {ρ : FMProfile 2 (Fin actions) (Fin signals)},
      (∀ i, (ρ i).IsUBitRepresented u (one i) ∨ (ρ i).IsUBitRepresented u' (one i)) →
      gs.liminfPayoff ρ 0 ≤ (eval ρ 0 : ℝ) ∧
        (eval ρ 0 : ℝ) < gs.liminfPayoff ρ 0 + (δ : ℝ) / 3 := by
    intro ρ hρ
    have hbnd l : |gs.welValue 0 (cond 0) l| ≤ Cv := by
      rw [← gs.liminfValue_eq_welValue]
      exact abs_liminfValue_le_maxReward hRs 0 l
    simpa only [hWel ρ 0, Game.welPayoff] using
      tail_implementsC_bounds hvs hRs hCv ((hEval eval).mp heval) hδ hδ2 0 hbnd hρ
  have hpair : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)},
      σ.IsUBitRepresented u 1 → τ.IsUBitRepresented u' 1 →
      ∀ i, (![σ, τ] i).IsUBitRepresented u (one i) ∨
        (![σ, τ] i).IsUBitRepresented u' (one i) := by
    intro σ τ hσ hτ i
    fin_cases i
    · left; simpa using hσ
    · right; simpa using hτ
  have hadm : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)}, σ ∈ boundedStrategies 1 →
      τ ∈ boundedStrategies 1 → ![σ, τ] ∈ boundedProfiles one := by
    intro σ τ hσ hτ i
    fin_cases i
    · simpa using hσ
    · simpa using hτ
  have hδR : (δ : ℝ) = (εs : ℝ) / 3 := by rw [hδdef]; push_cast; ring
  have hθsR : (θs : ℝ) = ((θ : ℝ) - m) / cS := by rw [hθsdef]; push_cast; ring
  have hεsR : (εs : ℝ) = (ε : ℝ) / cS := by rw [hεsdef]; push_cast; ring
  have hεsR0 : (0 : ℝ) < εs := by exact_mod_cast hεs0
  refine ⟨?_, ?_⟩
  · -- soundness
    rintro σ ⟨hσrep, ⟨τ0, hτ0⟩, hnot⟩
    have hσb : σ ∈ boundedStrategies 1 := hσrep.1
    have hσm : σ.IsMemoryless := ZeroSum.isMemoryless_of_bounded hσb
    refine ⟨hσm, ?_⟩
    have hA : ∀ π ∈ boundedStrategies 1, (θs : ℝ) - εs ≤ gs.liminfPayoff ![σ, π] 0 := by
      intro π hπ
      by_contra hlt
      push Not at hlt
      apply hnot
      have hupd : ∀ τ : FMStrategy (Fin actions) (Fin signals),
          Function.update ![σ, π] 1 τ = ![σ, τ] := by
        intro τ; funext i; fin_cases i <;> simp
      have hresp := (h6 states actions signals rewards entries Gs gs cond one u 1 0 ![σ, π]
        (InputNumber.binary (θs - εs)) ((θs : ℝ) - εs) ((εs : ℝ) / 9) hvs hRs hrewS
        (fun l hl => by
          fin_cases l
          · simpa using hσrep
          · exact absurd rfl hl)
        (Or.inl (by simp [InputNumber.value])) (by positivity) u' hu'6).2
      simp only [WeightedELCandidates.pay, ← hWel] at hresp
      obtain ⟨τ, hτ, hτpay⟩ := hresp ⟨π, hπ, by rw [hupd]; exact hlt⟩
      rw [hupd] at hτpay
      refine ⟨τ, hτ, ?_⟩
      have hB := (hbd (hpair hσrep hτ)).2
      have : ((7 / 3 : ℚ) * δ : ℝ) < ((θs - eval ![σ, τ] 0 : ℚ) : ℝ) := by
        push_cast
        rw [hδR]
        linarith
      exact_mod_cast this
    have hG : ∀ η : FMStrategy (Fin actions) (Fin signals), η.IsMemoryless →
        (θ : ℝ) - ε ≤ game.playExpectedObjective (liminfObj game)
          ![σ.toHistoryStrategy, η.toHistoryStrategy] := by
      intro η hη
      rw [hplay]
      have h1 := hA η (by change Fintype.card η.Mem ≤ 1; rw [hη])
      rw [hpay, hθsR, hεsR] at h1
      have e : ((θ : ℝ) - m) / cS - ε / cS = ((θ : ℝ) - ε - m) / cS := by ring
      rw [e, div_le_div_iff_of_pos_right hcR] at h1
      linarith
    have hall := guarantee_min_liminf game hMDP hSR σ hσm _ hG
    exact ⟨⟨fun _ _ => Distr.dirac ⟨0, hact⟩, trivial⟩, fun η _ => hall η⟩
  · -- completeness
    intro hθ
    have hθ' : (θ : ℝ) ≤ ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
        ⨅ η : HistoryStrategy (Fin actions) (Fin signals),
          game.playExpectedObjective (liminfObj game) ![τ, η] := hθ
    obtain ⟨σs, hσsm, hσs⟩ := exists_memoryless_near_value game hSec hPI hSR
      (ε := (ε : ℝ) / 8) (by positivity)
    have hσsb : σs ∈ boundedStrategies 1 := by
      change Fintype.card σs.Mem ≤ 1; rw [hσsm]
    have hgs8 : ∀ π ∈ boundedStrategies 1, (θs : ℝ) - εs / 8 ≤ gs.liminfPayoff ![σs, π] 0 := by
      intro π _
      have h1 := hσs π.toHistoryStrategy
      rw [hplay] at h1
      rw [hpay, hθsR, hεsR]
      have e : ((θ : ℝ) - m) / cS - ε / cS / 8 = ((θ : ℝ) - ε / 8 - m) / cS := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hcR.le
    have hε3R : ((InputNumber.binary (εs / 3)).value : ℝ) = (εs : ℝ) / 3 := by
      simp [InputNumber.value]
    have hcand := h5 states actions signals rewards entries Gs gs cond one
      (InputNumber.binary θs) (InputNumber.binary (εs / 3)) hvs hRs hrewS ⟨_, rfl⟩
      (by simp only [InputNumber.value]; positivity) u hu5
    simp only [WeightedELCandidates.pay, ← hWel] at hcand
    obtain ⟨σ, hσrep, ⟨π1, hπ1⟩, hσge⟩ := hcand
      ⟨σs, ⟨σs, hadm hσsb hσsb⟩, fun π hπ => by
        have := hgs8 π (by simpa using hπ 1)
        rw [hε3R]
        simp only [InputNumber.value]
        linarith⟩
    refine ⟨σ, hσrep, ⟨π1, by simpa using hπ1 1⟩, ?_⟩
    rintro ⟨τ, hτ, hgt⟩
    have hle := hσge τ (hadm hσrep.1 hτ.1)
    rw [hε3R] at hle
    simp only [InputNumber.value] at hle
    have hA := (hbd (hpair hσrep hτ)).1
    have h' := (Rat.cast_lt (K := ℝ)).mpr hgt
    push_cast at h'
    rw [hδR] at h'
    linarith

end FMS.Sec8.Liminf

end
