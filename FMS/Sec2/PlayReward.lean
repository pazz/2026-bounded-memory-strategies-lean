module

public import FMS.Sec2.PlayChain
public import FMS.Sec2.MeanPayoff

/-!
# Play payoff and induced-chain payoff

For a profile `σ` of implementations, the play law of its behavioural representative is the
image of the runs of `implChain σ` (`playMeasure_eq_map`). Along those runs:

* the stage rewards of player `j` and the conditional mean rewards `I.r` of the induced
  chain `I = inducedChain σ j` along the projected run have the same one-step means, so
  by the martingale strong law (`MarkovChain.ae_tendsto_martSum_div`) their averages have
  the same almost-sure limit;
* the projected run only uses induced edges, so its durations are all `1`.

Hence `I.MPR` of the projected run equals the play's `LMP j` almost surely, and the
expectations agree (`play_payoff_eq_payoff`). The averages converge almost surely
(`play_ae_tendsto`), and in zero-sum games player 2's stored rewards are the negation of
player 1's at every stage almost surely (`play_zero_sum_objectives_ae`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- The play read off a run of `implChain σ` (dropping the padded first record). -/
def playOf (ω : ℕ → G.MixedStep (implProfile σ)) : ℕ → G.Step := fun n => G.recOf σ (ω (n + 1))

theorem measurable_playOf : Measurable (G.playOf σ) :=
  measurable_pi_iff.mpr fun n =>
    (measurable_of_countable (G.recOf σ)).comp (measurable_pi_apply (n + 1))

theorem playMeasure_eq_map :
    G.playMeasure σ.toHistoryProfile =
      ((G.implChain σ).runMeasure (G.implStart σ)).map (G.playOf σ) := by
  rw [← implProfile_toHistoryProfile, ← mixedPlayMeasure_eq, mixedPlayMeasure,
    ← map_shift_implChain, Measure.map_map (G.measurable_mixedPlay _) measurable_shift]
  rfl

/-- Player `j`'s stage reward on an edge of `implChain σ`. -/
def rewardEdge (j : Fin k) (_e e' : G.MixedStep (implProfile σ)) : ℝ :=
  (((G.recOf σ e').reward j : ℚ) : ℝ)

theorem playAverageReward_playOf (j : Fin k) (ω : ℕ → G.MixedStep (implProfile σ)) (N : ℕ) :
    G.playAverageReward j (G.playOf σ ω) N =
      (N : ℝ)⁻¹ * ∑ t ∈ range N, G.rewardEdge σ j (ω t) (ω (t + 1)) := by
  rw [playAverageReward, div_eq_inv_mul]
  rfl

theorem measurable_playAverageReward (j : Fin k) (N : ℕ) :
    Measurable fun ω => G.playAverageReward j ω N := by
  apply Measurable.div _ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_of_countable (fun x : G.Step => ((x.reward j : ℚ) : ℝ))).comp
    (measurable_pi_apply i)

theorem ae_tendsto_playOf (j : Fin k) :
    ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)), ∃ L,
      Tendsto (G.playAverageReward j (G.playOf σ ω)) atTop (𝓝 L) := by
  filter_upwards [(G.implChain σ).ae_tendsto_avg_edge (G.implStart σ) (G.rewardEdge σ j)]
    with ω ⟨L, hL⟩
  exact ⟨L, hL.congr fun N => (G.playAverageReward_playOf σ j ω N).symm⟩

theorem tendsto_LMP_of_tendsto {j : Fin k} {ω : ℕ → G.Step} {L : ℝ}
    (h : Tendsto (G.playAverageReward j ω) atTop (𝓝 L)) :
    Tendsto (G.playAverageReward j ω) atTop (𝓝 (G.LMP j ω)) := by
  rwa [LMP, h.liminf_eq]

/-- Transfer an almost-sure property of plays from runs of `implChain σ`. -/
theorem ae_playMeasure_of_ae {P : (ℕ → G.Step) → Prop} (hP : MeasurableSet {ω | P ω})
    (h : ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)), P (G.playOf σ ω)) :
    ∀ᵐ ω ∂(G.playMeasure σ.toHistoryProfile), P ω := by
  rw [playMeasure_eq_map, ae_map_iff (G.measurable_playOf σ).aemeasurable hP]
  exact h

/-- **Convergence of play averages** under finite-memory profiles. -/
theorem play_ae_tendsto (j : Fin k) :
    ∀ᵐ ω ∂(G.playMeasure σ.toHistoryProfile),
      Tendsto (G.playAverageReward j ω) atTop (𝓝 (G.LMP j ω)) := by
  have hmeas : MeasurableSet {ω : ℕ → G.Step | ∃ c,
      Tendsto (fun N => G.playAverageReward j ω N) atTop (𝓝 c)} :=
    measurableSet_exists_tendsto fun N => G.measurable_playAverageReward j N
  have := G.ae_playMeasure_of_ae σ hmeas (G.ae_tendsto_playOf σ j)
  filter_upwards [this] with ω ⟨L, hL⟩
  exact G.tendsto_LMP_of_tendsto hL

theorem implChain_P_eq (e e' : G.MixedStep (implProfile σ)) :
    (G.implChain σ).P e e' =
      jointProb σ (G.memOf σ e) (G.recOf σ e).sig (G.recOf σ e').act (G.memOf σ e') *
        G.trans (G.recOf σ e).state (G.recOf σ e').act
          ((G.recOf σ e').reward, (G.recOf σ e').sig, (G.recOf σ e').state) := rfl

theorem trans_pos_of_implChain_P_pos {e e' : G.MixedStep (implProfile σ)}
    (h : 0 < (G.implChain σ).P e e') :
    0 < G.trans (G.recOf σ e).state (G.recOf σ e').act
      ((G.recOf σ e').reward, (G.recOf σ e').sig, (G.recOf σ e').state) := by
  rw [implChain_P_eq] at h
  rcases ((G.trans _ _).nonneg _).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', mul_zero] at h; exact absurd h (lt_irrefl 0)

/-- **Zero-sum objectives on finite-memory plays.** -/
theorem play_zero_sum_objectives_ae (G : Game 2 S A Sig) (hG : G.IsZeroSum)
    (σ : FMProfile 2 A Sig) :
    ∀ᵐ ω ∂(G.playMeasure σ.toHistoryProfile), ∀ j, G.zeroSumObjectives j ω = G.LMP j ω := by
  have hz : ∀ j, Measurable (G.zeroSumObjectives j) := by
    intro j
    fin_cases j
    · exact G.measurable_LMP 0
    · exact (G.measurable_LMP 0).neg
  have hmeas : MeasurableSet {ω : ℕ → G.Step | ∀ j, G.zeroSumObjectives j ω = G.LMP j ω} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (hz j) (G.measurable_LMP j)
  refine G.ae_playMeasure_of_ae σ hmeas ?_
  filter_upwards [(G.implChain σ).ae_edge (G.implStart σ), G.ae_tendsto_playOf σ 0]
    with ω hedge ⟨L, hL⟩
  have hneg : ∀ N, G.playAverageReward 1 (G.playOf σ ω) N =
      -G.playAverageReward 0 (G.playOf σ ω) N := by
    intro N
    simp only [playAverageReward, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hG _ _ _ _ _ (G.trans_pos_of_implChain_P_pos σ (hedge t))
    change (((G.recOf σ (ω (t + 1))).reward 1 : ℚ) : ℝ) = -(((G.recOf σ (ω (t + 1))).reward 0 : ℚ) : ℝ)
    rw [this]; push_cast; ring
  have h1 : Tendsto (G.playAverageReward 1 (G.playOf σ ω)) atTop (𝓝 (-L)) :=
    hL.neg.congr fun N => (hneg N).symm
  intro j
  fin_cases j
  · rfl
  · change -G.LMP 0 (G.playOf σ ω) = G.LMP 1 (G.playOf σ ω)
    rw [LMP, LMP, hL.liminf_eq, h1.liminf_eq]

/-! ### Comparison with the induced chain -/

theorem inducedRewardMass_eq_zero {j : Fin k} {X Y : G.InducedState σ}
    (h : G.inducedProb σ X Y = 0) : G.inducedRewardMass σ j X Y = 0 := by
  unfold inducedProb at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ _).nonneg _)).1 h
  unfold inducedRewardMass
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ _).nonneg _)).1 (h1 a (mem_univ _)) c
    (mem_univ _)
  rw [mul_assoc, h2, mul_zero]

theorem stepMean_rewardEdge (j : Fin k) (e : G.MixedStep (implProfile σ)) :
    (G.implChain σ).stepMean (G.rewardEdge σ j) e =
      ∑ Y, G.inducedRewardMass σ j (G.implProj σ e) Y := by
  unfold MarkovChain.stepMean
  rw [G.sum_implChain_P σ e (fun e' => G.rewardEdge σ j e e')]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  change _ * (((c j : ℚ) : ℝ)) = _
  unfold implProj
  ring

variable [DecidableEq S] [DecidableEq Sig]

/-- The conditional mean reward of the induced chain along the projected edge. -/
noncomputable def meanEdge (j : Fin k) (e e' : G.MixedStep (implProfile σ)) : ℝ :=
  (G.inducedChain σ j).r (G.implProj σ e) (G.implProj σ e')

theorem stepMean_meanEdge (j : Fin k) (e : G.MixedStep (implProfile σ)) :
    (G.implChain σ).stepMean (G.meanEdge σ j) e =
      ∑ Y, G.inducedRewardMass σ j (G.implProj σ e) Y := by
  unfold MarkovChain.stepMean
  rw [G.sum_implChain_P σ e (fun e' => G.meanEdge σ j e e')]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [meanEdge, implProj_implEquiv_symm, ← Finset.sum_mul]
  change G.inducedProb σ (G.implProj σ e) Y *
    (G.inducedRewardMass σ j (G.implProj σ e) Y / G.inducedProb σ (G.implProj σ e) Y) = _
  by_cases h : G.inducedProb σ (G.implProj σ e) Y = 0
  · rw [h, G.inducedRewardMass_eq_zero σ h, zero_mul]
  · exact mul_div_cancel₀ _ h

theorem inducedProb_pos_of_implChain {e e' : G.MixedStep (implProfile σ)}
    (h : 0 < (G.implChain σ).P e e') :
    0 < G.inducedProb σ (G.implProj σ e) (G.implProj σ e') := by
  rw [← G.sum_fibre_implChain σ e (G.implProj σ e')]
  refine lt_of_lt_of_le h (Finset.single_le_sum (f := fun e'' => (G.implChain σ).P e e'')
    (fun _ _ => (G.implChain σ).P_nonneg _ _) ?_)
  simp

/-- Along runs of `implChain σ`, the induced chain's mean-payoff ratio of the projected run
is the play's mean payoff. -/
theorem ae_MPR_eq_LMP (j : Fin k) :
    ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)),
      (G.inducedChain σ j).MPR (fun n => G.implProj σ (ω n)) = G.LMP j (G.playOf σ ω) := by
  set E := G.implChain σ
  set I := G.inducedChain σ j
  filter_upwards [E.ae_tendsto_martSum_div (G.implStart σ) (G.rewardEdge σ j),
    E.ae_tendsto_martSum_div (G.implStart σ) (G.meanEdge σ j),
    E.ae_tendsto_avg_edge (G.implStart σ) (G.rewardEdge σ j), E.ae_edge (G.implStart σ)]
    with ω h1 h2 ⟨L, hL⟩ hedge
  have hsum : ∀ N, ∑ t ∈ range N, G.meanEdge σ j (ω t) (ω (t + 1)) =
      ∑ t ∈ range N, G.rewardEdge σ j (ω t) (ω (t + 1)) - E.martSum (G.rewardEdge σ j) ω N +
        E.martSum (G.meanEdge σ j) ω N := by
    intro N
    have hm : ∀ t, E.stepMean (G.meanEdge σ j) (ω t) = E.stepMean (G.rewardEdge σ j) (ω t) :=
      fun t => (G.stepMean_meanEdge σ j _).trans (G.stepMean_rewardEdge σ j _).symm
    rw [E.sum_edge_eq, E.sum_edge_eq, Finset.sum_congr rfl fun t _ => hm t]
    ring
  have hT : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range N, G.meanEdge σ j (ω t) (ω (t + 1)))
      atTop (𝓝 L) := by
    have := (hL.sub h1).add h2
    rw [sub_zero, add_zero] at this
    refine this.congr fun N => ?_
    rw [hsum]; ring
  have hdur : ∀ N, I.cumDuration (fun n => G.implProj σ (ω n)) N = N := by
    intro N
    unfold MarkovChain.cumDuration
    rw [Finset.sum_congr rfl fun t _ => G.inducedChain_d_of_pos σ j
      (G.inducedProb_pos_of_implChain σ (hedge t))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hMPR : Tendsto (fun N => I.cumReward (fun n => G.implProj σ (ω n)) N /
      I.cumDuration (fun n => G.implProj σ (ω n)) N) atTop (𝓝 L) := by
    refine hT.congr fun N => ?_
    rw [hdur, div_eq_inv_mul]
    rfl
  have hLMP : Tendsto (G.playAverageReward j (G.playOf σ ω)) atTop (𝓝 L) :=
    hL.congr fun N => (G.playAverageReward_playOf σ j ω N).symm
  rw [MarkovChain.MPR, LMP, hMPR.liminf_eq, hLMP.liminf_eq]

/-- **Expected play payoff equals induced-chain payoff.** -/
theorem play_payoff_eq_payoff (j : Fin k) :
    G.playPayoff σ.toHistoryProfile j = G.payoff σ j := by
  rw [payoff, MarkovChain.expectedMPR, ← G.map_implChain_lump σ j,
    integral_map (Sec6.measurable_mapRun _).aemeasurable
      (G.inducedChain σ j).measurable_MPR.aestronglyMeasurable,
    integral_congr_ae (G.ae_MPR_eq_LMP σ j), ← integral_map (G.measurable_playOf σ).aemeasurable
      (G.measurable_LMP j).aestronglyMeasurable, ← playMeasure_eq_map]
  rfl

theorem payoff_eq_of_playMeasure_eq {σ σ' : FMProfile k A Sig}
    (h : G.playMeasure σ.toHistoryProfile = G.playMeasure σ'.toHistoryProfile) (j : Fin k) :
    G.payoff σ j = G.payoff σ' j := by
  rw [← G.play_payoff_eq_payoff σ j, ← G.play_payoff_eq_payoff σ' j, playPayoff, playPayoff,
    playExpectedObjective, playExpectedObjective, h]

theorem play_zero_sum_expectedObjective_eq_payoff (G : Game 2 S A Sig) (hG : G.IsZeroSum)
    (σ : FMProfile 2 A Sig) (j : Fin 2) :
    G.playExpectedObjective (G.zeroSumObjectives j) σ.toHistoryProfile = G.payoff σ j := by
  fin_cases j
  · exact G.play_payoff_eq_payoff σ 0
  · change ∫ ω, -G.LMP 0 ω ∂(G.playMeasure σ.toHistoryProfile) = G.payoff σ 1
    rw [integral_neg, G.payoff_one_eq_neg hG σ]
    exact congrArg Neg.neg (G.play_payoff_eq_payoff σ 0)

end Game

namespace Sec2

theorem play_payoff_eq_payoff : Statements.play_payoff_eq_payoff_stmt :=
  fun G σ j => G.play_payoff_eq_payoff σ j

theorem play_ae_tendsto : Statements.play_ae_tendsto_stmt :=
  fun G σ j => G.play_ae_tendsto σ j

theorem payoff_eq_of_playMeasure_eq : Statements.payoff_eq_of_playMeasure_eq_stmt :=
  fun G _ _ h j => G.payoff_eq_of_playMeasure_eq h j

theorem play_zero_sum_objectives_ae : Statements.play_zero_sum_objectives_ae_stmt :=
  fun G hG σ => Game.play_zero_sum_objectives_ae G hG σ

theorem play_zero_sum_expectedObjective_eq_payoff :
    Statements.play_zero_sum_expectedObjective_eq_payoff_stmt :=
  fun G hG σ j => Game.play_zero_sum_expectedObjective_eq_payoff G hG σ j

end Sec2

end FMS

end
