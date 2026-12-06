module

public import FMS.Sec2.Ergodic
public import FMS.Statements.Sec2

/-!
# Soundness of the mean-payoff outcome

Proofs of the statements of `FMS/Statements/Sec2.lean`:

* `mpr_integrable`: `MPR` is a.s. bounded (every step of a run is a.s. an edge, on which
  `|r| ≤ B d`), hence integrable;
* `expectedMPR_mem_Icc`: if `a d ≤ r ≤ b d` on edges then a.s. `MPR ∈ [a, b]`;
* `mpr_ae_limit`: the ratio converges a.s. (`FMS.MarkovChain.ae_tendsto_ratio`, from
  `FMS/Sec2/Ergodic.lean`);
* `payoff_zero_sum`: the induced chain of player `1` is that of player `0` with negated
  rewards, and `liminf (-x) = -lim x` along convergent sequences.
-/

@[expose] public section

namespace FMS

open MeasureTheory ProbabilityTheory Filter Topology

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (M : MarkovChain S)

/-- If `a d ≤ r ≤ b d` on edges, then a.s. `MPR ∈ [a, b]`. -/
theorem ae_MPR_mem_Icc (s : S) {a b : ℝ}
    (hab : ∀ i j, 0 < M.P i j → a * M.d i j ≤ M.r i j ∧ M.r i j ≤ b * M.d i j) :
    ∀ᵐ ω ∂(M.runMeasure s), M.MPR ω ∈ Set.Icc a b := by
  filter_upwards [M.ae_edge s] with ω hω using M.MPR_mem_Icc hω hab

theorem integrable_MPR (s : S) : Integrable M.MPR (M.runMeasure s) := by
  obtain ⟨B, hB⟩ := M.exists_ratio_bound
  refine Integrable.of_bound M.measurable_MPR.aestronglyMeasurable B ?_
  filter_upwards [M.ae_MPR_mem_Icc s hB] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by simpa using hω.1, hω.2⟩

theorem expectedMPR_mem_Icc' (s : S) {a b : ℝ}
    (hab : ∀ i j, 0 < M.P i j → a * M.d i j ≤ M.r i j ∧ M.r i j ≤ b * M.d i j) :
    M.expectedMPR s ∈ Set.Icc a b := by
  have h := M.ae_MPR_mem_Icc s hab
  have hi := M.integrable_MPR s
  constructor
  · have := integral_mono_ae (integrable_const a) hi (h.mono fun _ h => h.1)
    simpa [expectedMPR] using this
  · have := integral_mono_ae hi (integrable_const b) (h.mono fun _ h => h.2)
    simpa [expectedMPR] using this

/-- `runMeasure` only depends on the transition matrix. -/
theorem runMeasure_congr {M' : MarkovChain S}
    (hP : M'.P = M.P) (s : S) : M'.runMeasure s = M.runMeasure s := by
  obtain ⟨P, r, d, h1, h2, h3⟩ := M
  obtain ⟨P', r', d', h1', h2', h3'⟩ := M'
  subst hP
  rfl

/-- Negating the rewards negates the expected mean-payoff ratio (this uses that the liminf in
`MPR` is a.s. a limit). -/
theorem expectedMPR_neg {M' : MarkovChain S} (hP : M'.P = M.P) (hd : M'.d = M.d)
    (hr : ∀ i j, M'.r i j = -M.r i j) (s : S) : M'.expectedMPR s = -M.expectedMPR s := by
  unfold expectedMPR
  rw [M.runMeasure_congr hP, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [M.ae_tendsto_ratio s] with ω hω
  have hT : Tendsto (fun N => M'.cumReward ω N / M'.cumDuration ω N) atTop (𝓝 (-M.MPR ω)) := by
    refine hω.neg.congr fun N => ?_
    simp [cumReward, cumDuration, hr, hd, neg_div]
  exact hT.liminf_eq

end MarkovChain

namespace Game

variable {S : Type*} {A : Type*} {Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [Fintype Sig] [DecidableEq Sig]

omit [DecidableEq S] [DecidableEq Sig] in
theorem inducedRewardMass_one_eq_neg (G : Game 2 S A Sig) (hG : G.IsZeroSum)
    (σ : FMProfile 2 A Sig) (X Y : G.InducedState σ) :
    G.inducedRewardMass σ 1 X Y = -G.inducedRewardMass σ 0 X Y := by
  unfold inducedRewardMass
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases (G.trans X.1 a).nonneg (c, Y.2.2, Y.1) |>.lt_or_eq with h | h
  · have := hG _ _ _ _ _ h
    have : ((c 1 : ℚ) : ℝ) = -((c 0 : ℚ) : ℝ) := by rw [this]; push_cast; ring
    rw [this]; ring
  · rw [← h]; ring

theorem payoff_one_eq_neg (G : Game 2 S A Sig) (hG : G.IsZeroSum) (σ : FMProfile 2 A Sig) :
    G.payoff σ 1 = -G.payoff σ 0 := by
  unfold payoff
  refine (G.inducedChain σ 0).expectedMPR_neg (M' := G.inducedChain σ 1) rfl rfl
    (fun X Y => ?_) _
  simp only [inducedChain]
  rw [G.inducedRewardMass_one_eq_neg hG, neg_div]

end Game

namespace Sec2

theorem mpr_ae_limit : Statements.mpr_ae_limit_stmt :=
  fun _ _ _ _ _ M s => M.ae_tendsto_ratio s

theorem payoff_zero_sum : Statements.payoff_zero_sum_stmt :=
  fun G hG σ => G.payoff_one_eq_neg hG σ

theorem mpr_integrable : Statements.mpr_integrable_stmt :=
  fun _ _ _ _ _ M s => M.integrable_MPR s

theorem expectedMPR_mem_Icc : Statements.expectedMPR_mem_Icc_stmt :=
  fun _ _ _ _ _ M _ _ hab s => M.expectedMPR_mem_Icc' s hab

end Sec2

end FMS

end
