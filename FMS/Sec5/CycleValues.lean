module

public import FMS.Sec2.Cycles
public import FMS.Statements.Sec5.CycleValues

/-!
# Lemma 5.3: the expected mean-payoff ratio from a recurrent state

`lemma_5_3`: if `s` is recurrent, `𝔼_s[MPR] = 𝔼_s[XRS{s}] / 𝔼_s[XDS{s}]`.

The paper's proof cuts runs into i.i.d. return cycles (strong Markov
property) and applies the strong law of large numbers. We avoid the strong Markov property:

1. Let `λ = 𝔼_s[XRS] / 𝔼_s[XDS]` (the denominator is positive,
   `IsRecurrent.expectedCycleDuration_pos`) and `f = r - λ d`.
2. Let `u` solve the cycle linear system `u y = f̄ y + ∑ⱼ P(y,j) [j ≠ s] u j` on the BSCC `C ∋ s`
   (`exists_killed_solution`). By first-step analysis (`integral_hitSum`),
   `u s = 𝔼_s[∑_{t<T} f] = 𝔼_s[XRS] - λ 𝔼_s[XDS] = 0`. Hence `f̄ = u - P u` on `C`: `u` solves
   the Poisson equation.
3. Along a run (which stays in `C`), `∑_{t<N} f(ω_t, ω_{t+1}) = martSum f N + ∑_{t<N} (u - P u)(ω_t)`,
   and both terms are `o(N)` almost surely (`ae_tendsto_martSum_div`,
   `ae_tendsto_avg_sub_Pmul`). Since `cumDuration ≥ N δ`, the ratio
   `cumReward / cumDuration` tends to `λ` almost surely, so `MPR = λ` almost surely.
-/

@[expose] public section

namespace FMS

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (M : MarkovChain S)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If the averages of `cumReward - λ cumDuration` tend to `0`, the ratio tends to `λ`. -/
theorem tendsto_ratio_of_tendsto_avg {ω : ℕ → S} (hω : ∀ n, 0 < M.P (ω n) (ω (n + 1)))
    {lam : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (M.cumReward ω N - lam * M.cumDuration ω N)) atTop
      (𝓝 0)) :
    Tendsto (fun N => M.cumReward ω N / M.cumDuration ω N) atTop (𝓝 lam) := by
  obtain ⟨δ, hδ, hd⟩ := M.exists_d_lower
  have hdiff : Tendsto (fun N => M.cumReward ω N / M.cumDuration ω N - lam) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ =>
      δ⁻¹ * |(N : ℝ)⁻¹ * (M.cumReward ω N - lam * M.cumDuration ω N)|) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hD : N * δ ≤ M.cumDuration ω N := M.le_cumDuration hω hd N
      have hDpos : 0 < M.cumDuration ω N := lt_of_lt_of_le (by positivity) hD
      have hkey : M.cumReward ω N / M.cumDuration ω N - lam =
          (M.cumReward ω N - lam * M.cumDuration ω N) / M.cumDuration ω N := by
        field_simp
      rw [Real.norm_eq_abs, hkey, abs_div, abs_of_pos hDpos, abs_mul,
        abs_of_pos (inv_pos.2 hNpos), div_le_iff₀ hDpos]
      calc |M.cumReward ω N - lam * M.cumDuration ω N|
          = δ⁻¹ * ((N : ℝ)⁻¹ * |M.cumReward ω N - lam * M.cumDuration ω N|) * ((N : ℝ) * δ) := by
            field_simp
        _ ≤ δ⁻¹ * ((N : ℝ)⁻¹ * |M.cumReward ω N - lam * M.cumDuration ω N|) *
            M.cumDuration ω N := by
            gcongr
    · simpa using (h.abs).const_mul δ⁻¹
  simpa using hdiff.add_const lam

/-- **Lemma 5.3** for a state `s` of a BSCC `C`. -/
theorem expectedMPR_eq_cycleRatio {C : Set S} (hC : M.IsBSCC C) {s : S} (hs : s ∈ C) :
    M.expectedMPR s = M.expectedCycleReward s / M.expectedCycleDuration s := by
  have hrec : M.IsRecurrent s := ⟨C, hC, hs⟩
  set lam := M.expectedCycleReward s / M.expectedCycleDuration s with hlam
  have hD := hrec.expectedCycleDuration_pos
  let f : S → S → ℝ := fun i j => M.r i j - lam * M.d i j
  obtain ⟨u, hu⟩ := M.exists_killed_solution hC hs (M.stepMean f)
  -- first-step analysis: `u s = 𝔼[XRS] - λ 𝔼[XDS] = 0`
  have hus : u s = 0 := by
    rw [← M.integral_hitSum hC hs hs f hu]
    have : hitSum s f = fun ω => M.cycleReward s ω - lam * M.cycleDuration s ω := by
      funext ω
      simp only [hitSum, f, cycleReward_eq_hitSum, cycleDuration_eq_hitSum,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, integral_sub hrec.integrable_cycleReward
      (hrec.integrable_cycleDuration.const_mul lam), integral_const_mul]
    change M.expectedCycleReward s - lam * M.expectedCycleDuration s = 0
    rw [hlam, div_mul_cancel₀ _ hD.ne', sub_self]
  -- the Poisson equation `f̄ = u - P u` on `C`
  have hpois : ∀ y ∈ C, M.stepMean f y = u y - M.Pmul u y := by
    intro y hy
    have hk (j : S) : (if j = s then 0 else u j) = u j := by
      split_ifs with hj
      · simp [hj, hus]
      · rfl
    apply eq_sub_of_add_eq
    simpa only [killedMul, Pmul, hk] using (hu y hy).symm
  -- almost surely the ratio tends to `λ`
  have hae : ∀ᵐ ω ∂(M.runMeasure s), M.MPR ω = lam := by
    filter_upwards [M.ae_mem_of_closed hC.2.1 hs, M.ae_edge s, M.ae_tendsto_martSum_div s f,
      M.ae_tendsto_avg_sub_Pmul s u, M.ae_tendsto_ratio s] with ω hC' he h1 h2 hMPR
    have hsum : ∀ N : ℕ, (N : ℝ)⁻¹ * (M.cumReward ω N - lam * M.cumDuration ω N) =
        (N : ℝ)⁻¹ * M.martSum f ω N +
          (N : ℝ)⁻¹ * ∑ n ∈ range N, (u (ω n) - M.Pmul u (ω n)) := by
      intro N
      rw [← mul_add]
      congr 1
      have := M.sum_edge_eq f ω N
      simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
      rw [cumReward, cumDuration, this]
      congr 1
      exact Finset.sum_congr rfl fun n _ => hpois _ (hC' n)
    have hT := M.tendsto_ratio_of_tendsto_avg he (lam := lam)
      (by simpa [hsum] using h1.add h2)
    exact tendsto_nhds_unique hMPR hT
  rw [expectedMPR, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end MarkovChain

namespace Sec5

theorem lemma_5_3 : Statements.lemma_5_3_stmt := by
  intro S _ _ _ _ M s ⟨C, hC, hs⟩
  exact M.expectedMPR_eq_cycleRatio hC hs

end Sec5

end FMS

end
