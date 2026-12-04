module

public import FMS.Defs.MeanPayoff
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Runs of a finite Markov chain: basic facts

* `integral_mul_step`: the one-step Markov property of `runMeasure` in integral form, from
  Mathlib's `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`;
* `ae_edge`: almost surely every step of a run is an edge (`P > 0`);
* deterministic bounds along runs that only use edges: `le_cumDuration`, `ratio_mem_Icc`,
  `MPR_mem_Icc`, `exists_ratio_bound`.
-/

@[expose] public section

namespace FMS

open MeasureTheory ProbabilityTheory Filter Finset

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (M : MarkovChain S)

/-- Expectation of `h` under row `i`, i.e. `∑ⱼ P(i,j) h(j)`. -/
theorem integral_stepKernel (i : S) (h : S → ℝ) :
    ∫ y, h y ∂(M.stepKernel i) = ∑ j, M.P i j * h j := by
  change ∫ y, h y ∂((M.row i).toPMF.toMeasure) = _
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [row, ENNReal.toReal_ofReal (M.P_nonneg i j)]

/-- **One-step Markov property** (integral form): conditionally on the history up to time `n`,
the next state is distributed according to row `ω n` of `P`. -/
theorem integral_mul_step (s : S) (n : ℕ) (G : (Π _ : Iic n, S) → ℝ) (H : S → S → ℝ) :
    ∫ ω, G (Preorder.frestrictLe n ω) * H (ω n) (ω (n + 1)) ∂(M.runMeasure s) =
      ∫ ω, G (Preorder.frestrictLe n ω) * ∑ j, M.P (ω n) j * H (ω n) j ∂(M.runMeasure s) := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => S) (μ₀ := Measure.dirac s) (κ := M.histKernel) (a := n)
  let F : (Π _ : Iic n, S) × S → ℝ := fun p => G p.1 * H (p.1 ⟨n, mem_Iic.2 le_rfl⟩) p.2
  have h1 : ∫ ω, G (Preorder.frestrictLe n ω) * H (ω n) (ω (n + 1)) ∂(M.runMeasure s) =
      ∫ p, F p ∂((M.runMeasure s).map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map (by fun_prop) (measurable_of_countable F).aestronglyMeasurable]
    rfl
  rw [h1, runMeasure, ← key, Measure.integral_compProd Integrable.of_finite]
  rw [integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
  congr 1 with ω
  simp only [F]
  rw [integral_const_mul]
  congr 1
  simp only [histKernel, Kernel.comap_apply]
  rw [integral_stepKernel]
  rfl

/-- Unconditional version of `integral_mul_step`. -/
theorem integral_step (s : S) (n : ℕ) (H : S → S → ℝ) :
    ∫ ω, H (ω n) (ω (n + 1)) ∂(M.runMeasure s) =
      ∫ ω, ∑ j, M.P (ω n) j * H (ω n) j ∂(M.runMeasure s) := by
  simpa using M.integral_mul_step s n (fun _ => 1) H

omit [DecidableEq S] in
theorem measurable_edgeFun (H : S → S → ℝ) (n : ℕ) :
    Measurable fun ω : ℕ → S => H (ω n) (ω (n + 1)) := by
  have h : Measurable (Function.uncurry H) := measurable_of_countable _
  fun_prop

/-- Almost surely, every step of a run follows an edge (`P(ωₙ, ωₙ₊₁) > 0`). -/
theorem ae_edge (s : S) : ∀ᵐ ω ∂(M.runMeasure s), ∀ n, 0 < M.P (ω n) (ω (n + 1)) := by
  rw [ae_all_iff]
  intro n
  let H : S → S → ℝ := fun i j => if M.P i j = 0 then 1 else 0
  have hH : ∫ ω, H (ω n) (ω (n + 1)) ∂(M.runMeasure s) = 0 := by
    rw [integral_step]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : M.P (ω n) j = 0 <;> simp [H, h]
  have hnn : 0 ≤ᵐ[M.runMeasure s] fun ω => H (ω n) (ω (n + 1)) :=
    Eventually.of_forall fun ω => by simp only [H]; split_ifs <;> norm_num
  have hint : Integrable (fun ω => H (ω n) (ω (n + 1))) (M.runMeasure s) := by
    refine Integrable.of_bound (C := 1) (measurable_edgeFun H n).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [H]; split_ifs <;> norm_num
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hH
  filter_upwards [this] with ω hω
  have h0 : ¬ M.P (ω n) (ω (n + 1)) = 0 := by
    intro h; simp [H, h] at hω
  exact lt_of_le_of_ne (M.P_nonneg _ _) (Ne.symm h0)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A positive lower bound for durations on edges. -/
theorem exists_d_lower : ∃ δ > 0, ∀ i j, 0 < M.P i j → δ ≤ M.d i j := by
  classical
  let E : Finset (S × S) := Finset.univ.filter fun p => 0 < M.P p.1 p.2
  by_cases hE : E.Nonempty
  · refine ⟨E.inf' hE fun p => M.d p.1 p.2, ?_, fun i j h => ?_⟩
    · show 0 < _
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact M.d_pos _ _ (Finset.mem_filter.1 hp).2
    · exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩)
  · refine ⟨1, one_pos, fun i j h => absurd ⟨(i, j), ?_⟩ hE⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem cumReward_succ (ω : ℕ → S) (N : ℕ) :
    M.cumReward ω (N + 1) = M.cumReward ω N + M.r (ω N) (ω (N + 1)) := by
  simp [cumReward, Finset.sum_range_succ]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem cumDuration_succ (ω : ℕ → S) (N : ℕ) :
    M.cumDuration ω (N + 1) = M.cumDuration ω N + M.d (ω N) (ω (N + 1)) := by
  simp [cumDuration, Finset.sum_range_succ]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Along a run that only uses edges, the total duration of `N` steps is at least `N δ`. -/
theorem le_cumDuration {ω : ℕ → S} (hω : ∀ n, 0 < M.P (ω n) (ω (n + 1))) {δ : ℝ}
    (hδ : ∀ i j, 0 < M.P i j → δ ≤ M.d i j) (N : ℕ) : N * δ ≤ M.cumDuration ω N := by
  unfold cumDuration
  calc (N : ℝ) * δ = ∑ _i ∈ Finset.range N, δ := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hδ _ _ (hω i)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If `a d ≤ r ≤ b d` on edges, then along a run that only uses edges every ratio
`cumReward / cumDuration` with `N ≥ 1` lies in `[a, b]`. -/
theorem ratio_mem_Icc {ω : ℕ → S} (hω : ∀ n, 0 < M.P (ω n) (ω (n + 1))) {a b : ℝ}
    (hab : ∀ i j, 0 < M.P i j → a * M.d i j ≤ M.r i j ∧ M.r i j ≤ b * M.d i j)
    {N : ℕ} (hN : 1 ≤ N) :
    M.cumReward ω N / M.cumDuration ω N ∈ Set.Icc a b := by
  obtain ⟨δ, hδ, hd⟩ := M.exists_d_lower
  have hpos : 0 < M.cumDuration ω N :=
    lt_of_lt_of_le (by positivity) (M.le_cumDuration hω hd N)
  have h1 : a * M.cumDuration ω N ≤ M.cumReward ω N := by
    unfold cumDuration cumReward
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hab _ _ (hω i)).1
  have h2 : M.cumReward ω N ≤ b * M.cumDuration ω N := by
    unfold cumDuration cumReward
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hab _ _ (hω i)).2
  exact ⟨(le_div_iff₀ hpos).2 h1, (div_le_iff₀ hpos).2 h2⟩

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Under the same hypothesis, `MPR ω ∈ [a, b]`. -/
theorem MPR_mem_Icc {ω : ℕ → S} (hω : ∀ n, 0 < M.P (ω n) (ω (n + 1))) {a b : ℝ}
    (hab : ∀ i j, 0 < M.P i j → a * M.d i j ≤ M.r i j ∧ M.r i j ≤ b * M.d i j) :
    M.MPR ω ∈ Set.Icc a b := by
  have hev : ∀ᶠ N in atTop, M.cumReward ω N / M.cumDuration ω N ∈ Set.Icc a b :=
    eventually_atTop.2 ⟨1, fun N hN => M.ratio_mem_Icc hω hab hN⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop fun N => M.cumReward ω N / M.cumDuration ω N :=
    isBoundedUnder_of_eventually_ge (hev.mono fun _ h => h.1)
  have hhi : IsBoundedUnder (· ≤ ·) atTop fun N => M.cumReward ω N / M.cumDuration ω N :=
    isBoundedUnder_of_eventually_le (hev.mono fun _ h => h.2)
  refine ⟨le_liminf_of_le hhi.isCoboundedUnder_ge (hev.mono fun _ h => h.1), ?_⟩
  exact liminf_le_of_frequently_le (hev.mono fun _ h => h.2).frequently hlo

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A uniform bound: `|r| ≤ B d` on edges. -/
theorem exists_ratio_bound : ∃ B : ℝ, ∀ i j, 0 < M.P i j →
    -B * M.d i j ≤ M.r i j ∧ M.r i j ≤ B * M.d i j := by
  obtain ⟨δ, hδ, hd⟩ := M.exists_d_lower
  let R : ℝ := ∑ i, ∑ j, |M.r i j|
  have hR : ∀ i j, |M.r i j| ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => |M.r i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |M.r i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨R / δ, fun i j h => ?_⟩
  have hdd : 1 ≤ M.d i j / δ := (one_le_div hδ).2 (hd i j h)
  have : R ≤ R / δ * M.d i j := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact le_mul_of_one_le_right hR0 hdd
  constructor
  · have := (abs_le.1 (hR i j)).1; linarith
  · have := (abs_le.1 (hR i j)).2; linarith

end MarkovChain

end FMS

end
