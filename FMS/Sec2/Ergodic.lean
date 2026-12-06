module

public import FMS.Sec2.RunMeasure
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The ergodic theorem for ratios along runs of a finite Markov chain

`ae_tendsto_ratio`: for every finite Markov chain and every start state, almost surely the ratio
`cumReward ω N / cumDuration ω N` converges (to `MPR ω`).

Mathlib has no ergodic theorem for Markov chains, so we prove it from the one-step Markov
property (`FMS.MarkovChain.integral_mul_step`) by a martingale argument that avoids BSCCs,
stationary distributions and the strong Markov property:

1. **Martingale SLLN.** For `H : S → S → ℝ` let `H̄(i) = ∑ⱼ P(i,j) H(i,j)`. The sums
   `martSum H ω N = ∑_{t<N} (H(ωₜ,ωₜ₊₁) - H̄(ωₜ))` have bounded martingale differences, so
   Hoeffding's lemma (row by row) and the one-step Markov property give
   `𝔼[exp(λ martSum N)] ≤ exp(N c λ² / 2)`. Chernoff and Borel–Cantelli then give
   `martSum H ω N / N → 0` a.s. (`ae_tendsto_martSum_div`).
2. **Harmonic functions.** If `Pg = g` then `g(ωₙ)` is a bounded martingale for the canonical
   filtration, so it converges a.s. (Doob, `ae_tendsto_harmonic`).
3. **Cesàro averages of `P`.** For `f : S → ℝ` the averages `Aₘ f = (1/m) ∑_{k<m} Pᵏ f` are
   bounded, and every cluster point `g` of `(Aₘ f)` satisfies `Pg = g` (Bolzano–Weierstrass,
   `exists_cesaro_near_harmonic`).
4. **Cesàro averages along runs.** By 1., `(1/N) ∑_{n<N} (f - Pᵏ f)(ωₙ) → 0` for each `k`, hence
   `(1/N) ∑_{n<N} (f - Aₘ f)(ωₙ) → 0`. With 2. and 3. the averages `(1/N) ∑_{n<N} f(ωₙ)` are
   a.s. Cauchy (`ae_tendsto_cesaro`).
5. `cumReward ω N = martSum r ω N + ∑_{n<N} r̄(ωₙ)` and the same for durations; the duration
   average is a.s. at least `min d > 0`, so the ratio converges.
-/

@[expose] public section

namespace FMS

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace MarkovChain

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-- One-step mean of an edge function: `H̄(i) = ∑ⱼ P(i,j) H(i,j)`. -/
def stepMean (H : S → S → ℝ) (i : S) : ℝ := ∑ j, M.P i j * H i j

/-- The martingale `∑_{t<N} (H(ωₜ,ωₜ₊₁) - H̄(ωₜ))`. -/
def martSum (H : S → S → ℝ) (ω : ℕ → S) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, (H (ω t) (ω (t + 1)) - M.stepMean H (ω t))

theorem martSum_succ (H : S → S → ℝ) (ω : ℕ → S) (N : ℕ) :
    M.martSum H ω (N + 1) = M.martSum H ω N + (H (ω N) (ω (N + 1)) - M.stepMean H (ω N)) := by
  simp [martSum, sum_range_succ]
  ring

theorem martSum_neg (H : S → S → ℝ) (ω : ℕ → S) (N : ℕ) :
    M.martSum (fun i j => -H i j) ω N = -M.martSum H ω N := by
  unfold martSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [stepMean, mul_neg, sum_neg_distrib]
  ring

theorem martSum_dep (H : S → S → ℝ) (N : ℕ) (ω ω' : ℕ → S) (h : ∀ k ≤ N, ω k = ω' k) :
    M.martSum H ω N = M.martSum H ω' N := by
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [h t ht.le, h (t + 1) ht]

omit [DecidableEq S] in
/-- A bound `|H| ≤ B`. -/
theorem exists_abs_le (H : S → S → ℝ) : ∃ B, 0 ≤ B ∧ ∀ i j, |H i j| ≤ B := by
  refine ⟨∑ i, ∑ j, |H i j|, sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _,
    fun i j => ?_⟩
  exact (single_le_sum (f := fun j => |H i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, |H i j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))

theorem abs_stepMean_le (H : S → S → ℝ) {B : ℝ} (hB : ∀ i j, |H i j| ≤ B) (i : S) :
    |M.stepMean H i| ≤ B := by
  unfold stepMean
  calc |∑ j, M.P i j * H i j| ≤ ∑ j, |M.P i j * H i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, M.P i j * B := sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (M.P_nonneg i j)]
        exact mul_le_mul_of_nonneg_left (hB i j) (M.P_nonneg i j)
    _ = B := by rw [← sum_mul, M.P_row_sum, one_mul]

/-! ### Step 3: Cesàro averages of the powers of `P` -/

/-- `P` acting on functions: `(P u)(i) = ∑ⱼ P(i,j) u(j)`. -/
def Pmul (u : S → ℝ) : S → ℝ := fun i => ∑ j, M.P i j * u j

/-- The Cesàro average `Aₘ f = (1/m) ∑_{k<m} Pᵏ f`. -/
noncomputable def cesaroOp (m : ℕ) (f : S → ℝ) : S → ℝ :=
  fun i => (m : ℝ)⁻¹ * ∑ k ∈ range m, (M.Pmul^[k] f) i

theorem norm_Pmul_le (u : S → ℝ) : ‖M.Pmul u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact M.abs_stepMean_le (fun _ j => u j) (fun _ j => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u j) i

theorem norm_iterate_Pmul_le (u : S → ℝ) (k : ℕ) : ‖M.Pmul^[k] u‖ ≤ ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact (M.norm_Pmul_le _).trans ih

theorem abs_avg_le {x : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ n, |x n| ≤ c) (N : ℕ) :
    |(N : ℝ)⁻¹ * ∑ n ∈ range N, x n| ≤ c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hNpos]
  calc |∑ n ∈ range N, x n| ≤ ∑ n ∈ range N, |x n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range N, c := sum_le_sum fun n _ => hx n
    _ = N * c := by simp

theorem norm_cesaroOp_le (m : ℕ) (f : S → ℝ) : ‖M.cesaroOp m f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_avg_le (norm_nonneg f) (fun k => ?_) m
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (M.norm_iterate_Pmul_le f k)

theorem Pmul_cesaroOp_sub (m : ℕ) (f : S → ℝ) (i : S) :
    M.Pmul (M.cesaroOp m f) i - M.cesaroOp m f i =
      (m : ℝ)⁻¹ * ((M.Pmul^[m] f) i - f i) := by
  have h1 : M.Pmul (M.cesaroOp m f) i =
      (m : ℝ)⁻¹ * ∑ k ∈ range m, (M.Pmul^[k + 1] f) i := by
    simp only [Pmul, cesaroOp, Function.iterate_succ_apply', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    ring
  rw [h1, cesaroOp, ← mul_sub, ← sum_sub_distrib, sum_range_sub (fun k => (M.Pmul^[k] f) i)]
  simp

theorem continuous_Pmul : Continuous M.Pmul :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- Every function `f` is uniformly close to some Cesàro average `Aₘ f` that is close to a
harmonic function `g = P g`. -/
theorem exists_cesaro_near_harmonic (f : S → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, 1 ≤ m ∧ ∃ g : S → ℝ, (∀ i, ∑ j, M.P i j * g j = g i) ∧
      ∀ i, |M.cesaroOp m f i - g i| ≤ ε := by
  let x : ℕ → S → ℝ := fun n => M.cesaroOp (n + 1) f
  have hx : ∀ n, x n ∈ Metric.closedBall (0 : S → ℝ) ‖f‖ := fun n => by
    rw [mem_closedBall_zero_iff]; exact M.norm_cesaroOp_le _ f
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hx
  have hdiff : Tendsto (fun n => M.Pmul (x n) - x n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 2 * ‖f‖ / ((n + 1 : ℕ) : ℝ)) (fun n => ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.sub_apply, M.Pmul_cesaroOp_sub, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast,
      div_eq_inv_mul]
    gcongr
    calc |(M.Pmul^[n + 1] f) i - f i| ≤ |(M.Pmul^[n + 1] f) i| + |f i| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := by
          gcongr
          · rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm _ i).trans (M.norm_iterate_Pmul_le f _)
          · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f i
      _ = 2 * ‖f‖ := by ring
  have h1 : Tendsto (fun n => M.Pmul (x (φ n))) atTop (𝓝 (M.Pmul a)) :=
    (M.continuous_Pmul.tendsto a).comp ha
  have h2 : Tendsto (fun n => M.Pmul (x (φ n))) atTop (𝓝 a) := by
    have := ha.add (hdiff.comp hφ.tendsto_atTop)
    simp only [add_zero] at this
    refine this.congr fun n => ?_
    simp
  have hPa : M.Pmul a = a := tendsto_nhds_unique h1 h2
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 ha ε hε).imp fun N h => h N le_rfl
  refine ⟨φ n + 1, Nat.le_add_left 1 _, a, fun i => congrFun hPa i, fun i => ?_⟩
  rw [← Real.norm_eq_abs]
  refine ((norm_le_pi_norm (x (φ n) - a) i).trans ?_)
  rw [← dist_eq_norm]
  exact hn.le

section Measure

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Extension of a history `x₀ … xₙ` to a run (constant `s` afterwards). -/
def extend (n : ℕ) (s : S) (x : Π _ : Iic n, S) : ℕ → S :=
  fun k => if h : k ≤ n then x ⟨k, mem_Iic.2 h⟩ else s

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem eq_comp_extend {E : Type*} {f : (ℕ → S) → E} {n : ℕ}
    (hf : ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → f ω = f ω') (s : S) :
    f = fun ω => (f ∘ extend n s) (Preorder.frestrictLe n ω) := by
  funext ω
  refine hf _ _ fun k hk => ?_
  simp [extend, hk]

omit [DecidableEq S] in
/-- A function of the first `n + 1` states is integrable. -/
theorem integrable_of_dep {f : (ℕ → S) → ℝ} {n : ℕ}
    (hf : ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → f ω = f ω') (μ : Measure (ℕ → S))
    [IsFiniteMeasure μ] (s : S) : Integrable f μ := by
  rw [eq_comp_extend hf s]
  have : Integrable (f ∘ extend n s) (μ.map (Preorder.frestrictLe n)) := Integrable.of_finite
  exact this.comp_measurable (Preorder.measurable_frestrictLe n)

omit [DecidableEq S] in
theorem measurable_of_dep {E : Type*} [MeasurableSpace E] {f : (ℕ → S) → E} {n : ℕ}
    (hf : ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → f ω = f ω') (s : S) : Measurable f := by
  rw [eq_comp_extend hf s]
  exact (measurable_of_countable (f ∘ extend n s)).comp (Preorder.measurable_frestrictLe n)

/-- One-step Markov property for a function `f` of the first `n + 1` states. -/
theorem integral_mul_step' (s : S) (n : ℕ) {f : (ℕ → S) → ℝ}
    (hf : ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → f ω = f ω') (H : S → S → ℝ) :
    ∫ ω, f ω * H (ω n) (ω (n + 1)) ∂(M.runMeasure s) =
      ∫ ω, f ω * ∑ j, M.P (ω n) j * H (ω n) j ∂(M.runMeasure s) := by
  rw [eq_comp_extend hf s]
  exact M.integral_mul_step s n _ H

/-! ### Step 1: the martingale strong law -/

/-- Hoeffding's lemma, row by row. -/
theorem exists_row_mgf_bound (H : S → S → ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ i,
    ∑ j, M.P i j * Real.exp (t * (H i j - M.stepMean H i)) ≤ Real.exp (c * t ^ 2 / 2) := by
  obtain ⟨B, -, hB⟩ := exists_abs_le H
  refine ⟨((‖2 * B - -(2 * B)‖₊ / 2) ^ 2 : NNReal) + 1, by positivity, fun t ht i => ?_⟩
  have hmem : ∀ᵐ j ∂(M.stepKernel i), H i j - M.stepMean H i ∈ Set.Icc (-(2 * B)) (2 * B) := by
    refine Eventually.of_forall fun j => ?_
    have h1 := abs_le.1 (hB i j)
    have h2 := abs_le.1 (M.abs_stepMean_le H hB i)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmean : (M.stepKernel i)[fun j => H i j - M.stepMean H i] = 0 := by
    rw [integral_stepKernel]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, M.P_row_sum, one_mul]
    simp [stepMean]
  have := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable _).aemeasurable hmem hmean ht
  rw [mgf, integral_stepKernel] at this
  refine this.trans (Real.exp_le_exp.2 ?_)
  push_cast
  gcongr
  linarith

theorem integral_exp_martSum_le (s : S) (H : S → S → ℝ) {c : ℝ}
    (hc : ∀ t : ℝ, 0 < t → ∀ i,
      ∑ j, M.P i j * Real.exp (t * (H i j - M.stepMean H i)) ≤ Real.exp (c * t ^ 2 / 2))
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∫ ω, Real.exp (t * M.martSum H ω N) ∂(M.runMeasure s) ≤ Real.exp (N * (c * t ^ 2 / 2)) := by
  induction N with
  | zero => simp [martSum]
  | succ N ih =>
    have hdep : ∀ ω ω' : ℕ → S, (∀ k ≤ N, ω k = ω' k) →
        Real.exp (t * M.martSum H ω N) = Real.exp (t * M.martSum H ω' N) :=
      fun ω ω' h => by rw [M.martSum_dep H N ω ω' h]
    simp_rw [martSum_succ, mul_add, Real.exp_add]
    rw [M.integral_mul_step' s N hdep (fun i j => Real.exp (t * (H i j - M.stepMean H i)))]
    calc ∫ ω, Real.exp (t * M.martSum H ω N) *
          ∑ j, M.P (ω N) j * Real.exp (t * (H (ω N) j - M.stepMean H (ω N))) ∂(M.runMeasure s)
        ≤ ∫ ω, Real.exp (t * M.martSum H ω N) * Real.exp (c * t ^ 2 / 2) ∂(M.runMeasure s) := by
          refine integral_mono (integrable_of_dep (n := N) (fun ω ω' h => ?_) _ s)
            (integrable_of_dep hdep _ s |>.mul_const _) fun ω => ?_
          · simp only [hdep ω ω' h, h N le_rfl]
          · exact mul_le_mul_of_nonneg_left (hc t ht _) (Real.exp_pos _).le
      _ = (∫ ω, Real.exp (t * M.martSum H ω N) ∂(M.runMeasure s)) * Real.exp (c * t ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (N * (c * t ^ 2 / 2)) * Real.exp (c * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((N + 1 : ℕ) * (c * t ^ 2 / 2)) := by
          rw [← Real.exp_add]; push_cast; ring_nf

/-- Upper deviations of `martSum` are eventually below `ε N`, almost surely. -/
theorem ae_eventually_martSum_lt (s : S) (H : S → S → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(M.runMeasure s), ∀ᶠ N in atTop, M.martSum H ω N < ε * N := by
  obtain ⟨c, hc0, hc⟩ := M.exists_row_mgf_bound H
  set t := ε / c with ht_def
  have ht : 0 < t := div_pos hε hc0
  set δ := ε ^ 2 / (2 * c)
  have hδ : 0 < δ := by positivity
  have hbound : ∀ N : ℕ, (M.runMeasure s).real {ω | ε * N ≤ M.martSum H ω N} ≤
      Real.exp (N * (-δ)) := by
    intro N
    have hint : Integrable (fun ω => Real.exp (t * M.martSum H ω N)) (M.runMeasure s) :=
      integrable_of_dep (n := N) (fun ω ω' h => by rw [M.martSum_dep H N ω ω' h]) _ s
    refine (measure_ge_le_exp_mul_mgf (ε * N) ht.le hint).trans ?_
    calc Real.exp (-t * (ε * N)) * mgf (fun ω => M.martSum H ω N) (M.runMeasure s) t
        ≤ Real.exp (-t * (ε * N)) * Real.exp (N * (c * t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (M.integral_exp_martSum_le s H hc ht N) (Real.exp_pos _).le
      _ = Real.exp (N * (-δ)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [ht_def, δ]
          field_simp
          ring
  have hsum : ∑' N : ℕ, (M.runMeasure s) {ω | ε * N ≤ M.martSum H ω N} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' N : ℕ, ENNReal.ofReal (Real.exp (N * (-δ)))) ?_
      (tsum_le_tsum fun N => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
        (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hδ))]
      exact ENNReal.ofReal_ne_top
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hbound N)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with N hN
  simpa using hN

/-- **Strong law for the martingale `martSum`**: `martSum H ω N / N → 0` almost surely. -/
theorem ae_tendsto_martSum_div (s : S) (H : S → S → ℝ) :
    ∀ᵐ ω ∂(M.runMeasure s), Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * M.martSum H ω N) atTop (𝓝 0) := by
  have h : ∀ᵐ ω ∂(M.runMeasure s), ∀ k : ℕ, ∀ᶠ N in atTop,
      M.martSum H ω N < (1 / (k + 1)) * N ∧
        M.martSum (fun i j => -H i j) ω N < (1 / (k + 1)) * N := by
    rw [ae_all_iff]
    intro k
    filter_upwards [M.ae_eventually_martSum_lt s H (ε := 1 / (k + 1)) (by positivity),
      M.ae_eventually_martSum_lt s (fun i j => -H i j) (ε := 1 / (k + 1)) (by positivity)]
      with ω h1 h2
    exact h1.and h2
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hω k).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2⟩, hN1⟩ := hN₀ N hN
  rw [martSum_neg] at h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rw [neg_lt, ← mul_neg, inv_mul_lt_iff₀ hNpos]
    calc -M.martSum H ω N < 1 / (k + 1) * N := h2
      _ < ε * N := mul_lt_mul_of_pos_right hk hNpos
      _ = N * ε := mul_comm _ _
  · rw [inv_mul_lt_iff₀ hNpos]
    calc M.martSum H ω N < 1 / (k + 1) * N := h1
      _ < ε * N := mul_lt_mul_of_pos_right hk hNpos
      _ = N * ε := mul_comm _ _

/-! ### Step 2: harmonic functions along runs converge -/

/-- If `P g = g`, then `g(ωₙ)` converges almost surely (it is a bounded martingale). -/
theorem ae_tendsto_harmonic (s : S) (g : S → ℝ) (hg : ∀ i, ∑ j, M.P i j * g j = g i) :
    ∀ᵐ ω ∂(M.runMeasure s), ∃ L, Tendsto (fun n => g (ω n)) atTop (𝓝 L) := by
  have hdep : ∀ n, ∀ ω ω' : ℕ → S, (∀ k ≤ n, ω k = ω' k) → g (ω n) = g (ω' n) :=
    fun n ω ω' h => by rw [h n le_rfl]
  have hmart : Martingale (fun n ω => g (ω n)) (Filtration.piLE (X := fun _ : ℕ => S))
      (M.runMeasure s) := by
    refine martingale_of_setIntegral_eq_succ (fun n => ?_)
      (fun n => integrable_of_dep (hdep n) _ s) fun n A hA => ?_
    · refine Measurable.stronglyMeasurable ?_
      rw [Filtration.piLE_eq_comap_frestrictLe]
      refine (measurable_of_countable g).comp fun t ht => ?_
      exact ⟨(fun x : (Π _ : Iic n, S) => x ⟨n, mem_Iic.2 le_rfl⟩) ⁻¹' t,
        measurable_pi_apply _ ht, rfl⟩
    · have hm : Measurable[Filtration.piLE n] (A.indicator fun _ => (1 : ℝ)) :=
        measurable_const.indicator hA
      have hA' : MeasurableSet A := Filtration.piLE.le n A hA
      have hdA := hm.dependsOn_of_piLE
      have hind : ∀ m : ℕ, A.indicator (fun ω => g (ω m)) =
          fun ω => A.indicator (fun _ => (1 : ℝ)) ω * g (ω m) := fun m => by
        funext ω; by_cases h : ω ∈ A <;> simp [h]
      rw [← integral_indicator hA', ← integral_indicator hA', hind, hind,
        M.integral_mul_step' s n (H := fun _ j => g j)
          (fun ω ω' h => hdA fun k hk => h k hk)]
      simp only [hg]
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → S => g (ω n)) 1 (M.runMeasure s) < ⊤ := by
    obtain ⟨B, -, hB⟩ := exists_abs_le fun (_ : S) j => g j
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B))
    refine (eLpNorm_le_of_ae_bound (C := B) (measurable_of_dep (hdep n) s).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hB (ω 0) (ω n)
  filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  exact ⟨_, hω⟩

/-! ### Step 4: Cesàro averages along runs -/

theorem ae_tendsto_avg_sub_Pmul (s : S) (u : S → ℝ) :
    ∀ᵐ ω ∂(M.runMeasure s), Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, (u (ω n) - M.Pmul u (ω n))) atTop (𝓝 0) := by
  filter_upwards [M.ae_tendsto_martSum_div s (fun _ j => u j)] with ω hω
  obtain ⟨B, -, hB⟩ := exists_abs_le fun (_ : S) j => u j
  have hdecomp : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ n ∈ range N, (u (ω n) - M.Pmul u (ω n)) =
      (N : ℝ)⁻¹ * M.martSum (fun _ j => u j) ω N + (N : ℝ)⁻¹ * (u (ω 0) - u (ω N)) := by
    intro N
    rw [← mul_add, ← sum_range_sub' (fun n => u (ω n)), martSum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    simp only [stepMean, Pmul]
    ring
  have hbd : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (u (ω 0) - u (ω N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => (2 * B) / (N : ℝ)) (fun N => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    gcongr
    calc |u (ω 0) - u (ω N)| ≤ |u (ω 0)| + |u (ω N)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB (ω 0) (ω 0)) (hB (ω 0) (ω N))
      _ = 2 * B := by ring
  have := hω.add hbd
  rw [add_zero] at this
  exact this.congr fun N => (hdecomp N).symm

theorem ae_tendsto_avg_sub_iterate (s : S) (f : S → ℝ) (k : ℕ) :
    ∀ᵐ ω ∂(M.runMeasure s), Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (ω n) - (M.Pmul^[k] f) (ω n))) atTop
      (𝓝 0) := by
  induction k with
  | zero => exact Eventually.of_forall fun ω => by simp
  | succ k ih =>
    filter_upwards [ih, M.ae_tendsto_avg_sub_Pmul s (M.Pmul^[k] f)] with ω h1 h2
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun N => ?_
    rw [← mul_add, ← sum_add_distrib, Function.iterate_succ_apply']
    congr 1
    refine sum_congr rfl fun n _ => ?_
    ring

theorem ae_tendsto_avg_sub_cesaroOp (s : S) (f : S → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ ω ∂(M.runMeasure s), Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (ω n) - M.cesaroOp m f (ω n))) atTop
      (𝓝 0) := by
  have h := ae_all_iff.2 (M.ae_tendsto_avg_sub_iterate s f)
  filter_upwards [h] with ω hω
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hsum := (tendsto_finsetSum (range m) fun k _ => hω k).const_mul ((m : ℝ)⁻¹)
  simp only [sum_const_zero, mul_zero] at hsum
  refine hsum.congr fun N => ?_
  have hpt : ∀ i, f i - M.cesaroOp m f i = (m : ℝ)⁻¹ * ∑ k ∈ range m, (f i - (M.Pmul^[k] f) i) := by
    intro i
    rw [cesaroOp, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hm']
  simp_rw [hpt, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun n _ => ?_
  ring

/-- **Ergodic theorem for state functions**: for every `f : S → ℝ`, the averages
`(1/N) ∑_{n<N} f(ωₙ)` converge almost surely. -/
theorem ae_tendsto_cesaro (s : S) (f : S → ℝ) :
    ∀ᵐ ω ∂(M.runMeasure s), ∃ L,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (ω n)) atTop (𝓝 L) := by
  have hex : ∀ k : ℕ, ∃ m, 1 ≤ m ∧ ∃ g : S → ℝ, (∀ i, ∑ j, M.P i j * g j = g i) ∧
      ∀ i, |M.cesaroOp m f i - g i| ≤ 1 / (k + 1) :=
    fun k => M.exists_cesaro_near_harmonic f (by positivity)
  choose m hm g hg hfg using hex
  have h1 := ae_all_iff.2 fun k => M.ae_tendsto_avg_sub_cesaroOp s f (hm k)
  have h2 := ae_all_iff.2 fun k => M.ae_tendsto_harmonic s (g k) (hg k)
  filter_upwards [h1, h2] with ω hω1 hω2
  set u : ℕ → ℝ := fun N => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (ω n)
  suffices hc : CauchySeq u from cauchySeq_tendsto_of_complete hc
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
  obtain ⟨L, hL⟩ := hω2 k
  have hv := Filter.Tendsto.cesaro hL
  have hev : ∀ᶠ N in atTop, |u N - L| < 3 * (ε / 8) := by
    filter_upwards [(Metric.tendsto_atTop.1 (hω1 k) (ε / 8) (by positivity)).elim
        fun N h => eventually_atTop.2 ⟨N, h⟩,
      (Metric.tendsto_atTop.1 hv (ε / 8) (by positivity)).elim
        fun N h => eventually_atTop.2 ⟨N, h⟩] with N hN1 hN2
    rw [Real.dist_eq, sub_zero] at hN1
    rw [Real.dist_eq] at hN2
    have hw := abs_avg_le (x := fun n => M.cesaroOp (m k) f (ω n) - g k (ω n))
      (by positivity) (fun n => hfg k (ω n)) N
    have hsplit : u N - L = (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (ω n) - M.cesaroOp (m k) f (ω n)) +
        (N : ℝ)⁻¹ * ∑ n ∈ range N, (M.cesaroOp (m k) f (ω n) - g k (ω n)) +
        ((N : ℝ)⁻¹ * ∑ n ∈ range N, g k (ω n) - L) := by
      simp only [u, sum_sub_distrib]
      ring
    rw [hsplit]
    calc _ ≤ _ := abs_add_three _ _ _
      _ < ε / 8 + ε / 8 + ε / 8 := by
          have : |(N : ℝ)⁻¹ * ∑ n ∈ range N, (M.cesaroOp (m k) f (ω n) - g k (ω n))| < ε / 8 :=
            lt_of_le_of_lt hw hk
          linarith
      _ = 3 * (ε / 8) := by ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have := hN n hn
  have := hN N le_rfl
  calc |u n - u N| ≤ |u n - L| + |L - u N| := abs_sub_le _ _ _
    _ < ε := by rw [abs_sub_comm L]; linarith

/-! ### Step 5: the ratio of rewards to durations -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem sum_edge_eq (H : S → S → ℝ) (ω : ℕ → S) (N : ℕ) :
    ∑ t ∈ range N, H (ω t) (ω (t + 1)) =
      M.martSum H ω N + ∑ t ∈ range N, M.stepMean H (ω t) := by
  simp [martSum, sum_sub_distrib]

/-- Averages of an edge function along runs converge almost surely. -/
theorem ae_tendsto_avg_edge (s : S) (H : S → S → ℝ) :
    ∀ᵐ ω ∂(M.runMeasure s), ∃ L, Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range N, H (ω t) (ω (t + 1))) atTop (𝓝 L) := by
  filter_upwards [M.ae_tendsto_martSum_div s H, M.ae_tendsto_cesaro s (M.stepMean H)]
    with ω h1 ⟨L, h2⟩
  refine ⟨L, ?_⟩
  have := h1.add h2
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [sum_edge_eq, mul_add]

/-- **The ratio converges almost surely** (to `MPR ω`). -/
theorem ae_tendsto_ratio (s : S) :
    ∀ᵐ ω ∂(M.runMeasure s),
      Tendsto (fun N => M.cumReward ω N / M.cumDuration ω N) atTop (𝓝 (M.MPR ω)) := by
  obtain ⟨δ, hδ, hd⟩ := M.exists_d_lower
  filter_upwards [M.ae_edge s, M.ae_tendsto_avg_edge s M.r, M.ae_tendsto_avg_edge s M.d]
    with ω hω ⟨Lr, hr⟩ ⟨Ld, hdur⟩
  have hLd : δ ≤ Ld := by
    refine ge_of_tendsto hdur (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_inv_mul_iff₀ hNpos, mul_comm]
    exact (mul_comm δ N).symm ▸ M.le_cumDuration hω hd N
  have hT : Tendsto (fun N => M.cumReward ω N / M.cumDuration ω N) atTop (𝓝 (Lr / Ld)) := by
    refine (hr.div hdur (by linarith)).congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN0 : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (show N ≠ 0 by omega))
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hN0]
    rfl
  have hMPR : M.MPR ω = Lr / Ld := hT.liminf_eq
  rwa [hMPR]

end Measure

end MarkovChain

end FMS

end
