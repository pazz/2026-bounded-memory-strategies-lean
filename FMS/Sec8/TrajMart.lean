module

public import FMS.Sec8.Traj
public import FMS.Sec2.Ergodic

/-!
# Martingale strong law and bounded submartingales on trajectory measures

For a trajectory measure of finite stage distributions `D`, the sums
`mSum F ω N = ∑_{t<N} (F t ω (ω (t+1)) - ∑_y D t (ω|≤t) y · F t ω y)`, for bounded `F t` depending
on the prefix through `t`, satisfy `mSum F ω N / N → 0` almost surely (`ae_tendsto_mSum_div`).
The proof is that of `FMS.MarkovChain.ae_tendsto_martSum_div` (Hoeffding row by row, Chernoff,
Borel–Cantelli) with history-dependent stage laws. `ae_tendsto_of_sub` gives the almost sure
convergence of `φ (ω t)` for `φ` subharmonic along the stage laws (Doob).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Traj

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (D₀ : Distr X) (D : (n : ℕ) → ((i : Iic n) → X) → Distr X)
  (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]
  (hκ : ∀ n z, κ n z = (D n z).toPMF.toMeasure)

/-- Conditional mean of the next increment. -/
noncomputable def condMean (F : ℕ → (ℕ → X) → X → ℝ) (t : ℕ) (ω : ℕ → X) : ℝ :=
  ∑ y, D t (Preorder.frestrictLe t ω) y * F t ω y

/-- The martingale of centred increments. -/
noncomputable def mSum (F : ℕ → (ℕ → X) → X → ℝ) (ω : ℕ → X) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, (F t ω (ω (t + 1)) - condMean D F t ω)

/-- Hoeffding's lemma for one finite stage law. -/
theorem hoeffding_row (B : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (q : Distr X) (f : X → ℝ), (∀ y, |f y| ≤ B) →
    ∀ s : ℝ, 0 < s →
      ∑ y, q y * Real.exp (s * (f y - ∑ y', q y' * f y')) ≤ Real.exp (c * s ^ 2 / 2) := by
  refine ⟨((‖2 * |B| - -(2 * |B|)‖₊ / 2) ^ 2 : NNReal) + 1, by positivity, fun q f hf s hs => ?_⟩
  have hm : |∑ y', q y' * f y'| ≤ |B| := by
    calc |∑ y', q y' * f y'| ≤ ∑ y', q y' * |B| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (q.nonneg y)]
          exact mul_le_mul_of_nonneg_left ((hf y).trans (le_abs_self B)) (q.nonneg y)
      _ = |B| := by rw [← Finset.sum_mul, q.sum_eq_one, one_mul]
  have hmem : ∀ᵐ y ∂q.toPMF.toMeasure, f y - ∑ y', q y' * f y' ∈
      Set.Icc (-(2 * |B|)) (2 * |B|) := by
    refine Eventually.of_forall fun y => ?_
    have h1 := abs_le.1 ((hf y).trans (le_abs_self B))
    have h2 := abs_le.1 hm
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmean : ∫ y, (f y - ∑ y', q y' * f y') ∂q.toPMF.toMeasure = 0 := by
    rw [FMS.Traj.integral_toPMF]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, q.sum_eq_one, one_mul, sub_self]
  have := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (measurable_of_countable _).aemeasurable hmem hmean hs
  rw [mgf, FMS.Traj.integral_toPMF] at this
  refine this.trans (Real.exp_le_exp.2 ?_)
  push_cast
  gcongr
  linarith

variable {D}

theorem condMean_dep {F : ℕ → (ℕ → X) → X → ℝ}
    (hF : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) → F t ω y = F t ω' y) (t : ℕ) (ω ω' : ℕ → X)
    (h : ∀ i ≤ t, ω i = ω' i) : condMean D F t ω = condMean D F t ω' := by
  have : Preorder.frestrictLe t ω = Preorder.frestrictLe t ω' := by
    funext i; exact h i.1 (mem_Iic.1 i.2)
  simp only [condMean, this, hF t ω ω' _ h]

theorem mSum_dep {F : ℕ → (ℕ → X) → X → ℝ}
    (hF : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) → F t ω y = F t ω' y) (N : ℕ) (ω ω' : ℕ → X)
    (h : ∀ i ≤ N, ω i = ω' i) : mSum D F ω N = mSum D F ω' N := by
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  rw [hF t ω ω' _ fun i hi => h i (by omega), h (t + 1) (by omega),
    condMean_dep hF t ω ω' fun i hi => h i (by omega)]

include hκ in
theorem integral_exp_mSum_le {F : ℕ → (ℕ → X) → X → ℝ}
    (hF : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) → F t ω y = F t ω' y) {B : ℝ}
    (hB : ∀ t ω y, |F t ω y| ≤ B) {c : ℝ}
    (hc : ∀ (q : Distr X) (f : X → ℝ), (∀ y, |f y| ≤ B) → ∀ s : ℝ, 0 < s →
      ∑ y, q y * Real.exp (s * (f y - ∑ y', q y' * f y')) ≤ Real.exp (c * s ^ 2 / 2))
    {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∫ ω, Real.exp (s * mSum D F ω N) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ)
      ≤ Real.exp (N * (c * s ^ 2 / 2)) := by
  have x₀ : X := Classical.choice (nonempty_of_distr D₀)
  induction N with
  | zero => simp [mSum]
  | succ N ih =>
    have hdep : ∀ ω ω' : ℕ → X, (∀ k ≤ N, ω k = ω' k) →
        Real.exp (s * mSum D F ω N) = Real.exp (s * mSum D F ω' N) :=
      fun ω ω' h => by rw [mSum_dep hF N ω ω' h]
    have e : ∀ ω, Real.exp (s * mSum D F ω (N + 1)) =
        (fun ω y => Real.exp (s * mSum D F ω N) *
          Real.exp (s * (F N ω y - condMean D F N ω))) ω (ω (N + 1)) := by
      intro ω
      simp only [mSum, sum_range_succ, mul_add, Real.exp_add]
    simp_rw [e]
    have hstep := integral_dep_succ D₀ D κ hκ N (fun ω y => Real.exp (s * mSum D F ω N) *
          Real.exp (s * (F N ω y - condMean D F N ω))) (fun ω ω' y h => by
      simp only [hdep ω ω' h, hF N ω ω' y h, condMean_dep hF N ω ω' h])
    simp only at hstep
    rw [hstep]
    calc ∫ ω, ∑ y, D N (Preorder.frestrictLe N ω) y * (Real.exp (s * mSum D F ω N) *
          Real.exp (s * (F N ω y - condMean D F N ω))) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ)
        ≤ ∫ ω, Real.exp (s * mSum D F ω N) * Real.exp (c * s ^ 2 / 2) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) := by
          refine integral_mono (FMS.MarkovChain.integrable_of_dep (n := N) (fun ω ω' h => ?_) _ x₀)
            (FMS.MarkovChain.integrable_of_dep hdep _ x₀ |>.mul_const _) fun ω => ?_
          · have hpre : Preorder.frestrictLe N ω = Preorder.frestrictLe N ω' := by
              funext i; exact h i.1 (mem_Iic.1 i.2)
            simp only [hpre, hdep ω ω' h, hF N ω ω' _ h, condMean_dep hF N ω ω' h]
          · simp only [mul_left_comm _ (Real.exp (s * mSum D F ω N))]
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hc _ _ (fun y => hB N ω y) s hs)
              (Real.exp_pos _).le
      _ = (∫ ω, Real.exp (s * mSum D F ω N) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ)) * Real.exp (c * s ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (N * (c * s ^ 2 / 2)) * Real.exp (c * s ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((N + 1 : ℕ) * (c * s ^ 2 / 2)) := by
          rw [← Real.exp_add]; push_cast; ring_nf

include hκ in
theorem ae_eventually_mSum_lt {F : ℕ → (ℕ → X) → X → ℝ}
    (hF : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) → F t ω y = F t ω' y) {B : ℝ}
    (hB : ∀ t ω y, |F t ω y| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ),
      ∀ᶠ N in atTop, mSum D F ω N < ε * N := by
  set μ := Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ
  have x₀ : X := Classical.choice (nonempty_of_distr D₀)
  obtain ⟨c, hc0, hc⟩ := hoeffding_row (X := X) B
  set t := ε / c with ht_def
  have ht : 0 < t := div_pos hε hc0
  set δ := ε ^ 2 / (2 * c)
  have hδ : 0 < δ := by positivity
  have hbound : ∀ N : ℕ, μ.real {ω | ε * N ≤ mSum D F ω N} ≤ Real.exp (N * (-δ)) := by
    intro N
    have hint : Integrable (fun ω => Real.exp (t * mSum D F ω N)) μ :=
      FMS.MarkovChain.integrable_of_dep (n := N) (fun ω ω' h => by rw [mSum_dep hF N ω ω' h]) _ x₀
    refine (measure_ge_le_exp_mul_mgf (ε * N) ht.le hint).trans ?_
    calc Real.exp (-t * (ε * N)) * mgf (fun ω => mSum D F ω N) μ t
        ≤ Real.exp (-t * (ε * N)) * Real.exp (N * (c * t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (integral_exp_mSum_le D₀ κ hκ hF hB hc ht N)
            (Real.exp_pos _).le
      _ = Real.exp (N * (-δ)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [ht_def, δ]
          field_simp
          ring
  have hsum : ∑' N : ℕ, μ {ω | ε * N ≤ mSum D F ω N} ≠ ⊤ := by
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

theorem mSum_neg (F : ℕ → (ℕ → X) → X → ℝ) (ω : ℕ → X) (N : ℕ) :
    mSum D (fun t ω y => -F t ω y) ω N = -mSum D F ω N := by
  simp only [mSum, condMean, mul_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_neg_distrib]
  ring

include hκ in
/-- **Martingale strong law.** -/
theorem ae_tendsto_mSum_div {F : ℕ → (ℕ → X) → X → ℝ}
    (hF : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) → F t ω y = F t ω' y) {B : ℝ}
    (hB : ∀ t ω y, |F t ω y| ≤ B) :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * mSum D F ω N) atTop (𝓝 0) := by
  have hF' : ∀ t ω ω' y, (∀ i ≤ t, ω i = ω' i) →
      (fun t ω y => -F t ω y) t ω y = (fun t ω y => -F t ω y) t ω' y :=
    fun t ω ω' y h => by simp only [hF t ω ω' y h]
  have hB' : ∀ t ω y, |(fun t ω y => -F t ω y) t ω y| ≤ B := fun t ω y => by
    simp only [abs_neg]; exact hB t ω y
  have h : ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ), ∀ k : ℕ,
      ∀ᶠ N in atTop, mSum D F ω N < (1 / (k + 1)) * N ∧
        mSum D (fun t ω y => -F t ω y) ω N < (1 / (k + 1)) * N := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_eventually_mSum_lt D₀ κ hκ hF hB (ε := 1 / (k + 1)) (by positivity),
      ae_eventually_mSum_lt D₀ κ hκ hF' hB' (ε := 1 / (k + 1)) (by positivity)] with ω h1 h2
    exact h1.and h2
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hω k).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨h1, h2⟩, hN1⟩ := hN₀ N hN
  rw [mSum_neg] at h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rw [neg_lt, ← mul_neg, inv_mul_lt_iff₀ hNpos]
    calc -mSum D F ω N < 1 / (k + 1) * N := h2
      _ < ε * N := mul_lt_mul_of_pos_right hk hNpos
      _ = N * ε := mul_comm _ _
  · rw [inv_mul_lt_iff₀ hNpos]
    calc mSum D F ω N < 1 / (k + 1) * N := h1
      _ < ε * N := mul_lt_mul_of_pos_right hk hNpos
      _ = N * ε := mul_comm _ _

include hκ in
/-- **Bounded submartingales of states converge.** If `φ` is subharmonic along every stage law,
`φ (ω t)` converges almost surely, and its expectations increase. -/
theorem ae_tendsto_sub (φ : X → ℝ)
    (hφ : ∀ (t : ℕ) (ω : ℕ → X), φ (ω t) ≤ ∑ y, D t (Preorder.frestrictLe t ω) y * φ y) :
    (∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ),
      ∃ L, Tendsto (fun t => φ (ω t)) atTop (𝓝 L)) ∧
    ∀ t, ∫ ω, φ (ω 0) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) ≤
      ∫ ω, φ (ω t) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) := by
  set μ := Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ with hμ
  have x₀ : X := Classical.choice (nonempty_of_distr D₀)
  have hdep : ∀ n, ∀ ω ω' : ℕ → X, (∀ k ≤ n, ω k = ω' k) → φ (ω n) = φ (ω' n) :=
    fun n ω ω' h => by rw [h n le_rfl]
  have hint : ∀ n, Integrable (fun ω : ℕ → X => φ (ω n)) μ :=
    fun n => FMS.MarkovChain.integrable_of_dep (hdep n) _ x₀
  -- one step with a prefix factor
  have hstep : ∀ n (f : (ℕ → X) → ℝ), (∀ ω ω' : ℕ → X, (∀ k ≤ n, ω k = ω' k) → f ω = f ω') →
      (∀ ω, 0 ≤ f ω) → ∫ ω, f ω * φ (ω n) ∂μ ≤ ∫ ω, f ω * φ (ω (n + 1)) ∂μ := by
    intro n f hf hf0
    have h := integral_dep_succ D₀ D κ hκ n (fun ω y => f ω * φ y)
      (fun ω ω' y h => by simp only [hf ω ω' h])
    simp only at h
    rw [h]
    refine integral_mono (FMS.MarkovChain.integrable_of_dep (n := n)
        (fun ω ω' h => by simp only [hf ω ω' h, hdep n ω ω' h]) _ x₀)
      (FMS.MarkovChain.integrable_of_dep (n := n) (fun ω ω' h => ?_) _ x₀) fun ω => ?_
    · have hpre : Preorder.frestrictLe n ω = Preorder.frestrictLe n ω' := by
        funext i; exact h i.1 (mem_Iic.1 i.2)
      simp only [hpre, hf ω ω' h]
    · simp only [mul_left_comm _ (f ω)]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hφ n ω) (hf0 ω)
  have hsub : Submartingale (fun n ω => φ (ω n)) (Filtration.piLE (X := fun _ : ℕ => X)) μ := by
    refine submartingale_of_setIntegral_le_succ (fun n => ?_) hint fun n A hA => ?_
    · refine Measurable.stronglyMeasurable ?_
      rw [Filtration.piLE_eq_comap_frestrictLe]
      refine (measurable_of_countable φ).comp fun t ht => ?_
      exact ⟨(fun x : (Π _ : Iic n, X) => x ⟨n, mem_Iic.2 le_rfl⟩) ⁻¹' t,
        measurable_pi_apply _ ht, rfl⟩
    · have hm : Measurable[Filtration.piLE n] (A.indicator fun _ => (1 : ℝ)) :=
        measurable_const.indicator hA
      have hA' : MeasurableSet A := Filtration.piLE.le n A hA
      have hdA := hm.dependsOn_of_piLE
      have hind : ∀ m : ℕ, A.indicator (fun ω => φ (ω m)) =
          fun ω => A.indicator (fun _ => (1 : ℝ)) ω * φ (ω m) := fun m => by
        funext ω; by_cases h : ω ∈ A <;> simp [h]
      rw [← integral_indicator hA', ← integral_indicator hA', hind, hind]
      exact hstep n _ (fun ω ω' h => hdA fun k hk => h k hk)
        (fun ω => by by_cases h : ω ∈ A <;> simp [h])
  have hbdd : ⨆ n, eLpNorm (fun ω : ℕ → X => φ (ω n)) 1 μ < ⊤ := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ y, |φ y| ≤ B :=
      ⟨∑ y, |φ y|, fun y => Finset.single_le_sum (f := fun y => |φ y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ y)⟩
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B))
    refine (eLpNorm_le_of_ae_bound (C := B)
      (FMS.MarkovChain.measurable_of_dep (hdep n) x₀).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hB (ω n)
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [hsub.ae_tendsto_limitProcess hbdd] with ω hω
    exact ⟨_, hω⟩
  · induction t with
    | zero => exact le_rfl
    | succ t ih =>
      refine ih.trans ?_
      have := hstep t (fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
      simpa using this

end FMS.Sec8.Traj

end
