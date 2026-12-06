module

public import FMS.Sec8.TrajMart
public import FMS.Sec8.Observed
public import FMS.Hypotheses

/-!
# Minimising the expected liminf average: stationary policies suffice

The paper's step "if we fix a memoryless strategy, the opponent faces a fully observed
mean-payoff MDP; it has a memoryless optimal response [Put1994]" is used by Corollary 8.7 for
both players. For the maximiser of the expected liminf average this is
`FMS.Sec8.exists_dirac_response` (Fatou and Puterman's expected-average optimality). For the
**minimiser** Fatou goes the wrong way, and the expected-average criterion does not bound the
pathwise liminf from below. We use the gain and bias equations of
`Hypotheses.FiniteAverageMDP.gain_bias` (Puterman, Thms 9.1.4 and 9.1.8) and a direct
pathwise argument:

* `lower_bound`: if `γ + Φ ≤ E[r + Φ(next)]` and `γ ≤ E[γ(next)]` at every stage, then
  `γ(x) ≤ E[liminf average of r]`. Pathwise, `∑_{t<N} r_t ≥ M_N + ∑_{t<N} γ(X_t) + Φ(X_0) - Φ(X_N)`
  with a martingale `M` (`M_N/N → 0`, `ae_tendsto_mSum_div`), and `γ(X_t)` is a bounded
  submartingale, so it converges (`ae_tendsto_sub`) with limit of expectation at least `γ(x)`.
* `exists_min_response`: the minimiser of the expected liminf average in a finite one-player
  MDP has a deterministic stationary optimal policy.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.MDP

open MeasureTheory ProbabilityTheory Filter Topology Finset
open FMS.ObservedGame
open scoped FMS.ObservedGame

variable {k : ℕ} {X L : Type*} {A : Fin k → Type*} [Fintype X] [∀ i, Fintype (A i)] [Fintype L]

/-- The reward carried by a node. -/
def rewN (r : L → ℝ) (nd : Node X A L) : ℝ := (nd.2.map fun al => r al.2).getD 0

theorem abs_meanObjective_le (r : L → ℝ) (ω : Trace X A L) :
    |meanObjective r ω| ≤ rBound r := by
  have h := fun N => abs_le.mp (abs_avgReward_le r N ω)
  have hlo : ∀ᶠ N in atTop, -rBound r ≤ avgReward r N ω := Eventually.of_forall fun N => (h N).1
  have hhi : ∀ᶠ N in atTop, avgReward r N ω ≤ rBound r := Eventually.of_forall fun N => (h N).2
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_liminf_of_le (isBoundedUnder_of_eventually_le hhi).isCoboundedUnder_ge hlo
  · exact liminf_le_of_frequently_le hhi.frequently (isBoundedUnder_of_eventually_ge hlo)

theorem abs_rewN_le (r : L → ℝ) (nd : Node X A L) : |rewN r nd| ≤ rBound r := by
  unfold rewN
  rcases nd.2 with _ | al
  · simp [rBound, Finset.sum_nonneg]
  · exact abs_le_rBound r al.2

theorem exists_abs_bound (f : X → ℝ) : ∃ B, 0 ≤ B ∧ ∀ y, |f y| ≤ B :=
  ⟨∑ y, |f y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y =>
    Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)⟩

/-- **Pathwise lower bound** for the expected liminf average. -/
theorem lower_bound (G : ObservedGame k X A L) (p : Profile X A L) (x : X) (r : L → ℝ)
    (γ Φ : X → ℝ)
    (hA : ∀ (h : Past X A L) (y : X),
      γ y + Φ y ≤ ∑ nd, G.next p h y nd * (rewN r nd + Φ nd.1))
    (hB : ∀ (h : Past X A L) (y : X), γ y ≤ ∑ nd, G.next p h y nd * γ nd.1) :
    γ x ≤ G.expected p x (meanObjective r) := by
  classical
  set D₀ : Distr (Node X A L) := Distr.dirac (x, none)
  set μ := G.playLaw p x with hμ
  have hμ' : μ = Kernel.trajMeasure (X := fun _ => Node X A L) D₀.toPMF.toMeasure
      (G.historyKernel p) := G.playLaw_eq p x
  have hκ := G.historyKernel_eq p
  obtain ⟨C, hC0, hC⟩ := exists_abs_bound Φ
  -- the increments
  set F : ℕ → Trace X A L → Node X A L → ℝ := fun _ _ nd => rewN r nd + Φ nd.1 with hF
  have hFdep : ∀ t ω ω' nd, (∀ i ≤ t, ω i = ω' i) → F t ω nd = F t ω' nd := fun _ _ _ _ _ => rfl
  have hFB : ∀ t ω nd, |F t ω nd| ≤ rBound r + C := fun t ω nd =>
    (abs_add_le _ _).trans (add_le_add (abs_rewN_le r nd) (hC nd.1))
  have hmart := FMS.Sec8.Traj.ae_tendsto_mSum_div D₀ (G.historyKernel p) hκ hFdep hFB
  have hsub := FMS.Sec8.Traj.ae_tendsto_sub D₀ (G.historyKernel p) hκ
    (fun nd => γ nd.1) (fun t ω => by
      rw [G.stageD_frestrictLe]; exact hB _ _)
  rw [← hμ'] at hmart hsub
  obtain ⟨hconv, hmono⟩ := hsub
  -- the limit of `γ (X_t)`
  set gInf : Trace X A L → ℝ := fun ω =>
    if h : ∃ L, Tendsto (fun t => γ (ω t).1) atTop (𝓝 L) then h.choose else 0 with hgInf
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => γ (ω t).1) atTop (𝓝 (gInf ω)) := by
    filter_upwards [hconv] with ω hω
    simp only [hgInf, dif_pos hω]
    exact hω.choose_spec
  obtain ⟨Bγ, hBγ0, hBγ⟩ := exists_abs_bound γ
  have hγmeas : ∀ t, Measurable fun ω : Trace X A L => γ (ω t).1 := fun t =>
    (measurable_of_countable fun nd : Node X A L => γ nd.1).comp (measurable_pi_apply t)
  have hgmeas : AEStronglyMeasurable gInf μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun t => (hγmeas t).aestronglyMeasurable) hlim
  have hgB : ∀ᵐ ω ∂μ, |gInf ω| ≤ Bγ := by
    filter_upwards [hlim] with ω hω
    exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hω)
      (Eventually.of_forall fun t => hBγ _)
  -- expectation of the limit
  have hEγ : γ x ≤ ∫ ω, gInf ω ∂μ := by
    have h0 : ∫ ω, γ (ω 0).1 ∂μ = γ x := by
      rw [hμ', FMS.Traj.integral_comp_zero_trajMeasure D₀.toPMF.toMeasure (G.historyKernel p)
        (fun nd : Node X A L => γ nd.1),
        FMS.Traj.integral_toPMF]
      rw [Finset.sum_eq_single ((x, none) : Node X A L)]
      · simp [D₀, Distr.dirac]
      · intro b _ hb; simp [D₀, Distr.dirac, hb]
      · simp
    have hdc : Tendsto (fun t => ∫ ω, γ (ω t).1 ∂μ) atTop (𝓝 (∫ ω, gInf ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => Bγ)
        (fun t => (hγmeas t).aestronglyMeasurable) (integrable_const _)
        (fun t => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBγ _) hlim
    refine ge_of_tendsto hdc (Eventually.of_forall fun t => ?_)
    rw [← h0]
    exact hmono t
  -- the pathwise bound
  have hpath : ∀ᵐ ω ∂μ, gInf ω ≤ meanObjective r ω := by
    filter_upwards [hmart, hlim] with ω hm hl
    -- lower sequence
    set b : ℕ → ℝ := fun N => (N : ℝ)⁻¹ * FMS.Sec8.Traj.mSum (G.stageD p) F ω N +
      (N : ℝ)⁻¹ * ∑ t ∈ range N, γ (ω t).1 - (N : ℝ)⁻¹ * (2 * C) with hb
    have hbl : Tendsto b atTop (𝓝 (gInf ω)) := by
      have h1 := hm.add (hl.cesaro.sub ((tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).mul_const (2 * C)))
      rw [show gInf ω = 0 + (gInf ω - 0 * (2 * C)) by ring]
      exact h1.congr fun N => by simp only [hb, Function.comp_apply]; ring
    have hle : ∀ N, b N ≤ avgReward r N ω := by
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [hb, avgReward]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hsum : ∑ t ∈ range N, rewardAt r ω t = FMS.Sec8.Traj.mSum (G.stageD p) F ω N +
          ∑ t ∈ range N, FMS.Sec8.Traj.condMean (G.stageD p) F t ω -
            ∑ t ∈ range N, Φ (ω (t + 1)).1 := by
        simp only [FMS.Sec8.Traj.mSum, hF, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp only [rewardAt, rewN]
        ring
      have hcm : ∀ t, γ (ω t).1 + Φ (ω t).1 ≤ FMS.Sec8.Traj.condMean (G.stageD p) F t ω := by
        intro t
        simp only [FMS.Sec8.Traj.condMean, hF, G.stageD_frestrictLe]
        exact hA _ _
      have htel : ∑ t ∈ range N, Φ (ω (t + 1)).1 = ∑ t ∈ range N, Φ (ω t).1 +
          (Φ (ω N).1 - Φ (ω 0).1) := by
        have := Finset.sum_range_sub (fun t => Φ (ω t).1) N
        rw [Finset.sum_sub_distrib] at this
        linarith
      have hge : FMS.Sec8.Traj.mSum (G.stageD p) F ω N + ∑ t ∈ range N, γ (ω t).1 - 2 * C ≤
          ∑ t ∈ range N, rewardAt r ω t := by
        rw [hsum, htel]
        have h1 := Finset.sum_le_sum fun t (_ : t ∈ range N) => hcm t
        rw [Finset.sum_add_distrib] at h1
        have h2 := abs_le.1 (hC (ω N).1)
        have h3 := abs_le.1 (hC (ω 0).1)
        linarith
      rw [avgReward, le_div_iff₀ hNpos]
      have e : b N * N = FMS.Sec8.Traj.mSum (G.stageD p) F ω N + ∑ t ∈ range N, γ (ω t).1 -
          2 * C := by
        simp only [hb]; field_simp
      linarith
    have hbd := fun N => abs_le.mp (abs_avgReward_le r N ω)
    calc gInf ω = liminf b atTop := hbl.liminf_eq.symm
      _ ≤ liminf (fun N => avgReward r N ω) atTop :=
          liminf_le_liminf (Eventually.of_forall hle) hbl.isBoundedUnder_ge
            (isBoundedUnder_of_eventually_le (Eventually.of_forall fun N => (hbd N).2)
              |>.isCoboundedUnder_ge)
      _ = meanObjective r ω := rfl
  have hint : Integrable (meanObjective r) μ :=
    Integrable.of_bound (measurable_meanObjective r).aestronglyMeasurable (rBound r)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_meanObjective_le r ω)
  have hgint : Integrable gInf μ :=
    Integrable.of_bound hgmeas Bγ (hgB.mono fun ω h => by rw [Real.norm_eq_abs]; exact h)
  exact hEγ.trans (integral_mono_ae hgint hint hpath)

theorem sum_mix_mul {Y Z : Type*} [Fintype Y] [Fintype Z] (p : Distr Y) (q : Y → Distr Z)
    (F : Z → ℝ) : ∑ z, p.mix q z * F z = ∑ y, p y * ∑ z, q y z * F z := by
  simp only [Distr.mix_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem sum_image_mul {Y Z : Type*} [Fintype Y] [Fintype Z] (p : Distr Y) (f : Y → Z)
    (F : Z → ℝ) : ∑ z, p.image f z * F z = ∑ y, p y * F (f y) := by
  classical
  simp only [Distr.image_apply, ite_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]; simp

/-- One stage of a one-player game. -/
theorem sum_next_one {U : Type*} [Fintype U] (K : ObservedGame 1 X (fun _ => U) L)
    (p : Profile X (fun _ => U) L) (h : Past X (fun _ => U) L) (y : X)
    (F : Node X (fun _ : Fin 1 => U) L → ℝ) :
    ∑ nd, K.next p h y nd * F nd =
      ∑ u, p 0 h y u * ∑ z, K.trans y (fun _ => u) z * F (z.2, some ((fun _ => u), z.1)) := by
  classical
  have e : (fun i : Fin 1 => p i h y) = fun _ => p 0 h y := by
    funext i; rw [Subsingleton.elim i 0]
  unfold next
  rw [e, Distr.mix_independent_fin1, sum_mix_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_image_mul]

/-- `liminf a ≤ -liminf (-a)` for bounded real sequences. -/
theorem liminf_le_neg_liminf_neg (a : ℕ → ℝ) (B : ℝ) (hB : ∀ n, |a n| ≤ B) :
    liminf a atTop ≤ -liminf (fun n => -a n) atTop := by
  have hlo : ∀ n, -B ≤ a n := fun n => (abs_le.1 (hB n)).1
  have hhi : ∀ n, a n ≤ B := fun n => (abs_le.1 (hB n)).2
  have hbn : IsBoundedUnder (· ≥ ·) atTop (fun n => -a n) :=
    isBoundedUnder_of_eventually_ge (a := -B) (Eventually.of_forall fun n => by linarith [hhi n])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, liminf (fun n => -a n) atTop - ε < -a n :=
    eventually_lt_of_lt_liminf (by linarith) hbn
  have h2 : liminf a atTop ≤ -liminf (fun n => -a n) atTop + ε := by
    refine liminf_le_of_frequently_le (h1.mono fun n hn => by linarith).frequently
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hlo))
  exact h2

theorem meanObjective_le_neg (r : L → ℝ) (ω : Trace X A L) :
    meanObjective r ω ≤ -meanObjective (fun l => -r l) ω := by
  have e : (fun n => avgReward (fun l => -r l) n ω) = fun n => -avgReward r n ω := by
    funext n
    simp only [avgReward, rewardAt]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases (ω (t + 1)).2 with _ | al <;> simp
  have := liminf_le_neg_liminf_neg (fun n => avgReward r n ω) (rBound r)
    (fun n => abs_avgReward_le r n ω)
  unfold meanObjective
  change liminf (fun n => avgReward r n ω) atTop ≤
    -liminf (fun n => avgReward (fun l => -r l) n ω) atTop
  rw [e]; exact this

theorem sum_prob_mul_ge {U : Type*} [Fintype U] (q : Distr U) (c : U → ℝ) (m : ℝ)
    (h : ∀ u, m ≤ c u) : m ≤ ∑ u, q u * c u := by
  calc m = ∑ u, q u * m := by rw [← Finset.sum_mul, q.sum_eq_one, one_mul]
    _ ≤ ∑ u, q u * c u := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (q.nonneg u)

open Classical in
/-- **The minimiser of the expected liminf average has a deterministic stationary optimal
policy** (Puterman's gain and bias equations, `Hypotheses.FiniteAverageMDP.gain_bias`, with a
pathwise argument). -/
theorem exists_min_response (hP : Hypotheses.FiniteAverageMDP) {X U L : Type} [Fintype X]
    [Fintype U] [Nonempty U] [Fintype L] (K : ObservedGame 1 X (fun _ => U) L) (r : L → ℝ) :
    ∃ d : X → U, ∀ p x, K.expected (stationaryProfile fun _ s => Distr.dirac (d s)) x
      (meanObjective r) ≤ K.expected p x (meanObjective r) := by
  obtain ⟨g, h, d, hgh⟩ := hP.gain_bias X U L K (fun l => -r l)
  set step : (X → ℝ) → X → U → ℝ := fun f x u => ∑ z : L × X, K.trans x (fun _ => u) z * f z.2
    with hstep
  set rew : X → U → ℝ := fun x u => ∑ z : L × X, K.trans x (fun _ => u) z * -r z.1 with hrew
  have H : ∀ x, (∀ u, step g x u ≤ g x) ∧
      (∀ u, step g x u = g x → rew x u + step h x u ≤ g x + h x) ∧
      step g x (d x) = g x ∧ rew x (d x) + step h x (d x) = g x + h x := fun x => hgh x
  -- the constant of the `K`-trick
  set Kc : ℝ := ∑ x, ∑ u, (if step g x u < g x then
    |rew x u + step h x u - g x - h x| / (g x - step g x u) else 0) with hKc
  have hterm : ∀ x u, 0 ≤ (if step g x u < g x then
      |rew x u + step h x u - g x - h x| / (g x - step g x u) else 0) := by
    intro x u; split_ifs with hl
    · exact div_nonneg (abs_nonneg _) (by linarith)
    · exact le_refl 0
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun u _ => hterm x u
  have hKtrick : ∀ x u, rew x u + step h x u + Kc * step g x u ≤ g x + h x + Kc * g x := by
    intro x u
    rcases (H x).1 u |>.lt_or_eq with hl | he
    · have hgap : 0 < g x - step g x u := by linarith
      have hT : |rew x u + step h x u - g x - h x| / (g x - step g x u) ≤ Kc := by
        have := (Finset.single_le_sum (fun u _ => hterm x u) (Finset.mem_univ u)).trans
          (Finset.single_le_sum (f := fun x => ∑ u, (if step g x u < g x then
            |rew x u + step h x u - g x - h x| / (g x - step g x u) else 0))
            (fun x _ => Finset.sum_nonneg fun u _ => hterm x u) (Finset.mem_univ x))
        simpa [hl] using this
      have h1 : rew x u + step h x u - g x - h x ≤ Kc * (g x - step g x u) := by
        calc rew x u + step h x u - g x - h x ≤ |rew x u + step h x u - g x - h x| := le_abs_self _
          _ = |rew x u + step h x u - g x - h x| / (g x - step g x u) * (g x - step g x u) := by
              field_simp
          _ ≤ Kc * (g x - step g x u) := mul_le_mul_of_nonneg_right hT hgap.le
      nlinarith
    · have := (H x).2.1 u he
      rw [he]; linarith
  have hnode : ∀ (p : Profile X (fun _ => U) L) hist y (F : Node X (fun _ : Fin 1 => U) L → ℝ),
      ∑ nd, K.next p hist y nd * F nd =
        ∑ u, p 0 hist y u * ∑ z, K.trans y (fun _ => u) z * F (z.2, some ((fun _ => u), z.1)) :=
    fun p hist y F => sum_next_one K p hist y F
  refine ⟨d, fun p x => ?_⟩
  -- every policy: `-g x ≤ E_p`
  have hlow : -g x ≤ K.expected p x (meanObjective r) := by
    refine lower_bound K p x r (fun y => -g y) (fun y => -(h y + Kc * g y)) (fun hist y => ?_)
      (fun hist y => ?_)
    · rw [hnode]
      refine sum_prob_mul_ge _ _ _ fun u => ?_
      have e : ∑ z : L × X, K.trans y (fun _ => u) z * (rewN (A := fun _ : Fin 1 => U) r (z.2, some ((fun _ => u), z.1)) +
          -(h z.2 + Kc * g z.2)) = -(rew y u + step h y u + Kc * step g y u) := by
        simp only [rewN, Option.map_some, Option.getD_some, hrew, hstep, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [e]; linarith [hKtrick y u]
    · rw [hnode]
      refine sum_prob_mul_ge _ _ _ fun u => ?_
      have e : ∑ z : L × X, K.trans y (fun _ => u) z * -g z.2 = -step g y u := by
        simp only [hstep, mul_neg, Finset.sum_neg_distrib]
      rw [e]; linarith [(H y).1 u]
  -- the stationary policy: `E_d ≤ -g x`
  have hd : g x ≤ K.expected (stationaryProfile fun _ s => Distr.dirac (d s)) x
      (meanObjective fun l => -r l) := by
    refine lower_bound K _ x (fun l => -r l) g h (fun hist y => ?_) (fun hist y => ?_)
    · rw [hnode]
      simp only [stationaryProfile, Distr.dirac_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e : ∑ z : L × X, K.trans y (fun _ => d y) z *
          (rewN (A := fun _ : Fin 1 => U) (fun l => -r l) (z.2, some ((fun _ => d y), z.1)) + h z.2) =
          rew y (d y) + step h y (d y) := by
        simp only [rewN, Option.map_some, Option.getD_some, hrew, hstep, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [e, (H y).2.2.2]
    · rw [hnode]
      simp only [stationaryProfile, Distr.dirac_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact (H y).2.2.1.ge
  have hbnd : ∀ (q : Profile X (fun _ => U) L) (r' : L → ℝ),
      Integrable (meanObjective r') (K.playLaw q x) := fun q r' =>
    Integrable.of_bound (measurable_meanObjective r').aestronglyMeasurable (rBound r')
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_meanObjective_le r' ω)
  have hneg : K.expected (stationaryProfile fun _ s => Distr.dirac (d s)) x (meanObjective r) ≤
      -K.expected (stationaryProfile fun _ s => Distr.dirac (d s)) x
        (meanObjective fun l => -r l) := by
    unfold expected
    rw [← integral_neg]
    exact integral_mono (hbnd _ r) (hbnd _ _).neg fun ω => meanObjective_le_neg r ω
  linarith

end FMS.Sec8.MDP

end
