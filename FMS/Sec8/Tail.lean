module

public import FMS.Sec2.PlayReward
public import FMS.Sec2.Decompose
public import FMS.Statements.Sec8.Tail

/-!
# §8 parity, liminf and limsup objectives: semantic bridges

Proofs of `parity_payoff_eq_play_stmt`, `liminf_payoff_eq_play_stmt` and
`limsup_payoff_eq_play_stmt`.

Route. By `Game.playMeasure_eq_map` the play law of a finite-memory profile is the image
of the runs of `implChain σ` (records with memories). Along almost every such run:

* the projected induced run reaches a BSCC `C` of the induced chain and stays in it
  (`ae_exists_reach_isBSCC`, `map_implChain_lump`);
* from then on, every stage reward vector is in `componentLabels C`, because each step of the run
  has positive probability and so positive labelled mass;
* every reward vector in `componentLabels C` occurs infinitely often. The projected run visits
  each state `x ∈ C` with a positive limiting frequency: this is `MPR` of a chain with reward
  `[u = x]`, which is the positive cycle ratio (`ae_MPR_eq_cycleRatio_of_reach`). By the
  martingale strong law (`ae_tendsto_martSum_div`), the number of `(x, y, r)` transitions is
  then the labelled mass times the number of visits to `x`, up to `o(N)`.

So every tail objective takes the component value of `C` (`tail_objective_eq`), and so does `MPR`
of `tailChain` along the projected run. The expectations agree.
-/

@[expose] public section

set_option linter.unusedSectionVars false

/-! ### Visit frequencies in a BSCC -/

namespace FMS.MarkovChain

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (M : FMS.MarkovChain S)

/-- The chain `M` with reward `1` on edges leaving `x` and unit durations. -/
noncomputable def visitChain (x : S) : FMS.MarkovChain S where
  P := M.P
  r u _ := if u = x then 1 else 0
  d _ _ := 1
  P_nonneg := M.P_nonneg
  P_row_sum := M.P_row_sum
  d_pos _ _ _ := one_pos

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem visitChain_runMeasure (x s : S) : (M.visitChain x).runMeasure s = M.runMeasure s := rfl

theorem visitChain_cycleRatio_pos {C : Set S} (hC : M.IsBSCC C) {x : S} (hx : x ∈ C) :
    0 < (M.visitChain x).cycleRatio x := by
  set V := M.visitChain x
  have hC' : V.IsBSCC C := hC
  have hR : 1 ≤ V.expectedCycleReward x := by
    have h := integral_mono_ae (integrable_const (1 : ℝ))
      (V.integrable_cycleReward_of_mem hC' hx hx) (by
        filter_upwards [V.ae_zero x, V.ae_firstPositiveHit_ne_top hC' hx hx] with ω h0 hT
        have h1 := one_le_hitTime hT
        change (1 : ℝ) ≤ V.cumReward ω (hitTime x ω)
        unfold FMS.MarkovChain.cumReward
        have hnn : ∀ i ∈ range (hitTime x ω), 0 ≤ V.r (ω i) (ω (i + 1)) := fun i _ => by
          change 0 ≤ (if ω i = x then (1 : ℝ) else 0)
          split_ifs <;> norm_num
        refine le_trans ?_ (Finset.single_le_sum hnn (mem_range.2 h1))
        change (1 : ℝ) ≤ (if ω 0 = x then (1 : ℝ) else 0)
        simp [h0])
    simpa [FMS.MarkovChain.expectedCycleReward] using h
  have hD := (FMS.MarkovChain.IsRecurrent.expectedCycleDuration_pos (M := V) ⟨C, hC', hx⟩)
  exact div_pos (lt_of_lt_of_le one_pos hR) hD

/-- Almost surely, a run that visits a BSCC `C` visits each `x ∈ C` with a positive limiting
frequency. -/
theorem ae_visit_freq {C : Set S} (hC : M.IsBSCC C) {x : S} (hx : x ∈ C) (s : S) :
    ∀ᵐ ω ∂(M.runMeasure s), ω ∈ reachEvent C → ∃ c, 0 < c ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range N, (if ω t = x then (1 : ℝ) else 0))
        atTop (𝓝 c) := by
  set V := M.visitChain x
  have hC' : V.IsBSCC C := hC
  rw [← M.visitChain_runMeasure x s]
  filter_upwards [V.ae_MPR_eq_cycleRatio_of_reach hC' hx s, V.ae_tendsto_ratio s] with ω h1 h2 hr
  refine ⟨V.cycleRatio x, M.visitChain_cycleRatio_pos hC hx, ?_⟩
  rw [← h1 hr]
  refine h2.congr fun N => ?_
  have hd : V.cumDuration ω N = N := by simp [FMS.MarkovChain.cumDuration, V, visitChain]
  rw [hd, div_eq_inv_mul]
  rfl

end FMS.MarkovChain

namespace FMS.Sec8

open MeasureTheory ProbabilityTheory Filter Finset Topology

/-- A sum whose terms vanish from some index on, divided by `N`, tends to `0`. -/
theorem tendsto_inv_mul_sum_of_eventually_zero (f : ℕ → ℝ) (K : ℕ) (hf : ∀ t, K ≤ t → f t = 0) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range N, f t) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range K, f t) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∑ t ∈ range K, f t)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop K] with N hN
  congr 1
  exact Finset.sum_subset (range_mono hN) fun t _ ht => hf t (by simpa using ht)

/-- If `u` eventually takes values in a nonempty finite set `F` and takes each value of `F`
infinitely often, then `liminf (g ∘ u)` is the least value of `g` on `F`. -/
theorem liminf_comp_eq {α : Type*} (u : ℕ → α) (g : α → ℝ) (F : Finset α) (hF : F.Nonempty)
    (hev : ∀ᶠ n in atTop, u n ∈ F) (hfr : ∀ a ∈ F, ∃ᶠ n in atTop, u n = a) :
    liminf (fun n => g (u n)) atTop = sInf (g '' ↑F) := by
  rw [← Finset.inf'_eq_csInf_image F hF]
  have hle : ∀ᶠ n in atTop, g (u n) ≤ F.sup' hF g := hev.mono fun n hn => F.le_sup' g hn
  have hge : ∀ᶠ n in atTop, F.inf' hF g ≤ g (u n) := hev.mono fun n hn => F.inf'_le g hn
  obtain ⟨a, ha, hga⟩ := F.exists_mem_eq_inf' hF g
  refine le_antisymm ?_ ?_
  · exact liminf_le_of_frequently_le ((hfr a ha).mono fun n hn => by rw [hn, hga])
      (isBoundedUnder_of_eventually_ge hge)
  · exact le_liminf_of_le (isBoundedUnder_of_eventually_le hle).isCoboundedUnder_flip hge

/-- The `limsup` version of `liminf_comp_eq`. -/
theorem limsup_comp_eq {α : Type*} (u : ℕ → α) (g : α → ℝ) (F : Finset α) (hF : F.Nonempty)
    (hev : ∀ᶠ n in atTop, u n ∈ F) (hfr : ∀ a ∈ F, ∃ᶠ n in atTop, u n = a) :
    limsup (fun n => g (u n)) atTop = sSup (g '' ↑F) := by
  rw [← Finset.sup'_eq_csSup_image F hF]
  have hle : ∀ᶠ n in atTop, g (u n) ≤ F.sup' hF g := hev.mono fun n hn => F.le_sup' g hn
  have hge : ∀ᶠ n in atTop, F.inf' hF g ≤ g (u n) := hev.mono fun n hn => F.inf'_le g hn
  obtain ⟨a, ha, hga⟩ := F.exists_mem_eq_sup' hF g
  refine le_antisymm ?_ ?_
  · exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hge).isCoboundedUnder_flip hle
  · exact le_limsup_of_frequently_le ((hfr a ha).mono fun n hn => by rw [hn, hga])
      (isBoundedUnder_of_eventually_le hle)

end FMS.Sec8

namespace FMS.Game

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
  [DecidableEq S] [DecidableEq Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

theorem implChain_P_le_labelledMass (e e' : G.MixedStep (implProfile σ)) :
    (G.implChain σ).P e e' ≤
      G.labelledMass σ (G.implProj σ e) (G.implProj σ e') (G.recOf σ e').reward := by
  rw [implChain_P_eq]
  exact Finset.single_le_sum (f := fun a => jointProb σ (G.memOf σ e) (G.recOf σ e).sig a
      (G.memOf σ e') * G.trans (G.recOf σ e).state a
        ((G.recOf σ e').reward, (G.recOf σ e').sig, (G.recOf σ e').state))
    (fun a _ => mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ a).nonneg _))
    (mem_univ (G.recOf σ e').act)

theorem labelledMass_le_inducedProb (x y : G.InducedState σ) (r : Fin k → G.rewards) :
    G.labelledMass σ x y r ≤ G.inducedProb σ x y :=
  Finset.sum_le_sum fun a _ =>
    Finset.single_le_sum (f := fun c => jointProb σ x.2.1 x.2.2 a y.2.1 * G.trans x.1 a (c, y.2.2, y.1))
      (fun _ _ => mul_nonneg (jointProb_nonneg σ _ _ _ _) ((G.trans _ a).nonneg _)) (mem_univ r)

/-- Indicator of an `(x, y, r)` transition between two records. -/
noncomputable def transInd (x y : G.InducedState σ) (r : Fin k → G.rewards)
    (e e' : G.MixedStep (implProfile σ)) : ℝ :=
  if G.implProj σ e = x ∧ G.implProj σ e' = y ∧ (G.recOf σ e').reward = r then 1 else 0

theorem stepMean_transInd (x y : G.InducedState σ) (r : Fin k → G.rewards)
    (e : G.MixedStep (implProfile σ)) :
    (G.implChain σ).stepMean (G.transInd σ x y r) e =
      if G.implProj σ e = x then G.labelledMass σ x y r else 0 := by
  unfold MarkovChain.stepMean
  rw [G.sum_implChain_P σ e]
  have hrw : ∀ Y a c, (G.recOf σ ((G.implEquiv σ).symm (Y, a, c))).reward = c :=
    fun _ _ _ => rfl
  by_cases hx : G.implProj σ e = x
  · simp only [hx, ↓reduceIte]
    subst hx
    rw [Finset.sum_eq_single y]
    · unfold labelledMass
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [transInd, implProj_implEquiv_symm, hrw]
        rfl
      · intro c _ hc
        simp [transInd, implProj_implEquiv_symm, hrw]
        intro h
        exact absurd h hc
      · simp
    · intro Y _ hY
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      simp [transInd, implProj_implEquiv_symm, hY]
    · simp
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    simp [transInd, hx]


theorem aemeasurable_implProj_run :
    AEMeasurable (fun (ω : ℕ → G.MixedStep (implProfile σ)) n => G.implProj σ (ω n))
      ((G.implChain σ).runMeasure (G.implStart σ)) :=
  (measurable_pi_iff.mpr fun n =>
    (measurable_of_countable (G.implProj σ)).comp (measurable_pi_apply n)).aemeasurable

/-- Almost surely, every `(x, y, r)` transition with positive labelled mass inside a BSCC `C`
that the projected run visits occurs infinitely often. -/
theorem ae_frequently_label (j : Fin k) {C : Set (G.InducedState σ)}
    (hC : (G.inducedChain σ j).IsBSCC C) {x y : G.InducedState σ} (hx : x ∈ C)
    {r : Fin k → G.rewards} (hm : 0 < G.labelledMass σ x y r) :
    ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)),
      (fun n => G.implProj σ (ω n)) ∈ MarkovChain.reachEvent C →
        ∃ᶠ n in atTop, (G.recOf σ (ω (n + 1))).reward = r := by
  have hfreq := ae_of_ae_map (G.aemeasurable_implProj_run σ)
    (p := fun p : ℕ → G.InducedState σ => p ∈ MarkovChain.reachEvent C → ∃ c, 0 < c ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ range N, (if p t = x then (1 : ℝ) else 0))
        atTop (𝓝 c))
    (by rw [G.map_implChain_lump σ j]; exact (G.inducedChain σ j).ae_visit_freq hC hx _)
  filter_upwards [hfreq, (G.implChain σ).ae_tendsto_martSum_div (G.implStart σ)
    (G.transInd σ x y r)] with ω h1 h2 hreach
  obtain ⟨c, hc, hT⟩ := h1 hreach
  by_contra hnf
  rw [not_frequently] at hnf
  obtain ⟨T, hT'⟩ := eventually_atTop.1 hnf
  have h0 := FMS.Sec8.tendsto_inv_mul_sum_of_eventually_zero
    (fun t => G.transInd σ x y r (ω t) (ω (t + 1))) T fun t ht => by
      simp only [transInd]
      split_ifs with h
      · exact absurd h.2.2 (hT' t ht)
      · rfl
  have hdecomp : ∀ N : ℕ, (N : ℝ)⁻¹ * (G.implChain σ).martSum (G.transInd σ x y r) ω N =
      (N : ℝ)⁻¹ * ∑ t ∈ range N, G.transInd σ x y r (ω t) (ω (t + 1)) -
        G.labelledMass σ x y r *
          ((N : ℝ)⁻¹ * ∑ t ∈ range N, (if G.implProj σ (ω t) = x then (1 : ℝ) else 0)) := by
    intro N
    simp only [MarkovChain.martSum, stepMean_transInd, Finset.sum_sub_distrib, mul_sub,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have h3 := h0.sub (hT.const_mul (G.labelledMass σ x y r))
  rw [← funext hdecomp] at h3
  have := tendsto_nhds_unique h2 h3
  have : G.labelledMass σ x y r * c = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hm.ne' h
  · exact hc.ne' h

/-- The almost-sure tail structure of runs of `implChain σ`. -/
theorem ae_tail_structure (j : Fin k) :
    ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)), ∃ C : Set (G.InducedState σ),
      (G.inducedChain σ j).IsBSCC C ∧ ∃ K, (∀ n, K ≤ n → G.implProj σ (ω n) ∈ C) ∧
      (∀ n, (G.inducedChain σ j).Edge (G.implProj σ (ω n)) (G.implProj σ (ω (n + 1)))) ∧
      (∀ n, 0 < G.labelledMass σ (G.implProj σ (ω n)) (G.implProj σ (ω (n + 1)))
        (G.recOf σ (ω (n + 1))).reward) ∧
      (∀ r ∈ G.componentLabels σ C, ∃ᶠ n in atTop, (G.recOf σ (ω (n + 1))).reward = r) := by
  set J := G.inducedChain σ j
  have hreach := ae_of_ae_map (G.aemeasurable_implProj_run σ)
    (p := fun p : ℕ → G.InducedState σ => ∃ C : J.BSCC, p ∈ MarkovChain.reachEvent C.val)
    (by rw [G.map_implChain_lump σ j]; exact J.ae_exists_reach_isBSCC _)
  have hio : ∀ᵐ ω ∂((G.implChain σ).runMeasure (G.implStart σ)),
      ∀ (C : J.BSCC) (x y : G.InducedState σ) (r : Fin k → G.rewards),
        x ∈ C.val → 0 < G.labelledMass σ x y r →
        (fun n => G.implProj σ (ω n)) ∈ MarkovChain.reachEvent C.val →
          ∃ᶠ n in atTop, (G.recOf σ (ω (n + 1))).reward = r := by
    refine ae_all_iff.2 fun C => ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 fun r => ?_
    by_cases h : x ∈ C.val ∧ 0 < G.labelledMass σ x y r
    · filter_upwards [G.ae_frequently_label σ j C.2 h.1 h.2] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hreach, (G.implChain σ).ae_edge (G.implStart σ), hio] with ω ⟨C, K, hK⟩ he hio
  have hl : ∀ n, 0 < G.labelledMass σ (G.implProj σ (ω n)) (G.implProj σ (ω (n + 1)))
      (G.recOf σ (ω (n + 1))).reward := fun n =>
    lt_of_lt_of_le (he n) (G.implChain_P_le_labelledMass σ _ _)
  have hJe : ∀ n, J.Edge (G.implProj σ (ω n)) (G.implProj σ (ω (n + 1))) := fun n =>
    lt_of_lt_of_le (hl n) (G.labelledMass_le_inducedProb σ _ _ _)
  refine ⟨C.val, C.2, K, J.mem_of_isBSCC_of_le C.2 hJe hK, hJe, hl, fun r hr => ?_⟩
  simp only [componentLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨x, hx, y, -, hxy⟩ := hr
  exact hio C x y r hx hxy ⟨K, hK⟩

/-- `MPR` of `tailChain` along an edge path that stays in a BSCC `C` is the component value. -/
theorem tailChain_MPR_eq (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    {C : Set (G.InducedState σ)} (hC : (G.inducedChain σ j).IsBSCC C)
    {p : ℕ → G.InducedState σ} (he : ∀ n, (G.inducedChain σ j).Edge (p n) (p (n + 1)))
    {K : ℕ} (hK : ∀ n, K ≤ n → p n ∈ C) :
    (G.tailChain σ j cv).MPR p = cv (G.componentLabels σ C) := by
  set T := G.tailChain σ j cv
  set J := G.inducedChain σ j
  set v := cv (G.componentLabels σ C)
  have hr : ∀ n, K ≤ n → T.r (p n) (p (n + 1)) = v := by
    intro n hn
    have hcond : J.Edge (p n) (p (n + 1)) ∧ ∃ D, J.IsBSCC D ∧ p n ∈ D ∧ p (n + 1) ∈ D :=
      ⟨he n, C, hC, hK n hn, hK (n + 1) (by omega)⟩
    simp only [T, tailChain]
    split_ifs with hh
    · have hspec := Classical.choose_spec hh.2
      rw [J.eq_of_isBSCC_of_mem hspec.1 hC hspec.2.1 (hK n hn)]
    · exact absurd hcond hh
  have hd : ∀ n, T.d (p n) (p (n + 1)) = 1 := fun n => G.inducedChain_d_of_pos σ j (he n)
  have hT : Tendsto (fun N => T.cumReward p N / T.cumDuration p N) atTop (𝓝 v) := by
    refine T.tendsto_ratio_of_tendsto_avg he ?_
    have := FMS.Sec8.tendsto_inv_mul_sum_of_eventually_zero
      (fun t => T.r (p t) (p (t + 1)) - v * T.d (p t) (p (t + 1))) K fun t ht => by
        simp only [hr t ht, hd t, mul_one, sub_self]
    refine this.congr fun N => ?_
    simp only [MarkovChain.cumReward, MarkovChain.cumDuration, Finset.sum_sub_distrib,
      Finset.mul_sum]
  exact hT.liminf_eq

/-- **Generic tail bridge.** If an objective takes the value `cv F` on every play whose reward
vectors eventually lie in a nonempty finite set `F` and take each value of `F` infinitely
often, then its expectation under a finite-memory profile is `tailPayoff σ j cv`. -/
theorem playExpectedObjective_eq_tailPayoff (j : Fin k) (cv : Finset (Fin k → G.rewards) → ℝ)
    (obj : (ℕ → G.Step) → ℝ) (hmeas : Measurable obj)
    (hobj : ∀ (ω : ℕ → G.Step) (F : Finset (Fin k → G.rewards)), F.Nonempty →
      (∀ᶠ n in atTop, (ω n).reward ∈ F) → (∀ r ∈ F, ∃ᶠ n in atTop, (ω n).reward = r) →
        obj ω = cv F) :
    G.playExpectedObjective obj σ.toHistoryProfile = G.tailPayoff σ j cv := by
  unfold playExpectedObjective tailPayoff MarkovChain.expectedMPR
  rw [playMeasure_eq_map, integral_map (G.measurable_playOf σ).aemeasurable
    hmeas.aestronglyMeasurable]
  rw [show (G.tailChain σ j cv).runMeasure (G.initState σ) =
      (G.inducedChain σ j).runMeasure (G.initState σ) from rfl, ← G.map_implChain_lump σ j,
    integral_map (G.aemeasurable_implProj_run σ)
      (MarkovChain.measurable_MPR _).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [G.ae_tail_structure σ j] with ω ⟨C, hC, K, hK, he, hl, hio⟩
  have hmem : ∀ n, K ≤ n → (G.recOf σ (ω (n + 1))).reward ∈ G.componentLabels σ C := by
    intro n hn
    simp only [componentLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, hK n hn, _, hK (n + 1) (by omega), hl n⟩
  change obj (G.playOf σ ω) = (G.tailChain σ j cv).MPR (fun n => G.implProj σ (ω n))
  rw [G.tailChain_MPR_eq σ j cv hC he hK]
  exact hobj _ _ ⟨_, hmem K le_rfl⟩ (eventually_atTop.2 ⟨K, hmem⟩) hio

end FMS.Game

/-! ### The three bridges -/

namespace FMS.Sec8

open MeasureTheory ProbabilityTheory Filter Finset Topology FMS.Statements

theorem measurable_rewardAt {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (j : Fin k) (t : ℕ) :
    Measurable fun ω : ℕ → G.Step => (((ω t).reward j : ℚ) : ℝ) :=
  (measurable_of_countable (fun x : G.Step => ((x.reward j : ℚ) : ℝ))).comp (measurable_pi_apply t)

theorem liminf_payoff_eq_play : liminf_payoff_eq_play_stmt := by
  intro k S A Sig _ _ _ _ _ G σ j
  refine G.playExpectedObjective_eq_tailPayoff σ j _ _
    (Measurable.liminf fun t => measurable_rewardAt G j t) fun ω F hF hev hfr => ?_
  exact liminf_comp_eq (fun t => (ω t).reward) (fun r => ((r j : ℚ) : ℝ)) F hF hev hfr

theorem limsup_payoff_eq_play : limsup_payoff_eq_play_stmt := by
  intro k S A Sig _ _ _ _ _ G σ j
  refine G.playExpectedObjective_eq_tailPayoff σ j _ _
    (Measurable.limsup fun t => measurable_rewardAt G j t) fun ω F hF hev hfr => ?_
  exact limsup_comp_eq (fun t => (ω t).reward) (fun r => ((r j : ℚ) : ℝ)) F hF hev hfr

/-- The set of priorities occurring infinitely often, when the labels eventually lie in `F`
and each label of `F` occurs infinitely often. -/
theorem filter_io_eq_image {α : Type*} [DecidableEq α] (u : ℕ → α) (prio : α → ℕ) (Cp : Finset ℕ)
    (F : Finset α) (hCp : ∀ a ∈ F, prio a ∈ Cp)
    (hev : ∀ᶠ n in atTop, u n ∈ F) (hfr : ∀ a ∈ F, ∃ᶠ n in atTop, u n = a)
    [DecidablePred fun c => ∀ n, ∃ t ≥ n, prio (u t) = c] :
    Cp.filter (fun c => ∀ n, ∃ t ≥ n, prio (u t) = c) = F.image prio := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨t, ht, htc⟩ := hc N
    exact ⟨u t, hN t ht, htc⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨hCp a ha, fun n => ?_⟩
    obtain ⟨t, ht, hta⟩ := frequently_atTop.1 (hfr a ha) n
    exact ⟨t, ht, by rw [hta]⟩

theorem measurable_parityObjective {X : Type*} [MeasurableSpace X] (Cp : Finset ℕ)
    (prio : X → ℕ) (hprio : Measurable prio) :
    Measurable fun ω : ℕ → X => parityObjective Cp (fun t => prio (ω t)) := by
  classical
  let io : (ℕ → X) → ℕ → Prop := fun ω c => ∀ n, ∃ t ≥ n, prio (ω t) = c
  let Φ : (ℕ → X) → (Cp → Bool) := fun ω c => decide (io ω c)
  have hio : ∀ c, MeasurableSet {ω | io ω c} := fun c => by
    have : {ω | io ω c} = ⋂ n : ℕ, ⋃ t : ℕ, ⋃ _ : t ≥ n,
        (fun ω : ℕ → X => prio (ω t)) ⁻¹' {c} := by
      ext ω; simp [io]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      (hprio.comp (measurable_pi_apply t)) (measurableSet_singleton c)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun c => measurable_to_bool (by
    convert hio c using 1
    ext ω
    simp [Φ])
  have hset : {ω | Even ((Cp.filter (io ω)).sup id)} =
      Φ ⁻¹' {v | Even ((Cp.filter fun c => ∃ h : c ∈ Cp, v ⟨c, h⟩ = true).sup id)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Φ, decide_eq_true_eq]
    rw [Finset.filter_congr (q := fun c => ∃ h : c ∈ Cp, io ω c) fun c hc => ⟨fun h => ⟨hc, h⟩,
      fun ⟨_, h⟩ => h⟩]
  have hm : MeasurableSet {ω | Even ((Cp.filter (io ω)).sup id)} := by
    rw [hset]; exact hΦ (Set.toFinite _).measurableSet
  unfold parityObjective
  convert Measurable.ite hm measurable_const measurable_const using 2 with ω

theorem parity_payoff_eq_play : parity_payoff_eq_play_stmt := by
  intro k S A Sig _ _ _ _ _ G σ j _
  classical
  let prio : (Fin k → G.rewards) → ℕ := fun r => ((r j : ℚ).floor).toNat
  refine G.playExpectedObjective_eq_tailPayoff σ j _ _
    (measurable_parityObjective _ (fun x : G.Step => prio x.reward) (measurable_of_countable _))
    fun ω F hF hev hfr => ?_
  unfold parityObjective
  have hCp : ∀ a ∈ F, prio a ∈ G.rewards.image fun q => q.floor.toNat := fun a _ =>
    Finset.mem_image.2 ⟨(a j : ℚ), (a j).2, rfl⟩
  have := filter_io_eq_image (fun t => (ω t).reward) prio _ F hCp hev hfr
  simp only [prio] at this
  rw [this, Finset.sup_image]
  rfl

end FMS.Sec8

end
