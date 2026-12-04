module

public import FMS.Sec2.Reach
public import FMS.Sec5.CycleValues

/-!
# Decomposition of the expected mean-payoff ratio over the BSCCs

For a finite Markov chain `M`:

* `exists_isBSCC_reachable`: every state reaches a BSCC;
* `eq_of_isBSCC_of_mem`: two BSCCs that share a state are equal;
* `mem_of_isBSCC_of_le`: a run along edges that visits a BSCC stays in it;
* `escapeProb_recurrent`: the probability of never visiting a recurrent state is `0`;
* `ae_exists_reach_isBSCC`: almost surely a run visits some BSCC;
* `ae_MPR_eq_cycleRatio_of_reach`: for a BSCC `C ∋ c` and **any** start `s`, almost surely,
  if the run visits `C` then its `MPR` is the cycle ratio of `c`. The proof is that of
  Lemma 5.3 (`expectedMPR_eq_cycleRatio`): the Poisson solution `u` on `C` makes
  `∑_{t<N} (r - λ d) = martSum + ∑_{t<N} (u - P u)(ω_t) + O(1)` along a run that enters `C`
  (the `O(1)` is the finite prefix before entering), and both sums are `o(N)` almost surely from
  any start. No strong Markov property is needed.
* `expectedMPR_eq_sum`: `𝔼_s[MPR] = ∑_{C BSCC} ℙ_s(Reach C) · cycleRatio (rep C)` for any choice
  of representatives `rep C ∈ C` (an equation in the proof of Lemma 5.6).

`M.BSCC` gets a (noncomputable) `Fintype` instance here, so that sums over BSCCs make sense.
-/

@[expose] public section

namespace FMS.MarkovChain

open MeasureTheory ProbabilityTheory Filter Finset Topology

variable {S : Type*} [Fintype S] [DecidableEq S] (M : MarkovChain S)

/-- A finite chain has finitely many BSCCs. -/
noncomputable instance : Fintype M.BSCC :=
  @Fintype.ofFinite _ (Subtype.finite : Finite {C : Set S // M.IsBSCC C})

/-- Every state has a successor. -/
theorem exists_edge (y : S) : ∃ j, M.Edge y j := by
  by_contra h
  push Not at h
  have : ∑ j, M.P y j = 0 :=
    Finset.sum_eq_zero fun j _ => le_antisymm (not_lt.1 (h j)) (M.P_nonneg y j)
  rw [M.P_row_sum] at this
  exact one_ne_zero this

/-- Every state reaches a BSCC: take a reachable state whose reach set is smallest. -/
theorem exists_isBSCC_reachable (y : S) : ∃ C, M.IsBSCC C ∧ ∃ c ∈ C, M.Reachable y c := by
  classical
  let F : S → Finset S := fun z => univ.filter (M.Reachable z)
  obtain ⟨y', hy', hmin⟩ := Finset.exists_min_image (univ.filter (M.Reachable y))
    (fun z => (F z).card) ⟨y, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hy' hmin
  refine ⟨{z | M.Reachable y' z}, ⟨⟨y', Relation.ReflTransGen.refl⟩,
    fun i hi j hij => Relation.ReflTransGen.tail (b := i) hi hij, fun i hi j hj => ?_⟩,
    y', Relation.ReflTransGen.refl, hy'⟩
  have hi' : M.Reachable y' i := hi
  have hsub : F i ⊆ F y' := fun z hz => by
    simp only [F, mem_filter, mem_univ, true_and] at hz ⊢
    exact Relation.ReflTransGen.trans hi' hz
  have heq : F i = F y' :=
    Finset.eq_of_subset_of_card_le hsub (hmin i (Relation.ReflTransGen.trans hy' hi'))
  have : y' ∈ F i := by
    rw [heq]
    simp only [F, mem_filter, mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  simp only [F, mem_filter, mem_univ, true_and] at this
  exact Relation.ReflTransGen.trans this hj

/-- Two BSCCs that share a state are equal. -/
theorem eq_of_isBSCC_of_mem {C D : Set S} (hC : M.IsBSCC C) (hD : M.IsBSCC D) {x : S}
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  ext z
  exact ⟨fun hz => M.mem_of_isBSCC_reachable hD hxD (hC.2.2 x hxC z hz),
    fun hz => M.mem_of_isBSCC_reachable hC hxC (hD.2.2 x hxD z hz)⟩

/-- A run along edges that visits a BSCC at time `k` stays in it from then on. -/
theorem mem_of_isBSCC_of_le {C : Set S} (hC : M.IsBSCC C) {ω : ℕ → S}
    (he : ∀ n, 0 < M.P (ω n) (ω (n + 1))) {k : ℕ} (hk : ω k ∈ C) :
    ∀ n, k ≤ n → ω n ∈ C := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hk
  | succ n _ ih => exact hC.2.1 _ ih _ (he n)

/-- The probability of never visiting a recurrent state (at a positive time) is `0`, by the
maximum principle for the fixed point `escMul_escapeProb`. -/
theorem escapeProb_recurrent (y : S) : M.escapeProb {x | M.IsRecurrent x} y = 0 := by
  set R := {x | M.IsRecurrent x}
  set v := M.escapeProb R
  obtain ⟨y0, -, hy0⟩ := Finset.exists_max_image univ v ⟨y, mem_univ y⟩
  set m := v y0
  have hv0 : ∀ z, 0 ≤ v z := M.escapeProb_nonneg R
  have hvm : ∀ z, v z ≤ m := fun z => hy0 z (mem_univ z)
  by_contra hne
  have hm : 0 < m := lt_of_lt_of_le ((hv0 y).lt_of_ne (Ne.symm hne)) (hvm y)
  have hind : ∀ k, Rᶜ.indicator v k ≤ m := fun k => by
    by_cases hk : k ∈ Rᶜ
    · rw [Set.indicator_of_mem hk]; exact hvm k
    · rw [Set.indicator_of_notMem hk]; exact hm.le
  have key : ∀ z, v z = m → ∀ j, M.Edge z j → j ∉ R ∧ v j = m := by
    intro z hz j hj
    have hjm : Rᶜ.indicator v j = m := by
      by_contra hlt
      have hlt' := lt_of_le_of_ne (hind j) hlt
      have : M.escMul R v z < m := by
        calc M.escMul R v z = ∑ k, M.P z k * Rᶜ.indicator v k := rfl
          _ < ∑ k, M.P z k * m := Finset.sum_lt_sum
              (fun k _ => mul_le_mul_of_nonneg_left (hind k) (M.P_nonneg z k))
              ⟨j, mem_univ j, mul_lt_mul_of_pos_left hlt' hj⟩
          _ = m := by rw [← Finset.sum_mul, M.P_row_sum, one_mul]
      rw [M.escMul_escapeProb] at this
      exact absurd hz this.ne
    by_cases hjR : j ∈ Rᶜ
    · rw [Set.indicator_of_mem hjR] at hjm
      exact ⟨hjR, hjm⟩
    · rw [Set.indicator_of_notMem hjR] at hjm
      exact absurd hjm hm.ne
  have hreach : ∀ z, M.Reachable y0 z → v z = m := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hbc ih => exact (key _ ih _ hbc).2
  obtain ⟨C, hC, c, hcC, hc⟩ := M.exists_isBSCC_reachable y0
  obtain ⟨j, hj⟩ := M.exists_edge c
  exact (key c (hreach c hc) j hj).1 ⟨C, hC, hC.2.1 c hcC j hj⟩

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Almost surely, a run visits some BSCC. -/
theorem ae_exists_reach_isBSCC (s : S) :
    ∀ᵐ ω ∂(M.runMeasure s), ∃ C : M.BSCC, ω ∈ reachEvent C.val := by
  set R := {x | M.IsRecurrent x}
  have h1 : M.reachProb s R = 1 := by
    rw [reachProb_eq, show M.escapeProb R = 0 from funext M.escapeProb_recurrent]
    simp
  have h2 : M.runMeasure s (reachEvent R) = 1 := (ENNReal.toReal_eq_one_iff _).1 h1
  have h3 : ∀ᵐ ω ∂(M.runMeasure s), ω ∈ reachEvent R := by
    rw [ae_mem_iff_measure_eq (measurableSet_reachEvent R).nullMeasurableSet, h2, measure_univ]
  filter_upwards [h3] with ω hω
  obtain ⟨k, C, hC, hk⟩ := hω
  exact ⟨⟨C, hC⟩, k, hk⟩

/-- For a BSCC `C ∋ c` and any start `s`: almost surely, if the run visits `C`, then its
mean-payoff ratio is the cycle ratio of `c`. -/
theorem ae_MPR_eq_cycleRatio_of_reach {C : Set S} (hC : M.IsBSCC C) {c : S} (hc : c ∈ C)
    (s : S) : ∀ᵐ ω ∂(M.runMeasure s), ω ∈ reachEvent C → M.MPR ω = M.cycleRatio c := by
  have hrec : M.IsRecurrent c := ⟨C, hC, hc⟩
  set lam := M.cycleRatio c with hlam
  have hD := hrec.expectedCycleDuration_pos
  let f : S → S → ℝ := fun i j => M.r i j - lam * M.d i j
  obtain ⟨u, hu⟩ := M.exists_killed_solution hC hc (M.stepMean f)
  -- first-step analysis: `u c = 𝔼[XRS] - λ 𝔼[XDS] = 0`
  have hus : u c = 0 := by
    rw [← M.integral_hitSum hC hc hc f hu]
    have : hitSum c f = fun ω => M.cycleReward c ω - lam * M.cycleDuration c ω := by
      funext ω
      simp only [hitSum, f, cycleReward_eq_hitSum, cycleDuration_eq_hitSum,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, integral_sub hrec.integrable_cycleReward
      (hrec.integrable_cycleDuration.const_mul lam), integral_const_mul]
    change M.expectedCycleReward c - lam * M.expectedCycleDuration c = 0
    rw [hlam, cycleRatio, div_mul_cancel₀ _ hD.ne', sub_self]
  -- the Poisson equation `f̄ = u - P u` on `C`
  have hpois : ∀ y ∈ C, M.stepMean f y = u y - M.Pmul u y := by
    intro y hy
    have h := hu y hy
    have hk : M.killedMul c u y = M.Pmul u y := by
      simp only [killedMul, Pmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [hj, hus]
      · rfl
    linarith
  filter_upwards [M.ae_edge s, M.ae_tendsto_martSum_div s f, M.ae_tendsto_avg_sub_Pmul s u,
    M.ae_tendsto_ratio s] with ω he h1 h2 hMPR hreach
  obtain ⟨K, hK⟩ := hreach
  have hstay := M.mem_of_isBSCC_of_le hC he hK
  set g : ℕ → ℝ := fun t => M.stepMean f (ω t) - (u (ω t) - M.Pmul u (ω t)) with hg_def
  set E := ∑ t ∈ range K, g t
  have hsum : ∀ N, K ≤ N → (N : ℝ)⁻¹ * (M.cumReward ω N - lam * M.cumDuration ω N) =
      (N : ℝ)⁻¹ * M.martSum f ω N +
        (N : ℝ)⁻¹ * ∑ n ∈ range N, (u (ω n) - M.Pmul u (ω n)) + (N : ℝ)⁻¹ * E := by
    intro N hN
    have hE : ∑ t ∈ range N, g t = E := (Finset.sum_subset (range_mono hN) fun t _ htK => by
      have hKt : K ≤ t := by simpa using htK
      simp only [hg_def, hpois _ (hstay t hKt), sub_self]).symm
    have hf : ∑ t ∈ range N, f (ω t) (ω (t + 1)) =
        M.cumReward ω N - lam * M.cumDuration ω N := by
      simp only [f, cumReward, cumDuration, Finset.sum_sub_distrib, Finset.mul_sum]
    have hgsum : ∑ t ∈ range N, M.stepMean f (ω t) =
        ∑ n ∈ range N, (u (ω n) - M.Pmul u (ω n)) + E := by
      rw [← hE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by simp only [hg_def]; ring
    rw [← hf, M.sum_edge_eq f ω N, hgsum]
    ring
  have h3 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * E) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const E
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (M.cumReward ω N - lam * M.cumDuration ω N))
      atTop (𝓝 0) := by
    have h4 := (h1.add h2).add h3
    rw [add_zero, add_zero] at h4
    refine Tendsto.congr' ?_ h4
    filter_upwards [eventually_ge_atTop K] with N hN using (hsum N hN).symm
  exact tendsto_nhds_unique hMPR (M.tendsto_ratio_of_tendsto_avg he hlim)

/-- **Decomposition over BSCCs**: for any representatives `rep C ∈ C`,
`𝔼_s[MPR] = ∑_C ℙ_s(Reach C) · cycleRatio (rep C)`. -/
theorem expectedMPR_eq_sum (rep : M.BSCC → S) (hrep : ∀ C, rep C ∈ C.val) (s : S) :
    M.expectedMPR s = ∑ C : M.BSCC, M.reachProb s C.val * M.cycleRatio (rep C) := by
  have hall : ∀ᵐ ω ∂(M.runMeasure s), ∀ C : M.BSCC,
      ω ∈ reachEvent C.val → M.MPR ω = M.cycleRatio (rep C) :=
    ae_all_iff.2 fun C => M.ae_MPR_eq_cycleRatio_of_reach C.2 (hrep C) s
  have hae : ∀ᵐ ω ∂(M.runMeasure s), M.MPR ω =
      ∑ C : M.BSCC, (reachEvent C.val).indicator 1 ω * M.cycleRatio (rep C) := by
    filter_upwards [hall, M.ae_exists_reach_isBSCC s, M.ae_edge s] with ω hω hex he
    obtain ⟨C0, k0, hk0⟩ := hex
    rw [Finset.sum_eq_single C0, Set.indicator_of_mem (show ω ∈ reachEvent C0.val from ⟨k0, hk0⟩), Pi.one_apply, one_mul]
    · exact hω C0 ⟨k0, hk0⟩
    · intro C _ hne
      rw [Set.indicator_of_notMem, zero_mul]
      rintro ⟨k, hk⟩
      exact hne (Subtype.ext (M.eq_of_isBSCC_of_mem C.2 C0.2
        (M.mem_of_isBSCC_of_le C.2 he hk _ (le_max_left k k0))
        (M.mem_of_isBSCC_of_le C0.2 he hk0 _ (le_max_right k k0))))
    · intro h
      exact absurd (mem_univ _) h
  rw [expectedMPR, integral_congr_ae hae, integral_finsetSum]
  · refine Finset.sum_congr rfl fun C _ => ?_
    rw [integral_mul_const, integral_indicator_one (measurableSet_reachEvent _), reachProb,
      measureReal_def]
  · intro C _
    exact ((integrable_const (1 : ℝ)).indicator (measurableSet_reachEvent _)).mul_const _

end FMS.MarkovChain

end
