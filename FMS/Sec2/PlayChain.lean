module

public import FMS.Sec2.PlayRealise

/-!
# The enlarged chain of an implementation profile

For a profile `σ` of implementations, the mixed process of `implProfile σ` (every player
uses their implementation) is a Markov chain `implChain σ` on stage records with memories:
from `(x, 𝐦)` it moves to `(x', 𝐦')` with probability
`J_σ(𝐦, x.sig; x'.act, 𝐦') · Δ(x.state, x'.act)(x'.reward, x'.sig, x'.state)`.

* `map_shift_implChain`: started from a padded initial record `implStart σ`, its runs with
  the first coordinate dropped have the law `mixedMeasure (implProfile σ)`.
* `map_implChain_lump`: the projection `(x, 𝐦) ↦ (x.state, 𝐦, x.sig)` maps its runs to the
  runs of the induced chain `inducedChain σ j` from `initState σ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS

open MeasureTheory ProbabilityTheory Finset

theorem Distr.nonempty {X : Type*} [Fintype X] (D : Distr X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.sum_eq_one
  simp at this

namespace Game

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
variable (G : Game k S A Sig) (σ : FMProfile k A Sig)

/-- Every player uses their implementation. -/
def implProfile (σ : FMProfile k A Sig) : MixedProfile k A Sig := fun i => .inl (σ i)

theorem implProfile_toHistoryProfile : (implProfile σ).toHistoryProfile = σ.toHistoryProfile := by
  funext i; rfl

noncomputable instance (p : MixedProfile k A Sig) : DecidableEq (G.MixedStep p) :=
  Classical.decEq _

/-- The chain of stage records with memories (labels are irrelevant here). -/
noncomputable def implChain : MarkovChain (G.MixedStep (implProfile σ)) where
  P e e' := G.mixedStepDistr (implProfile σ) e.1.state e.1.sig (fun _ => []) e.2 e'
  r _ _ := 0
  d _ _ := 1
  P_nonneg _ _ := Distr.nonneg _ _
  P_row_sum _ := Distr.sum_eq_one _
  d_pos _ _ _ := one_pos

/-- A record whose state and signals are the game's initial ones (the action and reward
entries are padding). -/
noncomputable def startStep : G.Step :=
  let x : G.Step := Classical.choice
    (G.stepDistr σ.toHistoryProfile G.s₀ G.sig₀ (fun _ => [])).nonempty
  (x.1, x.2.1, G.sig₀, G.s₀)

/-- The padded initial state of `implChain σ`. -/
noncomputable def implStart : G.MixedStep (implProfile σ) :=
  (G.startStep σ, fun i => (σ i).m₀)

theorem implChain_P (e e' : G.MixedStep (implProfile σ)) :
    (G.implChain σ).P e e' =
      G.mixedStepDistr (implProfile σ) e.1.state e.1.sig (fun _ => []) e.2 e' := rfl

/-- The stage law of the mixed process of `implProfile σ` is the transition of `implChain σ`
from the last record. -/
theorem mixedStageKernel_impl (n : ℕ) (z : (i : Finset.Iic n) → G.MixedStep (implProfile σ)) :
    G.mixedStageKernel (implProfile σ) n z =
      ((G.implChain σ).row (z ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toPMF.toMeasure := by
  let top : Finset.Iic n := ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let ω' : ℕ → G.Step := fun i => (extendHist z i).1
  have hz : ω' n = (z top).1 := by simp only [ω', extendHist_of_le _ le_rfl]; rfl
  change (G.mixedStepDistr (implProfile σ) (G.playState ω' (n + 1)) (G.playSig ω' (n + 1))
    (G.playPast ω' (n + 1)) (z top).2).toPMF.toMeasure = _
  have h1 : G.playState ω' (n + 1) = (z top).1.state := by
    change (ω' n).state = _; rw [hz]
  have h2 : G.playSig ω' (n + 1) = (z top).1.sig := by
    change (ω' n).sig = _; rw [hz]
  rw [h1, h2]
  rfl

theorem measurable_shift {X : Type*} [MeasurableSpace X] :
    Measurable (fun (ω : ℕ → X) (n : ℕ) => ω (n + 1)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

/-- Dropping the padded first record of a run of `implChain σ` gives the mixed process. -/
theorem map_shift_implChain :
    ((G.implChain σ).runMeasure (G.implStart σ)).map (fun ω n => ω (n + 1)) =
      G.mixedMeasure (implProfile σ) := by
  refine Sec6.measure_eq_of_frestrictLe fun a =>
    Measure.ext_of_singleton fun (z : (i : Finset.Iic a) → G.MixedStep (implProfile σ)) => ?_
  let xbar : ℕ → G.MixedStep (implProfile σ) := extendHist z
  let w : ℕ → G.MixedStep (implProfile σ) := fun i => match i with
    | 0 => G.implStart σ
    | i + 1 => xbar i
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => G.MixedStep (implProfile σ)) a) :=
    Preorder.measurable_frestrictLe a
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => G.MixedStep (implProfile σ)) a ⁻¹' {z} =
      {ω | ∀ i ≤ a, ω i = xbar i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, xbar]
    constructor
    · rintro rfl i hi; simp [extendHist_of_le _ hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [extendHist_of_le _ (Finset.mem_Iic.1 i.2), Preorder.frestrictLe] using this
  rw [Measure.map_map hmeas measurable_shift, Measure.map_apply (hmeas.comp measurable_shift)
    (measurableSet_singleton _), Measure.map_apply hmeas (measurableSet_singleton _),
    Set.preimage_comp, hpre]
  have hmS : MeasurableSet {ω : ℕ → G.MixedStep (implProfile σ) | ∀ i ≤ a, ω i = xbar i} :=
    measurableSet_of_dep a fun ω ω' h => forall₂_congr fun i hi => by rw [h i hi]
  have hR : (G.mixedMeasure (implProfile σ)).real {ω | ∀ i ≤ a, ω i = xbar i} =
      (G.implChain σ).P (G.implStart σ) (xbar 0) * ∏ i ∈ range a, (G.implChain σ).P (xbar i) (xbar (i + 1)) := by
    rw [← integral_indicator_one hmS, mixedMeasure,
      Traj.integral_cyl_trajMeasure _ (fun n z => ((G.implChain σ).row (z ⟨n, Finset.mem_Iic.2 le_rfl⟩)))
        _ (G.mixedStageKernel_impl σ) xbar a]
    rfl
  have hL : ((G.implChain σ).runMeasure (G.implStart σ)).real
      ((fun ω n => ω (n + 1)) ⁻¹' {ω | ∀ i ≤ a, ω i = xbar i}) =
      (G.implChain σ).P (G.implStart σ) (xbar 0) * ∏ i ∈ range a, (G.implChain σ).P (xbar i) (xbar (i + 1)) := by
    have hae : ((fun ω n => ω (n + 1)) ⁻¹' {ω : ℕ → G.MixedStep (implProfile σ) | ∀ i ≤ a, ω i = xbar i}).indicator
        (1 : (ℕ → G.MixedStep (implProfile σ)) → ℝ) =ᵐ[(G.implChain σ).runMeasure (G.implStart σ)]
        (Sec6.cyl (a + 1) w).indicator 1 := by
      filter_upwards [(G.implChain σ).ae_zero (G.implStart σ)] with ω h0
      have : ω ∈ (fun ω n => ω (n + 1)) ⁻¹' {ω : ℕ → G.MixedStep (implProfile σ) | ∀ i ≤ a, ω i = xbar i} ↔
          ω ∈ Sec6.cyl (a + 1) w := by
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Sec6.cyl]
        constructor
        · intro h i hi
          cases i with
          | zero => exact h0
          | succ i => exact h i (by omega)
        · intro h i hi; exact h (i + 1) (by omega)
      by_cases hω : ω ∈ Sec6.cyl (a + 1) w
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (this.2 hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (fun h => hω (this.1 h))]
    rw [← integral_indicator_one (measurable_shift hmS), integral_congr_ae hae,
      Sec6.integral_cyl, Sec6.cylP, Finset.prod_range_succ']
    simp [w, mul_comm]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change ((G.implChain σ).runMeasure (G.implStart σ)).real _ = (G.mixedMeasure (implProfile σ)).real _
  rw [hL, hR]

/-! ### Projection to the induced chain -/

/-- The stage record of a state of `implChain σ`. -/
def recOf (e : G.MixedStep (implProfile σ)) : G.Step := e.1

/-- The memory vector of a state of `implChain σ`. -/
def memOf (e : G.MixedStep (implProfile σ)) : (j : Fin k) → (σ j).Mem := e.2

/-- The induced state `(v, 𝐦, 𝐬)` after a record. -/
def implProj (e : G.MixedStep (implProfile σ)) : G.InducedState σ :=
  ((G.recOf σ e).state, G.memOf σ e, (G.recOf σ e).sig)

theorem implProj_implStart : G.implProj σ (G.implStart σ) = G.initState σ := rfl

/-- Records are induced states together with the action and reward vectors. -/
def implEquiv : G.MixedStep (implProfile σ) ≃
    G.InducedState σ × ((Fin k → A) × (Fin k → G.rewards)) where
  toFun e := ((e.1.state, e.2, e.1.sig), (e.1.act, e.1.reward))
  invFun q := ((q.2.1, q.2.2, q.1.2.2, q.1.1), q.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sums against a row of `implChain σ`, regrouped by induced target state. -/
theorem sum_implChain_P (e : G.MixedStep (implProfile σ)) (F : G.MixedStep (implProfile σ) → ℝ) :
    ∑ e', (G.implChain σ).P e e' * F e' =
      ∑ Y : G.InducedState σ, ∑ a : Fin k → A, ∑ c : Fin k → G.rewards,
        jointProb σ (G.memOf σ e) (G.recOf σ e).sig a Y.2.1 *
          G.trans (G.recOf σ e).state a (c, Y.2.2, Y.1) *
          F ((G.implEquiv σ).symm (Y, (a, c))) := by
  rw [← Fintype.sum_equiv (G.implEquiv σ).symm (fun q => (G.implChain σ).P e
    ((G.implEquiv σ).symm q) * F ((G.implEquiv σ).symm q)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem implProj_implEquiv_symm (Y : G.InducedState σ) (a : Fin k → A)
    (c : Fin k → G.rewards) : G.implProj σ ((G.implEquiv σ).symm (Y, (a, c))) = Y := rfl

variable [DecidableEq S] [DecidableEq Sig]

/-- The transition mass of `implChain σ` into a fibre of the projection is the induced
transition probability. -/
theorem sum_fibre_implChain (e : G.MixedStep (implProfile σ)) (Y₀ : G.InducedState σ) :
    ∑ e' ∈ univ.filter (fun e' => G.implProj σ e' = Y₀), (G.implChain σ).P e e' =
      G.inducedProb σ (G.implProj σ e) Y₀ := by
  rw [Finset.sum_subtype (univ.filter _) (p := fun e' => G.implProj σ e' = Y₀) (by simp)]
  let eqv : {e' // G.implProj σ e' = Y₀} ≃ (Fin k → A) × (Fin k → G.rewards) :=
    { toFun := fun e' => ((G.recOf σ e'.1).act, (G.recOf σ e'.1).reward)
      invFun := fun q => ⟨(G.implEquiv σ).symm (Y₀, q), rfl⟩
      left_inv := fun e' => by
        obtain ⟨e', he'⟩ := e'
        subst he'
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eqv _ (fun q => (G.implChain σ).P e ((G.implEquiv σ).symm (Y₀, q)))
    (fun e' => by
      obtain ⟨e', he'⟩ := e'
      subst he'
      rfl), Fintype.sum_prod_type]
  rfl

theorem map_implChain_lump (j : Fin k) :
    ((G.implChain σ).runMeasure (G.implStart σ)).map (fun ω n => G.implProj σ (ω n)) =
      (G.inducedChain σ j).runMeasure (G.initState σ) :=
  MarkovChain.runMeasure_map_lump _ _ _ (fun t s' => G.sum_fibre_implChain σ t s') _

end Game

end FMS

end
