module

public import FMS.Sec8.Tail
public import FMS.Statements.Sec8.WeightedEL

@[expose] public section

namespace FMS.Sec8

open MeasureTheory Filter FMS.Statements

theorem measurable_infValues {X : Type*} [MeasurableSpace X] (R : Finset ℚ)
    (reward : X → ℚ) (hreward : Measurable reward) :
    Measurable fun ω : ℕ → X => infValues R (fun t => reward (ω t)) := by
  classical
  let occurs : (ℕ → X) → ℚ → Prop := fun ω q => ∀ n, ∃ t ≥ n, reward (ω t) = q
  let flags : (ℕ → X) → (R → Bool) := fun ω q => decide (occurs ω q)
  have hoccurs (q : ℚ) : MeasurableSet {ω | occurs ω q} := by
    have : {ω | occurs ω q} = ⋂ n : ℕ, ⋃ t : ℕ, ⋃ _ : t ≥ n,
        (fun ω : ℕ → X => reward (ω t)) ⁻¹' {q} := by
      ext ω
      simp [occurs]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t =>
      MeasurableSet.iUnion fun _ =>
        (hreward.comp (measurable_pi_apply t)) (measurableSet_singleton q)
  have hflags : Measurable flags := measurable_pi_iff.2 fun q =>
    measurable_to_bool (by
      convert hoccurs q using 1
      ext ω
      simp [flags])
  have hfilter : Measurable fun v : R → Bool =>
      R.filter fun q => ∃ h : q ∈ R, v ⟨q, h⟩ = true :=
    measurable_of_countable _
  convert hfilter.comp hflags using 1
  ext ω q
  simp [flags, occurs, infValues]

theorem wel_payoff_eq_play : wel_payoff_eq_play_stmt := by
  intro k S A Sig _ _ _ _ _ G σ j C
  classical
  refine G.playExpectedObjective_eq_tailPayoff σ j _ _
    ((measurable_of_countable C.value).comp
      (measurable_infValues G.rewards (fun x : G.Step => (x.reward j : ℚ))
        (measurable_of_countable _))) fun ω F _ hev hfr => ?_
  unfold welObjective Game.welValue Game.infLabels WELCondition.value
  suffices heq : infValues G.rewards (fun t => ((ω t).reward j : ℚ)) =
      F.image (fun r => (r j : ℚ)) by rw [heq]
  ext q
  simp only [infValues, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, hq⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨t, ht, h⟩ := hq N
    exact ⟨(ω t).reward, hN t ht, h⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r j).property, fun n => ?_⟩
    obtain ⟨t, ht, h⟩ := frequently_atTop.1 (hfr r hr) n
    exact ⟨t, ht, by rw [h]⟩

end FMS.Sec8

end
