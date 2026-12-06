module

public import FMS.Sec2.RunMeasure
public import FMS.Sec2.Cycles
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Run measures along a closed embedding of chains

If `F : T → S` is injective and the chain `M'` on `S` restricted to the image of `F` is the
chain `M` on `T` (`M'.P (F t) (F t') = M.P t t'`), then the run measure of `M'` from `F t` is
the image of the run measure of `M` from `t` (`runMeasure_map`), and the expected mean-payoff
ratios agree when the labels agree (`expectedMPR_map`). The proof computes the probabilities
of initial segments (`integral_cyl`) and uses uniqueness of projective limits.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec6

open MeasureTheory ProbabilityTheory Finset FMS.MarkovChain

/-- Two finite measures on `ℕ → X` with the same marginals on initial segments are equal. -/
theorem measure_eq_of_frestrictLe {X : Type*} [MeasurableSpace X] {μ ν : Measure (ℕ → X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n, μ.map (Preorder.frestrictLe n) = ν.map (Preorder.frestrictLe n)) : μ = ν := by
  let P : (I : Finset ℕ) → Measure ((i : I) → (fun _ : ℕ => X) i) := fun I => μ.map I.restrict
  have hμ : IsProjectiveLimit μ P := fun I => rfl
  have hP : IsProjectiveMeasureFamily (ι := ℕ) (α := fun _ => X) P := by
    intro I J hJI
    simp only [P]
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
      Finset.restrict₂_comp_restrict]
  have hν : IsProjectiveLimit ν P := by
    rw [isProjectiveLimit_nat_iff hP]
    intro n
    exact (h n).symm
  haveI : ∀ I, IsFiniteMeasure (P I) := fun I => by simp only [P]; infer_instance
  exact hμ.unique hν

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The event that a run starts with the first `a + 1` states of `x`. -/
def cyl (a : ℕ) (x : ℕ → S) : Set (ℕ → S) := {ω | ∀ i ≤ a, ω i = x i}

/-- The probability of `cyl a x` from `t`. -/
noncomputable def cylP (M : MarkovChain S) (t : S) (a : ℕ) (x : ℕ → S) : ℝ :=
  (if x 0 = t then 1 else 0) * ∏ i ∈ range a, M.P (x i) (x (i + 1))

theorem measurableSet_cyl (a : ℕ) (x : ℕ → S) : MeasurableSet (cyl a x) := by
  have : cyl a x = ⋂ i ∈ Finset.range (a + 1), (fun ω : ℕ → S => ω i) ⁻¹' {x i} := by
    ext ω; simp [cyl, Nat.lt_succ_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)

theorem integral_cyl (M : MarkovChain S) (t : S) (x : ℕ → S) :
    ∀ a, ∫ ω, (cyl a x).indicator 1 ω ∂(M.runMeasure t) = cylP M t a x := by
  intro a
  induction a with
  | zero =>
    have h : (fun ω => (cyl 0 x).indicator (1 : (ℕ → S) → ℝ) ω) =ᵐ[M.runMeasure t]
        fun _ => if x 0 = t then 1 else 0 := by
      filter_upwards [M.ae_zero t] with ω h0
      by_cases hx : x 0 = t
      · simp [cyl, Set.indicator, h0, hx]
      · have : ω 0 ≠ x 0 := by rw [h0]; exact Ne.symm hx
        simp [cyl, Set.indicator, this, hx]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul, cylP]
    simp
  | succ a ih =>
    let G : ((i : Iic a) → S) → ℝ := fun y => if ∀ i : Iic a, y i = x i then 1 else 0
    let H : S → S → ℝ := fun _ v => if v = x (a + 1) then 1 else 0
    have hsplit (ω : ℕ → S) : (cyl (a + 1) x).indicator (1 : (ℕ → S) → ℝ) ω =
        G (Preorder.frestrictLe a ω) * H (ω a) (ω (a + 1)) := by
      have e1 : (∀ i : Iic a, Preorder.frestrictLe a ω i = x i) ↔ ∀ i ≤ a, ω i = x i := by
        simp [Preorder.frestrictLe, Finset.restrict]
      have e2 : (∀ i ≤ a + 1, ω i = x i) ↔ (∀ i ≤ a, ω i = x i) ∧ ω (a + 1) = x (a + 1) := by
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (a + 1) with h | h
          · exact h1 i (by omega)
          · rw [show i = a + 1 by omega]; exact h2
      simp only [G, H, Set.indicator, cyl, Set.mem_setOf_eq, Pi.one_apply, e1, e2]
      split_ifs <;> simp_all
    have hG (ω : ℕ → S) : G (Preorder.frestrictLe a ω) = (cyl a x).indicator 1 ω := by
      simp only [G, Set.indicator, cyl, Preorder.frestrictLe, Finset.restrict, Set.mem_setOf_eq,
        Pi.one_apply, Subtype.forall, Finset.mem_Iic]
      by_cases hc : ∀ i ≤ a, ω i = x i
      · rw [if_pos hc]; exact if_pos hc
      · rw [if_neg hc]; exact if_neg hc
    simp_rw [hsplit]
    rw [M.integral_mul_step t a G H]
    have hstep (ω : ℕ → S) : G (Preorder.frestrictLe a ω) * ∑ j, M.P (ω a) j * H (ω a) j =
        M.P (x a) (x (a + 1)) * (cyl a x).indicator 1 ω := by
      simp only [H, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hG]
      by_cases hc : ω ∈ cyl a x
      · rw [Set.indicator_of_mem hc, hc a le_rfl]; simp
      · rw [Set.indicator_of_notMem hc]; simp
    simp_rw [hstep]
    rw [integral_const_mul, ih, cylP, cylP, Finset.prod_range_succ]
    ring

section Transport

variable {T : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
  (M : MarkovChain T) (M' : MarkovChain S) (F : T → S) (hF : Function.Injective F)
  (hP : ∀ t t', M'.P (F t) (F t') = M.P t t')

include hF hP in
/-- Outside the image no mass leaves the image. -/
theorem P_eq_zero_of_not_mem_range (z : T) {s : S} (hs : s ∉ Set.range F) : M'.P (F z) s = 0 := by
  classical
  have h1 := M'.P_row_sum (F z)
  have h2 : ∑ s ∈ Finset.univ.image F, M'.P (F z) s = 1 := by
    rw [Finset.sum_image fun a _ b _ h => hF h]
    simp_rw [hP]; exact M.P_row_sum z
  rw [← Finset.sum_add_sum_compl (Finset.univ.image F), h2, add_eq_left] at h1
  have hmem : s ∈ (Finset.univ.image F)ᶜ := by simpa using fun x => (fun h => hs ⟨x, h⟩)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => M'.P_nonneg _ _)).mp h1 s hmem

theorem measurable_mapRun : Measurable (fun (ω : ℕ → T) (n : ℕ) => F (ω n)) :=
  measurable_pi_iff.mpr fun n => (measurable_of_countable F).comp (measurable_pi_apply n)

include hF hP in
/-- **Run measures along a closed embedding.** -/
theorem runMeasure_map (t : T) :
    (M.runMeasure t).map (fun ω n => F (ω n)) = M'.runMeasure (F t) := by
  classical
  have : Nonempty T := ⟨t⟩
  refine measure_eq_of_frestrictLe fun a => Measure.ext_of_singleton fun (y : (i : Finset.Iic a) → S) => ?_
  let ybar : ℕ → S := fun i => if h : i ≤ a then y ⟨i, Finset.mem_Iic.2 h⟩ else F t
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S) a) :=
    Preorder.measurable_frestrictLe a
  rw [Measure.map_map hmeas (measurable_mapRun F), Measure.map_apply (hmeas.comp
    (measurable_mapRun F)) (measurableSet_singleton _), Measure.map_apply hmeas
    (measurableSet_singleton _)]
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => S) a ⁻¹' {y} = cyl a ybar := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, cyl, Set.mem_setOf_eq, ybar]
    constructor
    · rintro rfl i hi; simp [hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  have hpre' : (Preorder.frestrictLe (π := fun _ : ℕ => S) a ∘ fun (ω : ℕ → T) n => F (ω n)) ⁻¹' {y} =
      {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_setOf_eq,
      ybar]
    constructor
    · rintro rfl i hi; simp [hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  rw [hpre, hpre']
  have hR : (M'.runMeasure (F t)).real (cyl a ybar) = cylP M' (F t) a ybar := by
    rw [← integral_cyl M' (F t) ybar a, integral_indicator_one (measurableSet_cyl a ybar)]
  by_cases hall : ∀ i ≤ a, ∃ z, F z = ybar i
  · choose! x hx using hall
    have hev : {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} = cyl a x := by
      ext ω; simp only [Set.mem_setOf_eq, cyl]
      exact forall₂_congr fun i hi => by rw [← hx i hi]; exact hF.eq_iff
    rw [hev]
    have hL : (M.runMeasure t).real (cyl a x) = cylP M t a x := by
      rw [← integral_cyl M t x a, integral_indicator_one (measurableSet_cyl a x)]
    have hcyl : cylP M t a x = cylP M' (F t) a ybar := by
      unfold cylP
      congr 1
      · rw [← hx 0 (Nat.zero_le _)]; simp only [hF.eq_iff]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [← hx i (by omega), ← hx (i + 1) (by omega), hP]
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change (M.runMeasure t).real _ = (M'.runMeasure (F t)).real _
    rw [hL, hR, hcyl]
  · push Not at hall
    have hev : {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨i, hi, hne⟩ := hall
      exact hne (ω i) (h i hi)
    rw [hev, measure_empty]
    symm
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top]
    change (M'.runMeasure (F t)).real _ = _
    rw [hR, ENNReal.toReal_zero]
    -- the first index outside the image
    have hex : ∃ i, i ≤ a ∧ ∀ z, F z ≠ ybar i := hall
    let i₀ := Nat.find hex
    have hi₀ := Nat.find_spec hex
    unfold cylP
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · have : ybar 0 ≠ F t := fun h => hi₀.2 t (by rw [← h, ← h0])
      rw [if_neg this, zero_mul]
    · obtain ⟨j, hj⟩ : ∃ j, i₀ = j + 1 := ⟨i₀ - 1, by omega⟩
      have hjmin : ∃ z, F z = ybar j := by
        have := Nat.find_min hex (show j < i₀ by omega)
        push Not at this
        exact this (by omega)
      obtain ⟨z, hz⟩ := hjmin
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j) (Finset.mem_range.2 (by omega)) ?_)
      rw [← hz]
      refine P_eq_zero_of_not_mem_range M M' F hF hP z ?_
      rintro ⟨w, hw⟩
      exact hi₀.2 w (by rw [hw]; exact congrArg ybar hj.symm)

include hF hP in
/-- Expected mean-payoff ratios agree along a closed embedding with matching labels. -/
theorem expectedMPR_map (hr : ∀ t t', M'.r (F t) (F t') = M.r t t')
    (hd : ∀ t t', M'.d (F t) (F t') = M.d t t') (t : T) :
    M'.expectedMPR (F t) = M.expectedMPR t := by
  rw [expectedMPR, ← runMeasure_map M M' F hF hP t,
    integral_map (measurable_mapRun F).aemeasurable M'.measurable_MPR.aestronglyMeasurable]
  rw [expectedMPR]
  congr 1; funext ω
  simp only [MPR, cumReward, cumDuration, hr, hd]

end Transport

end FMS.Sec6

end
