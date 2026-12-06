module

public import FMS.Defs.PlayMeasure
public import FMS.Sec6.ChainTransport
public import FMS.Sec2.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Trajectory measures on finite stage types

Generic facts about `Kernel.trajMeasure` when every stage has the same finite discrete type:

* `integral_comp_zero_trajMeasure`: the first coordinate has law `μ₀`;
* `integral_mul_succ_trajMeasure`: the one-step property in integral form, for a function of
  the prefix times a function of the next coordinate;
* `integral_toPMF`: integrals against `Distr.toPMF.toMeasure` are finite sums.
* `MarkovChain.runMeasure_map_lump`: a chain lumps onto another chain along a (not
  necessarily injective) map when the fibre sums of the transition matrix match.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS

open MeasureTheory ProbabilityTheory Finset

namespace Traj

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Integrals against the measure of a finite distribution are finite sums. -/
theorem integral_toPMF (D : Distr X) (g : X → ℝ) :
    ∫ y, g y ∂D.toPMF.toMeasure = ∑ x, D x * g x := by
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ENNReal.toReal_ofReal (D.nonneg x)]

theorem integral_indicator_singleton (D : Distr X) (x₀ : X) :
    ∫ y, ({x₀} : Set X).indicator (1 : X → ℝ) y ∂D.toPMF.toMeasure = D x₀ := by
  rw [integral_indicator_one (measurableSet_singleton _), measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Distr.toPMF_apply,
    ENNReal.toReal_ofReal (D.nonneg x₀)]

variable (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
  (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]

/-- The prefix through `0` of a trajectory has the law `μ₀`. -/
theorem map_zero_trajMeasure :
    (Kernel.trajMeasure (X := fun _ => X) μ₀ κ).map (fun ω => ω 0) = μ₀ := by
  have h2 := Kernel.traj_map_frestrictLe_of_le (X := fun _ => X) (κ := κ) (le_refl 0)
  have h3 : (Kernel.trajMeasure (X := fun _ => X) μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun _ : Iic 0 => X)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), h2,
      Measure.deterministic_comp_eq_map]
    have hid : (Preorder.frestrictLe₂ (π := fun _ : ℕ => X) (le_refl 0)) = id := by
      funext y i; rfl
    rw [hid, Measure.map_id]
  have hcomp : (fun ω : ℕ → X => ω 0) =
      (fun y : (i : Iic 0) → X => y ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), h3,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem integral_comp_zero_trajMeasure (g : X → ℝ) :
    ∫ ω, g (ω 0) ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) = ∫ y, g y ∂μ₀ := by
  conv_rhs => rw [← map_zero_trajMeasure μ₀ κ]
  rw [integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]

/-- **One-step property** of a trajectory measure, in integral form. -/
theorem integral_mul_succ_trajMeasure (n : ℕ) (f : ((i : Iic n) → X) → ℝ) (g : X → ℝ) :
    ∫ ω, f (Preorder.frestrictLe n ω) * g (ω (n + 1))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ ω, f (Preorder.frestrictLe n ω) * ∫ y, g y ∂(κ n (Preorder.frestrictLe n ω))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X) (μ₀ := μ₀) (κ := κ) (a := n)
  let F : ((i : Iic n) → X) × X → ℝ := fun p => f p.1 * g p.2
  have h1 : ∫ ω, f (Preorder.frestrictLe n ω) * g (ω (n + 1))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ p, F p ∂((Kernel.trajMeasure (X := fun _ => X) μ₀ κ).map
        (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map (by fun_prop) (measurable_of_countable F).aestronglyMeasurable]
  rw [h1, ← key, Measure.integral_compProd Integrable.of_finite]
  rw [integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
  congr 1 with ω
  simp only [F]
  rw [integral_const_mul]

/-- **Cylinder formula** for a trajectory measure whose stages are finite distributions. -/
theorem integral_cyl_trajMeasure (D₀ : Distr X) (D : (n : ℕ) → ((i : Iic n) → X) → Distr X)
    (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n z, κ n z = (D n z).toPMF.toMeasure) (x : ℕ → X) :
    ∀ n, ∫ ω, ({ω : ℕ → X | ∀ i ≤ n, ω i = x i}).indicator 1 ω
        ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) =
      D₀ (x 0) * ∏ i ∈ range n, D i (Preorder.frestrictLe i x) (x (i + 1)) := by
  intro n
  induction n with
  | zero =>
    have hind : ({ω : ℕ → X | ∀ i ≤ 0, ω i = x i}).indicator (1 : (ℕ → X) → ℝ) =
        fun ω => ({x 0} : Set X).indicator (1 : X → ℝ) (ω 0) := by
      funext ω
      have e : ω ∈ {ω : ℕ → X | ∀ i ≤ 0, ω i = x i} ↔ ω 0 ∈ ({x 0} : Set X) := by
        simp
      by_cases h : ω 0 = x 0
      · rw [Set.indicator_of_mem (e.2 h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (fun h' => h (e.1 h')), Set.indicator_of_notMem h]
    rw [hind]
    beta_reduce
    rw [integral_comp_zero_trajMeasure, integral_indicator_singleton]
    simp
  | succ n ih =>
    let f : ((i : Iic n) → X) → ℝ := ({z | ∀ i : Iic n, z i = x i}).indicator 1
    let g : X → ℝ := ({x (n + 1)} : Set X).indicator 1
    have hfr (ω : ℕ → X) :
        Preorder.frestrictLe n ω ∈ {z : (i : Iic n) → X | ∀ i : Iic n, z i = x i}
          ↔ ∀ i ≤ n, ω i = x i := by
      simp only [Set.mem_setOf_eq, Preorder.frestrictLe, Finset.restrict, Subtype.forall,
        Finset.mem_Iic]
    have hsplit (ω : ℕ → X) : ({ω : ℕ → X | ∀ i ≤ n + 1, ω i = x i}).indicator 1 ω =
        f (Preorder.frestrictLe n ω) * g (ω (n + 1)) := by
      have e : ω ∈ {ω : ℕ → X | ∀ i ≤ n + 1, ω i = x i} ↔
          (∀ i ≤ n, ω i = x i) ∧ ω (n + 1) = x (n + 1) := by
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (n + 1) with h | h
          · exact h1 i (by omega)
          · rw [show i = n + 1 by omega, h2]
      simp only [f, g]
      by_cases h1 : ∀ i ≤ n, ω i = x i
      · by_cases h2 : ω (n + 1) = x (n + 1)
        · rw [Set.indicator_of_mem (e.2 ⟨h1, h2⟩), Set.indicator_of_mem ((hfr ω).2 h1),
            Set.indicator_of_mem (Set.mem_singleton_iff.2 h2)]
          simp
        · rw [Set.indicator_of_notMem (fun h => h2 (e.1 h).2),
            Set.indicator_of_notMem (fun h => h2 (Set.mem_singleton_iff.1 h))]
          simp
      · rw [Set.indicator_of_notMem (fun h => h1 (e.1 h).1),
          Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h))]
        simp
    have hpt (ω : ℕ → X) :
        f (Preorder.frestrictLe n ω) * ∫ y, g y ∂(κ n (Preorder.frestrictLe n ω)) =
          ({ω : ℕ → X | ∀ i ≤ n, ω i = x i}).indicator 1 ω *
            D n (Preorder.frestrictLe n x) (x (n + 1)) := by
      rw [hκ, integral_indicator_singleton]
      simp only [f]
      by_cases h1 : ∀ i ≤ n, ω i = x i
      · rw [Set.indicator_of_mem ((hfr ω).2 h1),
          Set.indicator_of_mem (show ω ∈ {ω : ℕ → X | ∀ i ≤ n, ω i = x i} from h1)]
        have : Preorder.frestrictLe n ω = Preorder.frestrictLe n x := by
          funext i
          simp only [Preorder.frestrictLe, Finset.restrict]
          exact h1 i (Finset.mem_Iic.1 i.2)
        rw [this]; rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((hfr ω).1 h)),
          Set.indicator_of_notMem (fun h : ω ∈ {ω : ℕ → X | ∀ i ≤ n, ω i = x i} => h1 h),
          zero_mul, zero_mul]
    simp_rw [hsplit]
    rw [integral_mul_succ_trajMeasure]
    simp_rw [hpt]
    rw [integral_mul_const, ih, Finset.prod_range_succ]
    ring

end Traj

namespace MarkovChain

variable {T S : Type*} [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Cylinder masses of the image of a run under a lumping map. -/
theorem integral_lump_cyl (M : MarkovChain T) (M' : MarkovChain S) (F : T → S)
    (hP : ∀ t s', ∑ t' ∈ univ.filter (fun t' => F t' = s'), M.P t t' = M'.P (F t) s')
    (t : T) (y : ℕ → S) (a : ℕ) :
    ∫ ω, (if ∀ i ≤ a, F (ω i) = y i then (1 : ℝ) else 0) ∂(M.runMeasure t) =
      Sec6.cylP M' (F t) a y := by
  induction a with
  | zero =>
    have h : (fun ω : ℕ → T => if ∀ i ≤ (0 : ℕ), F (ω i) = y i then (1 : ℝ) else 0) =ᵐ[M.runMeasure t]
        fun _ => if y 0 = F t then 1 else 0 := by
      filter_upwards [M.ae_zero t] with ω h0
      have : (∀ i ≤ (0 : ℕ), F (ω i) = y i) ↔ y 0 = F t := by
        constructor
        · intro h; rw [← h 0 le_rfl, h0]
        · intro h i hi; rw [Nat.le_zero.1 hi, h0, h]
      simp only [this]
    refine (integral_congr_ae h).trans ?_
    rw [integral_const, probReal_univ, one_smul, Sec6.cylP]
    simp
  | succ a ih =>
    let H : T → T → ℝ := fun _ v => if F v = y (a + 1) then 1 else 0
    have hsplit (ω : ℕ → T) : (if ∀ i ≤ a + 1, F (ω i) = y i then (1 : ℝ) else 0) =
        (if ∀ i ≤ a, F (ω i) = y i then (1 : ℝ) else 0) * H (ω a) (ω (a + 1)) := by
      have e2 : (∀ i ≤ a + 1, F (ω i) = y i) ↔
          (∀ i ≤ a, F (ω i) = y i) ∧ F (ω (a + 1)) = y (a + 1) := by
        constructor
        · intro h; exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (a + 1) with h | h
          · exact h1 i (by omega)
          · rw [show i = a + 1 by omega]; exact h2
      simp only [H, e2]
      split_ifs <;> simp_all
    simp_rw [hsplit]
    rw [M.integral_mul_step' t a (f := fun ω => if ∀ i ≤ a, F (ω i) = y i then (1 : ℝ) else 0)
      (fun ω ω' h => if_congr (forall₂_congr fun i hi => by rw [h i hi]) rfl rfl) H]
    have hstep (ω : ℕ → T) : (if ∀ i ≤ a, F (ω i) = y i then (1 : ℝ) else 0) *
        ∑ j, M.P (ω a) j * H (ω a) j =
        M'.P (y a) (y (a + 1)) * (if ∀ i ≤ a, F (ω i) = y i then (1 : ℝ) else 0) := by
      split_ifs with hc
      · have hs : ∑ j, M.P (ω a) j * H (ω a) j = M'.P (F (ω a)) (y (a + 1)) := by
          rw [← hP, Finset.sum_filter]
          simp [H, mul_ite]
        rw [hs, hc a le_rfl]; ring
      · simp
    simp_rw [hstep]
    rw [integral_const_mul, ih, Sec6.cylP, Sec6.cylP, Finset.prod_range_succ]
    ring

/-- **Lumping.** If the transition mass of `M` from `t` into each fibre of `F` is the
transition probability of `M'` from `F t`, the image of runs of `M` are runs of `M'`. -/
theorem runMeasure_map_lump (M : MarkovChain T) (M' : MarkovChain S) (F : T → S)
    (hP : ∀ t s', ∑ t' ∈ univ.filter (fun t' => F t' = s'), M.P t t' = M'.P (F t) s')
    (t : T) : (M.runMeasure t).map (fun ω n => F (ω n)) = M'.runMeasure (F t) := by
  refine Sec6.measure_eq_of_frestrictLe fun a =>
    Measure.ext_of_singleton fun (y : (i : Finset.Iic a) → S) => ?_
  let ybar : ℕ → S := fun i => if h : i ≤ a then y ⟨i, Finset.mem_Iic.2 h⟩ else F t
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => S) a) :=
    Preorder.measurable_frestrictLe a
  rw [Measure.map_map hmeas (Sec6.measurable_mapRun F), Measure.map_apply (hmeas.comp
    (Sec6.measurable_mapRun F)) (measurableSet_singleton _), Measure.map_apply hmeas
    (measurableSet_singleton _)]
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => S) a ⁻¹' {y} = Sec6.cyl a ybar := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Sec6.cyl, Set.mem_setOf_eq, ybar]
    constructor
    · rintro rfl i hi; simp [hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  have hpre' : (Preorder.frestrictLe (π := fun _ : ℕ => S) a ∘ fun (ω : ℕ → T) n => F (ω n)) ⁻¹'
      {y} = {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_setOf_eq,
      ybar]
    constructor
    · rintro rfl i hi; simp [hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  rw [hpre, hpre']
  have hR : (M'.runMeasure (F t)).real (Sec6.cyl a ybar) = Sec6.cylP M' (F t) a ybar := by
    rw [← Sec6.integral_cyl M' (F t) ybar a,
      integral_indicator_one (Sec6.measurableSet_cyl a ybar)]
  have hmS : MeasurableSet {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} := by
    have : {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} =
        ⋂ i ∈ Finset.range (a + 1), (fun ω : ℕ → T => F (ω i)) ⁻¹' {ybar i} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      ((measurable_of_countable F).comp (measurable_pi_apply i)) (measurableSet_singleton _)
  have hL : (M.runMeasure t).real {ω : ℕ → T | ∀ i ≤ a, F (ω i) = ybar i} =
      Sec6.cylP M' (F t) a ybar := by
    rw [← integral_lump_cyl M M' F hP t ybar a, ← integral_indicator_one hmS]
    congr 1; funext ω; simp [Set.indicator_apply]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (M.runMeasure t).real _ = (M'.runMeasure (F t)).real _
  rw [hL, hR]

end MarkovChain

end FMS

end
