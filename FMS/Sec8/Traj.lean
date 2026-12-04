module

public import FMS.Sec2.PlayTraj

/-!
# Images of trajectory measures under adapted maps (infrastructure for Section 8)

For trajectory measures on finite discrete stage types whose stages are finite distributions,
`map_trajMeasure_of_adapted` identifies the image of the law under an adapted map
`Φ : (ℕ → X) → (ℕ → Y)` (the `t`-th output depends only on the first `t + 1` inputs). It is
enough that the fibre sums of the stage distributions match, and only along prefixes that have
positive probability (`ae_good`).

* `integral_dep_succ`: the one-step property for a function of the prefix through `n` and the
  next coordinate.
* `ae_good`: almost surely, every step of a trajectory has positive probability.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.Traj

open MeasureTheory ProbabilityTheory Finset

theorem toMeasure_dirac {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    (Distr.dirac x).toPMF.toMeasure = Measure.dirac x := by
  have : (Distr.dirac x).toPMF = PMF.pure x := by
    ext y
    simp only [Distr.toPMF_apply, PMF.pure_apply]
    change ENNReal.ofReal (if y = x then 1 else 0) = _
    split_ifs <;> simp
  rw [this, PMF.toMeasure_pure]

theorem nonempty_of_distr {X : Type*} [Fintype X] (D : Distr X) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.sum_eq_one
  simp at this

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Extension of a prefix by a default value. -/
def extend (n : ℕ) (s : X) (x : (i : Iic n) → X) : ℕ → X :=
  fun k => if h : k ≤ n then x ⟨k, mem_Iic.2 h⟩ else s

theorem extend_frestrictLe {n : ℕ} (s : X) (ω : ℕ → X) {k : ℕ} (hk : k ≤ n) :
    extend n s (Preorder.frestrictLe n ω) k = ω k := by
  simp [extend, hk]

section OneStep

variable (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
  (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]

/-- **One-step property** for a function of the prefix and of the next coordinate. -/
theorem integral_succ_trajMeasure (n : ℕ) (F : ((i : Iic n) → X) → X → ℝ) :
    ∫ ω, F (Preorder.frestrictLe n ω) (ω (n + 1)) ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ ω, ∫ y, F (Preorder.frestrictLe n ω) y ∂(κ n (Preorder.frestrictLe n ω))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X) (μ₀ := μ₀) (κ := κ) (a := n)
  let F' : ((i : Iic n) → X) × X → ℝ := fun p => F p.1 p.2
  have h1 : ∫ ω, F (Preorder.frestrictLe n ω) (ω (n + 1))
        ∂(Kernel.trajMeasure (X := fun _ => X) μ₀ κ) =
      ∫ p, F' p ∂((Kernel.trajMeasure (X := fun _ => X) μ₀ κ).map
        (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map (by fun_prop) (measurable_of_countable F').aestronglyMeasurable]
  rw [h1, ← key, Measure.integral_compProd Integrable.of_finite]
  rw [integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]

end OneStep

variable (D₀ : Distr X) (D : (n : ℕ) → ((i : Iic n) → X) → Distr X)
  (κ : (n : ℕ) → Kernel ((i : Iic n) → X) X) [∀ n, IsMarkovKernel (κ n)]
  (hκ : ∀ n z, κ n z = (D n z).toPMF.toMeasure)

include hκ in
/-- One-step property for a function `G ω x` that depends on `ω` only through its prefix
through `n`. -/
theorem integral_dep_succ (n : ℕ) (Gf : (ℕ → X) → X → ℝ)
    (hG : ∀ ω ω' x, (∀ i ≤ n, ω i = ω' i) → Gf ω x = Gf ω' x) :
    ∫ ω, Gf ω (ω (n + 1)) ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) =
      ∫ ω, ∑ x, D n (Preorder.frestrictLe n ω) x * Gf ω x
        ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ) := by
  have s : X := Classical.choice (nonempty_of_distr D₀)
  have hext : ∀ ω x, Gf ω x = Gf (extend n s (Preorder.frestrictLe n ω)) x := fun ω x =>
    hG _ _ x fun i hi => (extend_frestrictLe s ω hi).symm
  have e1 : (fun ω => Gf ω (ω (n + 1))) =
      fun ω => Gf (extend n s (Preorder.frestrictLe n ω)) (ω (n + 1)) :=
    funext fun ω => hext ω _
  have e2 : (fun ω => ∑ x, D n (Preorder.frestrictLe n ω) x * Gf ω x) =
      fun ω => ∑ x, D n (Preorder.frestrictLe n ω) x *
        Gf (extend n s (Preorder.frestrictLe n ω)) x :=
    funext fun ω => Finset.sum_congr rfl fun x _ => by rw [hext ω x]
  rw [e1, e2, integral_succ_trajMeasure D₀.toPMF.toMeasure κ n
    (fun z x => Gf (extend n s z) x)]
  congr 1 with ω
  rw [hκ, Traj.integral_toPMF]

/-- A trajectory is *good up to `n`* if its first coordinate and its first `n` steps have
positive probability. -/
def Good (n : ℕ) (ω : ℕ → X) : Prop :=
  0 < D₀ (ω 0) ∧ ∀ t < n, 0 < D t (Preorder.frestrictLe t ω) (ω (t + 1))

theorem good_dep {n : ℕ} {ω ω' : ℕ → X} (h : ∀ i ≤ n, ω i = ω' i) :
    Good D₀ D n ω ↔ Good D₀ D n ω' := by
  have hpre : ∀ t ≤ n, Preorder.frestrictLe t ω = Preorder.frestrictLe t ω' := fun t ht => by
    funext i
    exact h i.1 ((mem_Iic.1 i.2).trans ht)
  unfold Good
  rw [h 0 (Nat.zero_le _)]
  refine and_congr Iff.rfl (forall₂_congr fun t ht => ?_)
  rw [hpre t ht.le, h (t + 1) ht]

include hκ in
/-- Almost surely, every step of a trajectory has positive probability. -/
theorem ae_good :
    ∀ᵐ ω ∂(Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ), ∀ n, Good D₀ D n ω := by
  set μ := Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ
  -- an event whose indicator has integral zero is null
  have hnull : ∀ (E : Set (ℕ → X)), MeasurableSet E →
      ∫ ω, E.indicator (1 : (ℕ → X) → ℝ) ω ∂μ = 0 → ∀ᵐ ω ∂μ, ω ∉ E := by
    intro E hE h
    rw [integral_indicator_one hE, measureReal_eq_zero_iff] at h
    exact measure_eq_zero_iff_ae_notMem.1 h
  have h0 : ∀ᵐ ω ∂μ, 0 < D₀ (ω 0) := by
    have hE : MeasurableSet {ω : ℕ → X | D₀ (ω 0) = 0} :=
      (measurable_pi_apply (X := fun _ : ℕ => X) 0) (Set.toFinite {x : X | D₀ x = 0}).measurableSet
    have := hnull _ hE (by
      have : ({ω : ℕ → X | D₀ (ω 0) = 0}).indicator (1 : (ℕ → X) → ℝ) =
          fun ω => (fun x => if D₀ x = 0 then (1 : ℝ) else 0) (ω 0) := by
        funext ω; simp [Set.indicator_apply]
      rw [this, FMS.Traj.integral_comp_zero_trajMeasure, FMS.Traj.integral_toPMF]
      exact Finset.sum_eq_zero fun x _ => by split_ifs with h <;> simp [h])
    filter_upwards [this] with ω hω
    exact lt_of_le_of_ne (D₀.nonneg _) (Ne.symm hω)
  have hs : ∀ t, ∀ᵐ ω ∂μ, 0 < D t (Preorder.frestrictLe t ω) (ω (t + 1)) := by
    intro t
    have hm : Measurable fun ω : ℕ → X => D t (Preorder.frestrictLe t ω) (ω (t + 1)) := by
      have : Measurable fun p : ((i : Iic t) → X) × X => D t p.1 p.2 := measurable_of_countable _
      exact this.comp (f := fun ω : ℕ → X => (Preorder.frestrictLe t ω, ω (t + 1)))
        ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply _))
    have hE : MeasurableSet {ω : ℕ → X | D t (Preorder.frestrictLe t ω) (ω (t + 1)) = 0} :=
      hm (measurableSet_singleton 0)
    have := hnull _ hE (by
      have : ({ω : ℕ → X | D t (Preorder.frestrictLe t ω) (ω (t + 1)) = 0}).indicator
          (1 : (ℕ → X) → ℝ) = fun ω => (fun ω x => if D t (Preorder.frestrictLe t ω) x = 0
            then (1 : ℝ) else 0) ω (ω (t + 1)) := by
        funext ω; simp [Set.indicator_apply]
      rw [this, integral_dep_succ D₀ D κ hκ t _ (fun ω ω' x h => by
        have : Preorder.frestrictLe t ω = Preorder.frestrictLe t ω' := by
          funext i; exact h i.1 (mem_Iic.1 i.2)
        simp only [this])]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => ?_)
      exact Finset.sum_eq_zero fun x _ => by split_ifs with h <;> simp [h])
    filter_upwards [this] with ω hω
    exact lt_of_le_of_ne ((D t _).nonneg _) (Ne.symm hω)
  filter_upwards [h0, ae_all_iff.2 hs] with ω h0 hs n
  exact ⟨h0, fun t _ => hs t⟩

theorem measurable_of_adapted (Φ : (ℕ → X) → ℕ → Y) (s : X)
    (hΦ : ∀ t ω ω', (∀ i ≤ t, ω i = ω' i) → Φ ω t = Φ ω' t) : Measurable Φ :=
  measurable_pi_iff.2 fun t => FMS.MarkovChain.measurable_of_dep (S := X) (hΦ t) s

open Classical in
include hκ in
/-- **Images under adapted maps.** If `Φ` is adapted and the fibre sums of the stage
distributions match along positive-probability prefixes, then `Φ` maps the trajectory measure
of `(D₀, D)` to that of `(E₀, E)`. -/
theorem map_trajMeasure_of_adapted (E₀ : Distr Y) (E : (n : ℕ) → ((i : Iic n) → Y) → Distr Y)
    (κ' : (n : ℕ) → Kernel ((i : Iic n) → Y) Y) [∀ n, IsMarkovKernel (κ' n)]
    (hκ' : ∀ n z, κ' n z = (E n z).toPMF.toMeasure)
    (Φ : (ℕ → X) → ℕ → Y) (hΦ : ∀ t ω ω', (∀ i ≤ t, ω i = ω' i) → Φ ω t = Φ ω' t)
    (h0 : ∀ y, ∑ x, (if Φ (fun _ => x) 0 = y then D₀ x else 0) = E₀ y)
    (hstep : ∀ n ω, Good D₀ D n ω → ∀ y,
      ∑ x, (if Φ (Function.update ω (n + 1) x) (n + 1) = y then
        D n (Preorder.frestrictLe n ω) x else 0) = E n (Preorder.frestrictLe n (Φ ω)) y) :
    (Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ).map Φ =
      Kernel.trajMeasure (X := fun _ => Y) E₀.toPMF.toMeasure κ' := by
  set μ := Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ with hμ
  set ν := Kernel.trajMeasure (X := fun _ => Y) E₀.toPMF.toMeasure κ' with hν
  have sX : X := Classical.choice (nonempty_of_distr D₀)
  have sY : Y := Classical.choice (nonempty_of_distr E₀)
  have hmΦ := measurable_of_adapted Φ sX hΦ
  -- cylinder masses of the image
  have hcyl : ∀ (ybar : ℕ → Y) (a : ℕ),
      ∫ ω, (if ∀ i ≤ a, Φ ω i = ybar i then (1 : ℝ) else 0) ∂μ =
        E₀ (ybar 0) * ∏ i ∈ range a, E i (Preorder.frestrictLe i ybar) (ybar (i + 1)) := by
    intro ybar a
    induction a with
    | zero =>
      have e : (fun ω => if ∀ i ≤ (0 : ℕ), Φ ω i = ybar i then (1 : ℝ) else 0) =
          fun ω => (fun x => if Φ (fun _ => x) 0 = ybar 0 then (1 : ℝ) else 0) (ω 0) := by
        funext ω
        have h00 : Φ ω 0 = Φ (fun _ => ω 0) 0 :=
          hΦ 0 _ _ fun i hi => by rw [Nat.le_zero.1 hi]
        have : (∀ i ≤ (0 : ℕ), Φ ω i = ybar i) ↔ Φ (fun _ => ω 0) 0 = ybar 0 := by
          constructor
          · intro h; rw [← h00]; exact h 0 le_rfl
          · intro h i hi; rw [Nat.le_zero.1 hi, h00]; exact h
        simp only [this]
      rw [e, hμ, FMS.Traj.integral_comp_zero_trajMeasure D₀.toPMF.toMeasure κ
        (fun x => if Φ (fun _ => x) 0 = ybar 0 then (1 : ℝ) else 0), FMS.Traj.integral_toPMF, ← h0]
      simp
    | succ a ih =>
      let P : (ℕ → X) → Prop := fun ω => Good D₀ D a ω ∧ ∀ i ≤ a, Φ ω i = ybar i
      let Gf : (ℕ → X) → X → ℝ := fun ω x =>
        (if P ω then (1 : ℝ) else 0) *
          (if Φ (Function.update ω (a + 1) x) (a + 1) = ybar (a + 1) then 1 else 0)
      have hP : ∀ ω ω', (∀ i ≤ a, ω i = ω' i) → (P ω ↔ P ω') := fun ω ω' h =>
        and_congr (good_dep D₀ D h) (forall₂_congr fun i hi => by rw [hΦ i ω ω' fun j hj =>
          h j (hj.trans hi)])
      have hupd : ∀ ω ω' x, (∀ i ≤ a, ω i = ω' i) →
          Φ (Function.update ω (a + 1) x) (a + 1) = Φ (Function.update ω' (a + 1) x) (a + 1) :=
        fun ω ω' x h => hΦ _ _ _ fun i hi => by
          rcases Nat.lt_or_ge i (a + 1) with hlt | hge
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h i (by omega)
          · rw [show i = a + 1 by omega, Function.update_self, Function.update_self]
      have hGf : ∀ ω ω' x, (∀ i ≤ a, ω i = ω' i) → Gf ω x = Gf ω' x := fun ω ω' x h => by
        simp only [Gf, hupd ω ω' x h]
        congr 1
        exact if_congr (hP ω ω' h) rfl rfl
      have hae1 : (fun ω => if ∀ i ≤ a + 1, Φ ω i = ybar i then (1 : ℝ) else 0) =ᵐ[μ]
          fun ω => Gf ω (ω (a + 1)) := by
        filter_upwards [ae_good D₀ D κ hκ] with ω hg
        simp only [Gf, P, Function.update_eq_self, hg a, true_and]
        by_cases h1 : ∀ i ≤ a, Φ ω i = ybar i
        · by_cases h2 : Φ ω (a + 1) = ybar (a + 1)
          · rw [if_pos (fun i hi => by
              rcases Nat.lt_or_ge i (a + 1) with h | h
              · exact h1 i (by omega)
              · rw [show i = a + 1 by omega]; exact h2), if_pos h1, if_pos h2, one_mul]
          · rw [if_neg (fun h => h2 (h _ le_rfl)), if_neg h2, mul_zero]
        · rw [if_neg (fun h => h1 fun i hi => h i (by omega)), if_neg h1, zero_mul]
      have hae2 : (fun ω => if ∀ i ≤ a, Φ ω i = ybar i then (1 : ℝ) else 0) =ᵐ[μ]
          fun ω => if P ω then (1 : ℝ) else 0 := by
        filter_upwards [ae_good D₀ D κ hκ] with ω hg
        simp only [P, hg a, true_and]
      have hpt : ∀ ω, ∑ x, D a (Preorder.frestrictLe a ω) x * Gf ω x =
          E a (Preorder.frestrictLe a ybar) (ybar (a + 1)) * (if P ω then (1 : ℝ) else 0) := by
        intro ω
        by_cases hPω : P ω
        · simp only [Gf, if_pos hPω, one_mul, mul_one, mul_ite, mul_zero]
          rw [hstep a ω hPω.1]
          have : Preorder.frestrictLe a (Φ ω) = Preorder.frestrictLe a ybar := by
            funext i; exact hPω.2 i.1 (mem_Iic.1 i.2)
          rw [this]
        · simp [Gf, hPω]
      rw [integral_congr_ae hae1, hμ, integral_dep_succ D₀ D κ hκ a Gf hGf]
      simp_rw [hpt]
      rw [integral_const_mul, ← integral_congr_ae hae2, ih, Finset.prod_range_succ]
      ring
  refine FMS.Sec6.measure_eq_of_frestrictLe fun a =>
    Measure.ext_of_singleton fun (y : (i : Finset.Iic a) → Y) => ?_
  let ybar : ℕ → Y := fun i => if h : i ≤ a then y ⟨i, Finset.mem_Iic.2 h⟩ else sY
  have hmeas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Y) a) :=
    Preorder.measurable_frestrictLe a
  rw [Measure.map_map hmeas hmΦ, Measure.map_apply (hmeas.comp hmΦ) (measurableSet_singleton _),
    Measure.map_apply hmeas (measurableSet_singleton _)]
  have hy : ∀ ω : ℕ → Y, Preorder.frestrictLe a ω = y ↔ ∀ i ≤ a, ω i = ybar i := by
    intro ω
    constructor
    · rintro rfl i hi; simp [ybar, hi, Preorder.frestrictLe]
    · intro h; funext i
      have := h i.1 (Finset.mem_Iic.1 i.2)
      simpa [ybar, Finset.mem_Iic.1 i.2, Preorder.frestrictLe] using this
  have hpre : Preorder.frestrictLe (π := fun _ : ℕ => Y) a ⁻¹' {y} =
      {ω | ∀ i ≤ a, ω i = ybar i} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, hy]; rfl
  have hpre' : (Preorder.frestrictLe (π := fun _ : ℕ => Y) a ∘ Φ) ⁻¹' {y} =
      {ω | ∀ i ≤ a, Φ ω i = ybar i} := by
    ext ω; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, hy]; rfl
  rw [hpre, hpre']
  have hmS : MeasurableSet {ω : ℕ → X | ∀ i ≤ a, Φ ω i = ybar i} := by
    have : {ω : ℕ → X | ∀ i ≤ a, Φ ω i = ybar i} =
        ⋂ i ∈ Finset.range (a + 1), (fun ω : ℕ → X => Φ ω i) ⁻¹' {ybar i} := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (measurable_pi_apply i |>.comp hmΦ) (measurableSet_singleton _)
  have hmT : MeasurableSet {ω : ℕ → Y | ∀ i ≤ a, ω i = ybar i} := by
    have : {ω : ℕ → Y | ∀ i ≤ a, ω i = ybar i} =
        ⋂ i ∈ Finset.range (a + 1), (fun ω : ℕ → Y => ω i) ⁻¹' {ybar i} := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (measurable_pi_apply i) (measurableSet_singleton _)
  have hL : μ.real {ω : ℕ → X | ∀ i ≤ a, Φ ω i = ybar i} =
      E₀ (ybar 0) * ∏ i ∈ range a, E i (Preorder.frestrictLe i ybar) (ybar (i + 1)) := by
    rw [← hcyl ybar a, ← integral_indicator_one hmS]
    congr 1; funext ω; simp [Set.indicator_apply]
  have hR : ν.real {ω : ℕ → Y | ∀ i ≤ a, ω i = ybar i} =
      E₀ (ybar 0) * ∏ i ∈ range a, E i (Preorder.frestrictLe i ybar) (ybar (i + 1)) := by
    rw [← integral_indicator_one hmT]
    exact FMS.Traj.integral_cyl_trajMeasure E₀ E κ' hκ' ybar a
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real _ = ν.real _
  rw [hL, hR]

open Classical in
include hκ in
/-- **Images under node-wise maps.** -/
theorem map_trajMeasure_of_nodewise (E₀ : Distr Y) (E : (n : ℕ) → ((i : Iic n) → Y) → Distr Y)
    (κ' : (n : ℕ) → Kernel ((i : Iic n) → Y) Y) [∀ n, IsMarkovKernel (κ' n)]
    (hκ' : ∀ n z, κ' n z = (E n z).toPMF.toMeasure) (f : X → Y)
    (h0 : ∀ y, ∑ x, (if f x = y then D₀ x else 0) = E₀ y)
    (hstep : ∀ n ω, Good D₀ D n ω → ∀ y,
      ∑ x, (if f x = y then D n (Preorder.frestrictLe n ω) x else 0) =
        E n (fun i => f (ω i)) y) :
    (Kernel.trajMeasure (X := fun _ => X) D₀.toPMF.toMeasure κ).map (fun ω t => f (ω t)) =
      Kernel.trajMeasure (X := fun _ => Y) E₀.toPMF.toMeasure κ' :=
  map_trajMeasure_of_adapted D₀ D κ hκ E₀ E κ' hκ' _ (fun t ω ω' h => by rw [h t le_rfl]) h0
    fun n ω hg y => by
      simp only [Function.update_self]
      exact hstep n ω hg y

end FMS.Sec8.Traj

end
