module

public import FMS.Statements.Sec7.Stationary

/-!
# Claim 7.4: transition and reward perturbation

Paper: Claim 7.4, inside the proof of Lemma 7.3.

For an induced edge `X → Y`, write `w (𝐚,𝐫) = J_σ(𝐦,𝐬;𝐚,𝐦') Δ(v,𝐚)(𝐫,𝐬',v')` and `w'` for the
same with `σ'`. If `profileRdist σ σ' e` is finite with real value `η`, every pair of weights
satisfies `w' ≤ (1+η) w` and `w ≤ (1+η) w'`; summing gives the transition bound. The reward
bound is a finite reweighting inequality (`abs_condMean_sub_le`): reweighting a distribution by
factors in `[L⁻¹, L]` moves its mean of a `C`-bounded function by at most `C (L-1)`.
-/

@[expose] public section

namespace FMS.Sec7

open Finset

/-- `rdist x y ≤ η` gives the two multiplicative bounds. -/
theorem mul_bounds_of_rdist_le {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (h : rdist x y ≤ ENNReal.ofReal η) : y ≤ (1 + η) * x ∧ x ≤ (1 + η) * y := by
  unfold rdist at h
  split_ifs at h with h0 h1
  · have hx0 : x = 0 := le_antisymm (by have := le_max_left x y; linarith) hx
    have hy0 : y = 0 := le_antisymm (by have := le_max_right x y; linarith) hy
    simp [hx0, hy0]
  · simp at h
  · have hmin : 0 < min x y := lt_of_le_of_ne (le_min hx hy) (Ne.symm h0)
    rw [ENNReal.ofReal_le_ofReal_iff hη, sub_le_iff_le_add, div_le_iff₀ hmin] at h
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, max_eq_right hxy] at h
      constructor <;> nlinarith
    · rw [min_eq_right hxy, max_eq_left hxy] at h
      constructor <;> nlinarith

/-- The two multiplicative bounds give `rdist x y ≤ η`. -/
theorem rdist_le_of_mul_bounds {x y η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 ≤ η)
    (h1 : y ≤ (1 + η) * x) (h2 : x ≤ (1 + η) * y) : rdist x y ≤ ENNReal.ofReal η := by
  unfold rdist
  split_ifs with h0 h1'
  · exact zero_le
  · exfalso
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy] at h0
      rw [max_eq_right hxy] at h1'
      subst h0
      exact h1' (le_antisymm (by linarith) hy)
    · rw [min_eq_right hxy] at h0
      rw [max_eq_left hxy] at h1'
      subst h0
      exact h1' (le_antisymm (by linarith) hx)
  · have hmin : 0 < min x y := lt_of_le_of_ne (le_min hx hy) (Ne.symm h0)
    rw [ENNReal.ofReal_le_ofReal_iff hη, sub_le_iff_le_add, div_le_iff₀ hmin]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, max_eq_right hxy]; linarith
    · rw [min_eq_right hxy, max_eq_left hxy]; linarith

/-- **Finite reweighting.** If `w'` is obtained from `w` by factors in `[L⁻¹, L]` (both with
positive total mass; nonnegativity follows) and `|r| ≤ C`, the normalised means of `r` differ by at most `C (L-1)`.
(The sharp bound is `2C(L-1)/(L+1)`.) -/
theorem abs_condMean_sub_le {ι : Type*} [Fintype ι] (w w' r : ι → ℝ) {L C : ℝ}
    (hP : 0 < ∑ i, w i) (hP' : 0 < ∑ i, w' i)
    (hL : 1 ≤ L) (h1 : ∀ i, w' i ≤ L * w i) (h2 : ∀ i, w i ≤ L * w' i)
    (hr : ∀ i, |r i| ≤ C) :
    |(∑ i, w' i * r i) / (∑ i, w' i) - (∑ i, w i * r i) / (∑ i, w i)| ≤ C * (L - 1) := by
  set P := ∑ i, w i with hPdef
  set P' := ∑ i, w' i with hP'def
  set ρ := P' / P with hρ
  have hρP : ρ * P = P' := by rw [hρ]; field_simp
  have hρpos : 0 < ρ := div_pos hP' hP
  have hC : 0 ≤ C := by
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP.ne'
    exact (abs_nonneg _).trans (hr i)
  -- bounds on `ρ`
  have hP'L : P' ≤ L * P := by
    rw [hP'def, hPdef, mul_sum]; exact sum_le_sum fun i _ => h1 i
  have hPL : P ≤ L * P' := by
    rw [hP'def, hPdef, mul_sum]; exact sum_le_sum fun i _ => h2 i
  have hρL : ρ ≤ L := by rw [hρ, div_le_iff₀ hP]; exact hP'L
  have hLρ : 1 ≤ L * ρ := by
    have : P ≤ L * (ρ * P) := by rw [hρP]; exact hPL
    nlinarith
  -- the signed differences `d i = w' i - ρ w i` sum to zero
  set d : ι → ℝ := fun i => w' i - ρ * w i with hd
  have hdsum : ∑ i, d i = 0 := by
    simp only [hd, sum_sub_distrib, ← mul_sum]; rw [← hPdef, ← hP'def, hρP]; ring
  have hmean : (∑ i, w' i * r i) / P' - (∑ i, w i * r i) / P = (∑ i, d i * r i) / P' := by
    have hPne : P ≠ 0 := hP.ne'
    have hP'ne : P' ≠ 0 := hP'.ne'
    simp only [hd, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [← hρP]; field_simp
  -- positive part `X`
  set X := ∑ i, max (d i) 0 with hX
  have hX0 : 0 ≤ X := sum_nonneg fun i _ => le_max_right _ _
  have habs : ∑ i, |d i| = 2 * X := by
    have : ∀ i, |d i| = 2 * max (d i) 0 - d i := by
      intro i; rcases le_total (d i) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, hdsum]; ring
  -- pointwise: `max (d i) 0 * (L² - 1) ≤ (L w' i - w i) (L - ρ)`
  have hpt : ∀ i, max (d i) 0 * (L ^ 2 - 1) ≤ (L * w' i - w i) * (L - ρ) := by
    intro i
    have ha : 0 ≤ L * w' i - w i := by linarith [h2 i]
    have hb : 0 ≤ L - ρ := by linarith
    rcases le_total (d i) 0 with h | h
    · rw [max_eq_right h]; simp only [zero_mul]; exact mul_nonneg ha hb
    · rw [max_eq_left h]
      simp only [hd]
      have : 0 ≤ (ρ * L - 1) * (L * w i - w' i) :=
        mul_nonneg (by linarith) (by linarith [h1 i])
      nlinarith
  have hXsum : X * (L ^ 2 - 1) ≤ (L * P' - P) * (L - ρ) := by
    rw [hX, sum_mul, hP'def, hPdef, mul_sum, ← sum_sub_distrib, sum_mul]
    exact sum_le_sum fun i _ => hpt i
  -- `2 X ≤ (L - 1) P'`
  have hX2 : 2 * X ≤ (L - 1) * P' := by
    rcases eq_or_lt_of_le hL with hL1 | hL1
    · subst hL1
      have hX00 : X = 0 := by
        refine le_antisymm ?_ hX0
        have hρ1 : ρ = 1 := by nlinarith
        rw [hX]
        refine (sum_le_sum fun i _ => ?_).trans (by simp : ∑ _i : ι, (0 : ℝ) ≤ 0)
        have : d i = 0 := by simp only [hd, hρ1]; linarith [h1 i, h2 i]
        simp [this]
      rw [hX00]; nlinarith
    · have key : (L * P' - P) * (L - ρ) ≤ (L - 1) ^ 2 * P' := by
        rw [← hρP]
        have : 0 ≤ L * (ρ - 1) ^ 2 * P := by positivity
        nlinarith
      have h3 : X * (L + 1) ≤ (L - 1) * P' := by
        have : (L - 1) * (X * (L + 1)) ≤ (L - 1) * ((L - 1) * P') := by nlinarith
        exact le_of_mul_le_mul_left this (by linarith)
      nlinarith
  rw [hmean, abs_div, abs_of_pos hP', div_le_iff₀ hP']
  calc |∑ i, d i * r i| ≤ ∑ i, |d i * r i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |d i| * C := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
    _ = 2 * X * C := by rw [← sum_mul, habs]
    _ ≤ C * (L - 1) * P' := by nlinarith

/-- **Claim 7.4**. -/
theorem claim_7_4 : FMS.Statements.claim_7_4_stmt := by
  intro k S A Sig _ _ _ _ _ G C σ σ' e hC hrew X Y X' Y' hP hP'
  set δ := profileRdist σ σ' e with hδ
  by_cases htop : δ = ⊤
  · refine ⟨fun i => ?_, ?_⟩
    · rw [htop, ENNReal.mul_top (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hC))]
      exact le_top
    · rw [htop]; exact le_top
  set η := δ.toReal with hη
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hδη : δ = ENNReal.ofReal η := (ENNReal.ofReal_toReal htop).symm
  -- the weights of the edge, indexed by joint action and reward outcome
  let T : (Fin k → A) × (Fin k → G.rewards) → ℝ := fun o => G.trans X.1 o.1 (o.2, Y.2.2, Y.1)
  let w : (Fin k → A) × (Fin k → G.rewards) → ℝ := fun o =>
    Game.jointProb σ X.2.1 X.2.2 o.1 Y.2.1 * T o
  let w' : (Fin k → A) × (Fin k → G.rewards) → ℝ := fun o =>
    Game.jointProb σ' X'.2.1 X'.2.2 o.1 Y'.2.1 * T o
  let r : Fin k → (Fin k → A) × (Fin k → G.rewards) → ℝ := fun i o => ((o.2 i : ℚ) : ℝ)
  have hT : ∀ o, 0 ≤ T o := fun o => (G.trans _ _).nonneg _
  have hJ : ∀ a, Game.jointProb σ' X'.2.1 X'.2.2 a Y'.2.1 ≤
        (1 + η) * Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ∧
      Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ≤
        (1 + η) * Game.jointProb σ' X'.2.1 X'.2.2 a Y'.2.1 := by
    intro a
    refine mul_bounds_of_rdist_le (Game.jointProb_nonneg _ _ _ _ _)
      (Game.jointProb_nonneg _ _ _ _ _) hη0 ?_
    rw [← hδη, hδ]
    unfold profileRdist
    exact le_iSup_of_le X.2.1 <| le_iSup_of_le X.2.2 <| le_iSup_of_le a <|
      le_iSup_of_le Y.2.1 le_rfl
  have h1 : ∀ o, w' o ≤ (1 + η) * w o := fun o => by
    simp only [w, w', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ o.1).1 (hT o)
  have h2 : ∀ o, w o ≤ (1 + η) * w' o := fun o => by
    simp only [w, w', ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hJ o.1).2 (hT o)
  have hPw : G.inducedProb σ X Y = ∑ o, w o := by
    rw [Fintype.sum_prod_type]; rfl
  have hPw' : G.inducedProb σ' X' Y' = ∑ o, w' o := by
    rw [Fintype.sum_prod_type]; rfl
  have hRw : ∀ i, G.inducedRewardMass σ i X Y = ∑ o, w o * r i o := by
    intro i
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    simp only [w, r, T]; ring
  have hRw' : ∀ i, G.inducedRewardMass σ' i X' Y' = ∑ o, w' o * r i o := by
    intro i
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    simp only [w', r, T]; ring
  refine ⟨fun i => ?_, ?_⟩
  · have hb := abs_condMean_sub_le w w' (r i) (L := 1 + η) (C := (C : ℝ))
      (hPw ▸ hP) (hPw' ▸ hP') (by linarith) h1 h2 (fun o => hrew _ (o.2 i).2)
    change ENNReal.ofReal |G.inducedRewardMass σ i X Y / G.inducedProb σ X Y -
      G.inducedRewardMass σ' i X' Y' / G.inducedProb σ' X' Y'| ≤ _
    rw [hRw, hRw', hPw, hPw', abs_sub_comm, hδη, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  · rw [hδη, hPw, hPw']
    exact rdist_le_of_mul_bounds (le_of_lt (hPw ▸ hP)) (le_of_lt (hPw' ▸ hP')) hη0
      (by rw [mul_sum]; exact sum_le_sum fun o _ => h1 o)
      (by rw [mul_sum]; exact sum_le_sum fun o _ => h2 o)

end FMS.Sec7

end
