module

public import FMS.Sec7.Final
public import FMS.Sec8.PublicNash

/-!
# Public-search evaluator and deterministic deviation certificates

Each initial-mode vector has its own evaluator. A deterministic stationary response in the
public-mode model lifts to a one-mode deviation with exact zero/one coefficients, so the
soundness argument can use it as the oracle certificate.
-/

@[expose] public section

namespace FMS.Sec8.PublicSearchProof

open FMS.ObservedGame FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput
open FMS.Sec7 FMS.Sec8.PublicNash

section Evaluator

variable {k S A Sig R E : ℕ} {b : Fin k → ℕ} {u u' : ℕ} {δ : ℚ}
  {inputs : Modes b → GameInput k S A Sig R E}
  {games : Modes b → Game k (Fin S) (Fin A) (Fin Sig)}

theorem exists_evaluator
    (hv : ∀ m, (inputs m).Valid) (ha : ∀ m, (inputs m).HasANR)
    (hr : ∀ m, (inputs m).Represents (games m))
    (hbin : ∀ m r, ∃ q, (inputs m).reward r = InputNumber.binary q)
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) :
    ∃ eval, PublicSearch.Implements inputs games u u' δ eval := by
  classical
  have hex (m : Modes b) := exists_implements (G := inputs m) (game := games m)
    lemma_7_13 lemma_7_14 (PublicSearch.one k) u u' δ
    (hv m) (ha m) (hr m) (hbin m) hδ hδ₂
  exact ⟨fun m => (hex m).choose, fun m => (hex m).choose_spec⟩

theorem accepts_of_family_regret
    (hv : ∀ m, (inputs m).Valid) (ha : ∀ m, (inputs m).HasANR)
    (hr : ∀ m, (inputs m).Represents (games m))
    (hbin : ∀ m r, ∃ q, (inputs m).reward r = InputNumber.binary q)
    (hδ : 0 < δ) (hδ₂ : δ < 1/2)
    {eval : PublicSearch.Evaluator b A Sig}
    (he : PublicSearch.Implements inputs games u u' δ eval)
    (m : Modes b) {σ : FMProfile k (Fin A) (Fin Sig)}
    (hσ : FMProfile.IsUBitRepresented σ u (PublicSearch.one k))
    (hRegret : ∀ i (m' : Fin (b i)) (τ : FMStrategy (Fin A) (Fin Sig)),
      τ ∈ boundedStrategies 1 →
      (games (Function.update m i m')).payoff (Function.update σ i τ) i ≤
        (games m).payoff σ i + 2 * (δ : ℝ)) :
    PublicSearch.NashAccepts eval δ u u' m σ := by
  refine ⟨hσ, ?_⟩
  rintro ⟨i, m', τ, hτ, hReject⟩
  have hc := approx_evaluator_sound k S A Sig R E (inputs m) (games m) δ
    (max u u') σ i (eval m σ i) (hv m) (ha m) (hr m) (hbin m) hδ hδ₂
    (he m σ i (fun j => Or.inl (hσ j)))
  let m₁ := Function.update m i m'
  have hd := approx_evaluator_sound k S A Sig R E (inputs m₁) (games m₁) δ
    (max u u') (Function.update σ i τ) i (eval m₁ (Function.update σ i τ) i)
    (hv m₁) (ha m₁) (hr m₁) (hbin m₁) hδ hδ₂ (he m₁ _ i (update_mixed hσ i hτ))
  have hGap := hRegret i m' τ hτ.1
  have hReject' : (((7 / 3 : ℚ) * δ : ℚ) : ℝ) <
      ((eval m₁ (Function.update σ i τ) i - eval m σ i : ℚ) : ℝ) := by exact_mod_cast hReject
  push_cast at hReject'
  dsimp only [m₁] at hd hReject'
  linarith [hc.1, hd.2]

/-- Every represented deviation of an accepted profile has regret at most `3δ`. -/
theorem accepted_deviation_bound
    (hv : ∀ m, (inputs m).Valid) (ha : ∀ m, (inputs m).HasANR)
    (hr : ∀ m, (inputs m).Represents (games m))
    (hbin : ∀ m r, ∃ q, (inputs m).reward r = InputNumber.binary q)
    (hδ : 0 < δ) (hδ₂ : δ < 1/2)
    {eval : PublicSearch.Evaluator b A Sig}
    (he : PublicSearch.Implements inputs games u u' δ eval)
    (m : Modes b) {σ : FMProfile k (Fin A) (Fin Sig)}
    (hσ : PublicSearch.NashAccepts eval δ u u' m σ)
    (i : Fin k) (m' : Fin (b i)) {τ : FMStrategy (Fin A) (Fin Sig)}
    (hτ : τ.IsUBitRepresented u' 1) :
    (games (Function.update m i m')).payoff (Function.update σ i τ) i ≤
      (games m).payoff σ i + 3 * (δ : ℝ) := by
  let m₁ := Function.update m i m'
  let ρ := Function.update σ i τ
  have hc := approx_evaluator_sound k S A Sig R E (inputs m) (games m) δ
    (max u u') σ i (eval m σ i) (hv m) (ha m) (hr m) (hbin m) hδ hδ₂
    (he m σ i (fun j => Or.inl (hσ.1 j)))
  have hd := approx_evaluator_sound k S A Sig R E (inputs m₁) (games m₁) δ
    (max u u') ρ i (eval m₁ ρ i) (hv m₁) (ha m₁) (hr m₁) (hbin m₁) hδ hδ₂
    (he m₁ ρ i (update_mixed hσ.1 i hτ))
  have hNo : eval m₁ ρ i - eval m σ i ≤ (7 / 3 : ℚ) * δ :=
    le_of_not_gt fun h => hσ.2 ⟨i, m', τ, hτ, h⟩
  have hNoR : (((eval m₁ ρ i - eval m σ i : ℚ) : ℝ)) ≤
      (((7 / 3 : ℚ) * δ : ℚ) : ℝ) := by exact_mod_cast hNo
  push_cast at hNoR
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ.le
  change (games m₁).payoff ρ i ≤ (games m).payoff σ i + 3 * (δ : ℝ)
  linarith only [hc.2, hd.1, hNoR, hδR]

end Evaluator

private theorem dirac_representation {X : Type*} [Fintype X] [DecidableEq X]
    {u : ℕ} (hu : 2 ≤ u) (x : X) :
    ANR.HasBoundedRepresentation u u (Distr.dirac x) := by
  let v : UFloat u := .positive (2 ^ (u - 1)) (Int.ofNat (u - 1)) le_rfl
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hv : v.toReal = 1 := by
    simp only [v, UFloat.toReal, Nat.cast_pow, Nat.cast_ofNat, zpow_neg]
    exact mul_inv_cancel₀ (by positivity)
  let coeff (y : X) : UFloat u := if y = x then v else .zero
  have hCoeff (y : X) : (coeff y).toReal = if y = x then 1 else 0 := by
    by_cases hy : y = x
    · simp [coeff, hy, hv]
    · simp [coeff, hy, UFloat.toReal]
  have hSum : UFloat.coeffSum coeff = 1 := by simp [UFloat.coeffSum, hCoeff]
  refine ⟨⟨coeff, by rw [hSum]; norm_num, by rw [hSum]; exact UClose.refl_one hu⟩, ?_, ?_⟩
  · ext y
    change (coeff y).toReal / UFloat.coeffSum coeff = _
    simp only [Distr.dirac_apply, hSum, div_one, hCoeff]
  · intro y
    by_cases hy : y = x
    · simp only [coeff, hy, ite_true, v, UFloat.HasExponentBits]
      exact (size_le_self' (u - 1)).trans (Nat.sub_le _ _)
    · simp [coeff, hy, UFloat.HasExponentBits]

theorem lift_dirac_represented {k states signals actions : ℕ} {b : Fin k → ℕ}
    {u : ℕ} (hu : 2 ≤ u) (i : Fin k) [DecidableEq (Fin actions × Fin (b i))]
    (d : (Fin states × (Fin k → Fin signals)) × Modes b → Fin actions × Fin (b i)) :
    (liftStrat i (fun y => Distr.dirac (d y))).IsUBitRepresented u 1 := by
  classical
  refine ⟨liftStrat_mem _ _, ?_, ?_⟩
  · intro _ x
    change ANR.HasBoundedRepresentation u u ((Distr.dirac (d (PublicBridge.decode x))).image (embAct i))
    rw [Distr.image_dirac]
    exact dirac_representation hu _
  · intro _ _ _
    exact dirac_representation hu ()


section MeanPayoff

variable {k states signals actions rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {game : Game k (Fin states) (Fin actions) (Fin signals)} {u u' : ℕ} {δ s : ℚ}

local notation "N" => publicStates k states signals b
local notation "A'" => publicActions actions b
local notation "H" => Game k (Fin N) (Fin A') (Fin N)

/-- An accepted guess is an ordinary public equilibrium at tolerance (3 δ s). -/
theorem mean_payoff_sound
    (hMDP : Hypotheses.FiniteAverageMDP) (hRep : G.Represents game)
    {g gs : Modes b → H}
    (hg : ∀ m, (G.publicInput b m).Represents (g m))
    (hgs : ∀ m, ((G.publicInput b m).mapRewards (· / s)).Represents (gs m))
    (hv : ∀ m, ((G.publicInput b m).mapRewards (· / s)).Valid)
    (ha : ∀ m, ((G.publicInput b m).mapRewards (· / s)).HasANR)
    (hs : 0 < s) (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hu' : 2 ≤ u')
    {eval : PublicSearch.Evaluator b A' N}
    (he : PublicSearch.Implements (fun m => (G.publicInput b m).mapRewards (· / s))
      gs u u' δ eval)
    (m : Modes b) (σ : FMProfile k (Fin A') (Fin N))
    (hσ : PublicSearch.NashAccepts eval δ u u' m σ) :
    game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
      (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
      (3 * (δ : ℝ) * (s : ℝ)) (publicStationary b σ) := by
  classical
  have hOne : σ ∈ boundedProfiles (PublicSearch.one k) := fun j => (hσ.1 j).1
  intro i m' _ π _
  let m₁ := Function.update m i m'
  let P := publicStationary (states := states) (signals := signals) b σ
  let r : (Fin k → game.rewards) → ℝ := fun w => ((w i : ℚ) : ℝ)
  have : Nonempty (Fin actions × Fin (b i)) :=
    Traj.nonempty_of_distr (P i (game.asObserved.start, m))
  obtain ⟨d, hd⟩ := exists_dirac_response hMDP (game.asObserved.withPublicModes b m) P i r
    (game.asObserved.start, m₁)
  apply (hd π).trans
  letI : DecidableEq (Fin actions × Fin (b i)) := Classical.decEq _
  let τ := liftStrat i (fun y => Distr.dirac (d y))
  have hτ : τ.IsUBitRepresented u' 1 := lift_dirac_represented hu' i d
  have hdec : publicStationary b (Function.update σ i τ) i = fun y => Distr.dirac (d y) :=
    publicStationary_update_self σ i _
  have hDev := expected_update_eq hRep hg m hOne i m' hτ.1
  rw [hdec] at hDev
  have hBase := expected_eq hRep hg m hOne i
  have hGap := accepted_deviation_bound hv ha hgs (fun _ _ => ⟨_, rfl⟩)
    hδ hδ₂ he m hσ i m' hτ
  have hDevScaled := payoff_scaled (hg m₁) (hgs m₁) (Function.update σ i τ) i
  have hBaseScaled := payoff_scaled (hg m) (hgs m) σ i
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  change (gs m₁).payoff (Function.update σ i τ) i ≤ (gs m).payoff σ i + 3 * (δ : ℝ) at hGap
  rw [hDevScaled, hBaseScaled] at hGap
  have hUnscaled := mul_le_mul_of_nonneg_right hGap hsR.le
  rw [add_mul, div_mul_cancel₀ _ hsR.ne', div_mul_cancel₀ _ hsR.ne'] at hUnscaled
  calc
    _ = (g m₁).payoff (Function.update σ i τ) i := hDev
    _ ≤ (g m).payoff σ i + (3 * (δ : ℝ)) * (s : ℝ) := hUnscaled
    _ = _ := congrArg (· + (3 * (δ : ℝ)) * (s : ℝ)) hBase.symm

end MeanPayoff


section Budget

variable {k A N : ℕ} {b : Fin k → ℕ}

theorem profile_encoding (u : ℕ) (σ : FMProfile k (Fin A) (Fin N))
    (hσ : FMProfile.IsUBitRepresented σ u (PublicSearch.one k)) :
    ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
      (∑ i, (1 + (b i).size)) + (1 + u + ∑ i, (enc i).bitSize) ≤
        PublicSearch.profileBits b A N u := by
  choose enc hfit using fun i => exists_encoding_fits (hσ i) (le_refl u)
  refine ⟨enc, hfit, ?_⟩
  have h := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ) =>
    ApproxSearch.bitSize_le_strategyBits (enc i) (hσ i).1 (hfit i)
  simp only [Fintype.card_fin] at h
  unfold PublicSearch.profileBits ApproxSearch.profileBits
  omega

theorem deviation_encoding (hk : 1 ≤ k) (u' : ℕ) (τ : FMStrategy (Fin A) (Fin N))
    (hτ : τ.IsUBitRepresented u' 1) :
    ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
      (∑ i, (1 + (b i).size)) + (2 + k.size + u' + enc.bitSize) ≤
        PublicSearch.deviationBits b A N u' := by
  obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
  refine ⟨enc, hfit, ?_⟩
  let i : Fin k := ⟨0, hk⟩
  have h := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
  simp only [Fintype.card_fin] at h
  have h' := Finset.single_le_sum
    (f := fun i => ApproxSearch.strategyBits A N (PublicSearch.one k i) u')
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold PublicSearch.deviationBits ApproxSearch.deviationBits
  change ApproxSearch.strategyBits A N 1 u' ≤ _ at h'
  omega

theorem budget_le {u u' Y : ℕ} (hY : 1 ≤ Y) (hk : k ≤ Y) (hA : A ≤ Y) (hN : N ≤ Y)
    (hu : u ≤ Y) (hu' : u' ≤ Y) (hm : (∑ i, (1 + (b i).size)) ≤ Y) :
    PublicSearch.profileBits b A N u ≤ 21 * Y ^ 6 ∧
    PublicSearch.deviationBits b A N u' ≤ 21 * Y ^ 6 := by
  have hP := strategyBits_sum_le A N (PublicSearch.one k) u Y hA hN (fun _ => hY) hu hk hY
  have hD := strategyBits_sum_le A N (PublicSearch.one k) u' Y hA hN (fun _ => hY) hu' hk hY
  have hks : k.size ≤ k := size_le_self' _
  have hY6 : Y ≤ Y ^ 6 := Nat.le_self_pow (by decide) _
  constructor
  · unfold PublicSearch.profileBits ApproxSearch.profileBits
    omega
  · unfold PublicSearch.deviationBits ApproxSearch.deviationBits
    omega

end Budget

/-- The dimensions charged by the certificate budgets are polynomial in the original input
length, regardless of whether there are any admissible initial public modes. -/
theorem budget_poly {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (ε : InputNumber) {u u' : ℕ} (hu : u ≤ u') :
    let L := G.inputSize b (fun _ : Fin 1 => ε)
    let M := L + u' + 1
    PublicSearch.profileBits b (publicActions actions b) (publicStates k states signals b) u ≤
        21 * M ^ ((2 * k + 2) * 6) ∧
    PublicSearch.deviationBits b (publicActions actions b) (publicStates k states signals b) u' ≤
        21 * M ^ ((2 * k + 2) * 6) := by
  intro L M
  let j := 2 * k + 2
  let Y := M ^ j
  have hM : 1 ≤ M := Nat.succ_pos _
  have hY : 1 ≤ Y := Nat.one_le_pow _ _ hM
  have hMY : M ≤ Y := Nat.le_self_pow (by dsimp only [j]; omega) _
  have hGame : k + states + actions + signals ≤ G.gameSize := by
    unfold GameInput.gameSize
    omega
  have hIn : G.gameSize ≤ L := by
    unfold L GameInput.inputSize
    omega
  have hModes : (∑ i, (1 + (b i).size)) ≤ L := by
    have h : (∑ i, (1 + (b i).size)) ≤ (List.ofFn fun i => 1 + b i).sum := by
      rw [List.sum_ofFn]
      exact Finset.sum_le_sum fun i _ => Nat.add_le_add_left (size_le_self' (b i)) _
    unfold L GameInput.inputSize
    omega
  have hB (i : Fin k) : b i ≤ M := by
    have h := le_boundSum b i
    unfold M L GameInput.inputSize
    omega
  have hBmax : publicModeBound b ≤ M := Finset.sup_le fun i _ => hB i
  have hA : publicActions actions b ≤ Y := by
    refine (Nat.mul_le_mul (show actions ≤ M by omega) hBmax).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right hM (by dsimp only [j]; omega)
  have hProd : (∏ i, b i) ≤ M ^ k := by
    simpa using (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hB i))
  have hSig : (∏ _ : Fin k, signals) ≤ M ^ k := by
    simpa using (Nat.pow_le_pow_left (show signals ≤ M by omega) k)
  have hN : publicStates k states signals b ≤ Y := by
    calc
      _ ≤ M * (M ^ k * M ^ k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hSig hProd)
      _ = M ^ (2 * k + 1) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      _ ≤ Y := Nat.pow_le_pow_right hM (by dsimp only [j]; omega)
  have h := budget_le hY (b := b) (show k ≤ Y by omega) hA hN
    (show u ≤ Y by omega) (show u' ≤ Y by omega) (hModes.trans (by omega))
  simpa only [Y, ← pow_mul, j] using h


end FMS.Sec8.PublicSearchProof

end
