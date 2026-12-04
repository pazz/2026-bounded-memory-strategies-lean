module

public import FMS.Sec7.SmallProbs
public import FMS.Sec7.Solan
public import FMS.Sec7.Floats

/-!
# Lemma 7.5: small candidates

Paper: Lemma 7.5 and its proof.

Proof route, as in the paper. Lemma 7.2 (`lemma_7_2_nash`, `lemma_7_2_achieve`, which
take the BPR hypotheses `QuantifierEliminationBound`, `SamplePointBound`) gives a witness whose
positive probabilities are at least `2^{-2^{u₀}}`. Every probability `q` is rounded down to a
`u`-bit float `a` with `a ≤ q ≤ G a`, `G = 1/(1 - 2^{1-u})` (`exists_float_below`), and the row
is renormalised (`roundDistr`); the rounded probabilities are within the factor `G` of the
original ones (`roundDistr_bounds`), the coefficients form a `u`-bit ANR, and their exponents
lie in `[0, u + 2^{u₀}]`, so they have at most `u` bits once `u ≥ u₀ + 3` (`exponent_room`).
Each factor `σ_act · σ_up` changes by at most `G²`, so `rdist(σ,σ') ≤ G^{2k} - 1 = Γ_u(2k)`
(`profileRdist_le_of_stratClose`). Lemma 7.3 (`lemma_7_3`) then bounds the payoff changes by
`9 N C Γ_u(2k)` (`payoff_close`), for the rounded profile and for every unilateral deviation
from it (the deviation is compared with the same deviation from the unrounded witness). The
estimate `Γ_u(2k) ≤ 16k 2^{-u}` gives `4NΓ_u(2k) < 1` and `18NCΓ_u(2k) ≤ ε` once
`2^u ≥ 512 (k+1)(N+1) C 2^n` (`rounding_error_bounds`), with `n` the input length, `C = 2^n`
(binary reward literals, `abs_value_le_two_pow`) and `ε ≥ 2^{-n}` (binary `ε`,
`one_le_value_mul_two_pow`). As `k`, `|S|`, `|𝕊|` and every `𝐛[j]` are at most `n`, this holds
for `u ≥ 9 + (2k+4) n` (`big_bound`). The threshold is `u_* = (c₀ + 2k + 16)(n+1)^{e₀+1}` for
Lemma 7.2's constants `c₀, e₀` (`threshold_bounds`). In the achieving case only player 1's
strategy is rounded.

Deviation from the paper's write-up: the paper keeps the zero coordinates zero and rounds the
positive ones; here every coordinate is rounded down by the same choice, which keeps zeros zero
automatically (a float below `0` is `0`).
-/

@[expose] public section

namespace FMS.Sec7

open FMS FMS.FOR.ExFOR Finset

/-! ### Rounding distributions and strategies -/

section Round

variable {X : Type*} [Fintype X]

/-- A float at or below `x` within the factor `G u` (for `2 ≤ u` and `0 ≤ x`; zero
otherwise). -/
noncomputable def roundCoeff (u : ℕ) (x : ℝ) : UFloat u :=
  if h : 2 ≤ u ∧ 0 ≤ x then Classical.choose (exists_float_below h.1 h.2) else .zero

theorem roundCoeff_spec {u : ℕ} (hu : 2 ≤ u) {x : ℝ} (hx : 0 ≤ x) :
    (roundCoeff u x).toReal ≤ x ∧ x ≤ G u * (roundCoeff u x).toReal := by
  rw [roundCoeff, dite_eq_left_of_eq_true (eq_true ⟨hu, hx⟩)]
  exact Classical.choose_spec (exists_float_below hu hx)

/-- The rounded coefficients of a distribution. -/
noncomputable def roundCoeffs (u : ℕ) (q : Distr X) (i : X) : UFloat u := roundCoeff u (q i)

theorem coeffSum_roundCoeffs {u : ℕ} (hu : 2 ≤ u) (q : Distr X) :
    UFloat.coeffSum (roundCoeffs u q) ≤ 1 ∧ 1 ≤ G u * UFloat.coeffSum (roundCoeffs u q) := by
  constructor
  · rw [← q.sum_eq_one]
    exact sum_le_sum fun i _ => (roundCoeff_spec hu (q.nonneg i)).1
  · rw [← q.sum_eq_one, UFloat.coeffSum, mul_sum]
    exact sum_le_sum fun i _ => (roundCoeff_spec hu (q.nonneg i)).2

theorem coeffSum_roundCoeffs_pos {u : ℕ} (hu : 2 ≤ u) (q : Distr X) :
    0 < UFloat.coeffSum (roundCoeffs u q) := by
  have h := (coeffSum_roundCoeffs hu q).2
  have hG := G_pos hu
  by_contra h0
  have := not_lt.1 h0
  nlinarith

/-- The distribution `q` rounded down coordinatewise to `u`-bit floats and renormalised (the
rounding of the proof of Lemma 7.5). -/
noncomputable def roundDistr (u : ℕ) (q : Distr X) : Distr X :=
  if h : 0 < UFloat.coeffSum (roundCoeffs u q) then
    { prob := fun i => (roundCoeffs u q i).toReal / UFloat.coeffSum (roundCoeffs u q)
      nonneg := fun i => div_nonneg (UFloat.toReal_nonneg _) h.le
      sum_eq_one := by rw [← Finset.sum_div]; exact div_self h.ne' }
  else q

theorem roundDistr_apply {u : ℕ} (hu : 2 ≤ u) (q : Distr X) (i : X) :
    roundDistr u q i = (roundCoeffs u q i).toReal / UFloat.coeffSum (roundCoeffs u q) := by
  rw [roundDistr, dite_eq_left_of_eq_true (eq_true (coeffSum_roundCoeffs_pos hu q))]

/-- Rounding moves every probability by at most the factor `G u`. -/
theorem roundDistr_bounds {u : ℕ} (hu : 2 ≤ u) (q : Distr X) (i : X) :
    q i ≤ G u * roundDistr u q i ∧ roundDistr u q i ≤ G u * q i := by
  rw [roundDistr_apply hu]
  obtain ⟨hS1, hS2⟩ := coeffSum_roundCoeffs hu q
  have hS := coeffSum_roundCoeffs_pos hu q
  obtain ⟨ha1, ha2⟩ := roundCoeff_spec hu (q.nonneg i)
  change (roundCoeffs u q i).toReal ≤ q i at ha1
  change q i ≤ G u * (roundCoeffs u q i).toReal at ha2
  set a := (roundCoeffs u q i).toReal
  set S := UFloat.coeffSum (roundCoeffs u q)
  have ha := (roundCoeffs u q i).toReal_nonneg
  have hG := G_pos hu
  constructor
  · calc q i ≤ G u * a := ha2
      _ ≤ G u * (a / S) := by
          gcongr
          rw [le_div_iff₀ hS]; nlinarith
  · calc a / S ≤ G u * a := by rw [div_le_iff₀ hS]; nlinarith
      _ ≤ G u * q i := by gcongr

/-- A positive float in `[2^{-K}, 1]` has an exponent below `u + K`. -/
theorem hasExponentBits_of_bounds {u bits K : ℕ} (a : UFloat u)
    (h1 : ((2 : ℝ) ^ K)⁻¹ ≤ a.toReal) (h2 : a.toReal ≤ 1) (hK : u + K ≤ 2 ^ bits) :
    a.HasExponentBits bits := by
  cases a with
  | zero => trivial
  | positive m i hl hu' =>
    simp only [UFloat.HasExponentBits]
    simp only [UFloat.toReal] at h1 h2
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ 2 ^ (u - 1) := Nat.one_le_two_pow
      exact_mod_cast this.trans hl
    have hm2 : (m : ℝ) < 2 ^ u := by exact_mod_cast hu'
    have hi0 : 0 ≤ i := by
      by_contra hneg
      have hneg := not_le.1 hneg
      have : (1 : ℝ) < 2 ^ (-i) := one_lt_zpow₀ (by norm_num) (by omega)
      nlinarith
    have hiK : i < u + K := by
      have h3 : ((2 : ℝ) ^ K)⁻¹ < 2 ^ u * 2 ^ (-i) :=
        lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hm2 (by positivity))
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero] at h3
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
      omega
    apply Nat.size_le.2
    have : i.natAbs < u + K := by omega
    exact lt_of_lt_of_le this hK

/-- The rounded distribution is a `u`-bit ANR with `u`-bit exponents if every positive
probability of `q` is at least `2^{-K}` and `u + K + 1 ≤ 2^u`. -/
theorem roundDistr_hasBoundedRepresentation {u K : ℕ} (hu : 2 ≤ u) (hK : u + (K + 1) ≤ 2 ^ u)
    (q : Distr X) (hq : ∀ i, 0 < q i → ((2 : ℝ) ^ K)⁻¹ ≤ q i) :
    ANR.HasBoundedRepresentation u u (roundDistr u q) := by
  obtain ⟨hS1, hS2⟩ := coeffSum_roundCoeffs hu q
  have hS := coeffSum_roundCoeffs_pos hu q
  have hG1 := one_le_G hu
  have hcard : 1 ≤ Fintype.card X := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
    · have := q.sum_eq_one
      rw [Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h)] at this
      simp at this
    · exact h
  have hGc : G u ≤ G u ^ Fintype.card X := by simpa using G_pow_mono hu hcard
  let row : ANR u X :=
    { coeff := roundCoeffs u q
      sum_pos := hS
      sum_close := uclose_iff.2 ⟨hu, hS.le, zero_le_one,
        by nlinarith [one_le_G_pow hu (Fintype.card X)], by nlinarith⟩ }
  refine ⟨row, ?_, fun i => ?_⟩
  · ext i
    rw [roundDistr_apply hu]
    rfl
  · obtain ⟨ha1, ha2⟩ := roundCoeff_spec hu (q.nonneg i)
    change (roundCoeffs u q i).toReal ≤ q i at ha1
    change q i ≤ G u * (roundCoeffs u q i).toReal at ha2
    change (roundCoeffs u q i).HasExponentBits u
    rcases (q.nonneg i).eq_or_lt with h0 | hpos
    · have : (roundCoeffs u q i).toReal = 0 :=
        le_antisymm (h0 ▸ ha1) (UFloat.toReal_nonneg _)
      cases hc : roundCoeffs u q i with
      | zero => trivial
      | positive m e hl hu' =>
        rw [hc] at this
        simp only [UFloat.toReal] at this
        have : (0 : ℝ) < m * 2 ^ (-e) := by
          have : 1 ≤ 2 ^ (u - 1) := Nat.one_le_two_pow
          have : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le this hl
          positivity
        linarith
    · refine hasExponentBits_of_bounds (K := K + 1) _ ?_ (ha1.trans (q.le_one i)) hK
      have hG2 : G u ≤ 2 := by
        have h1 := two_zpow_le_half hu
        have h0 := two_zpow_pos u
        rw [G, div_le_iff₀ (by linarith)]
        linarith
      have := hq i hpos
      rw [pow_succ, mul_inv]
      have ha := (roundCoeffs u q i).toReal_nonneg
      nlinarith

end Round


section Strategies

variable {A Sig : Type} [Fintype A]

/-- The strategy `τ` with every action and memory-update distribution rounded
(`roundDistr`), on the same memory modes. -/
noncomputable def roundStrat (u : ℕ) (τ : FMStrategy A Sig) : FMStrategy A Sig where
  Mem := τ.Mem
  m₀ := τ.m₀
  act m s := roundDistr u (τ.act m s)
  up m s a := roundDistr u (τ.up m s a)

theorem roundStrat_mem {u b : ℕ} {τ : FMStrategy A Sig} (h : τ ∈ boundedStrategies b) :
    roundStrat u τ ∈ boundedStrategies b := h

theorem roundStrat_mem_iff {u b : ℕ} {τ : FMStrategy A Sig} :
    roundStrat u τ ∈ boundedStrategies b ↔ τ ∈ boundedStrategies b := Iff.rfl

/-- The rounded strategy is `u`-bit represented if every positive probability of `τ` is at
least `2^{-K}` and `u + K + 1 ≤ 2^u`. -/
theorem roundStrat_isUBitRepresented {u K b : ℕ} (hu : 2 ≤ u) (hK : u + (K + 1) ≤ 2 ^ u)
    {τ : FMStrategy A Sig} (hτ : τ ∈ boundedStrategies b)
    (hp : Statements.positiveProbsAtLeast τ ((2 : ℝ) ^ K)⁻¹) :
    (roundStrat u τ).IsUBitRepresented u b :=
  ⟨hτ, fun m s => roundDistr_hasBoundedRepresentation hu hK _ (fun a h => hp.1 m s a h),
    fun m s a => roundDistr_hasBoundedRepresentation hu hK _ (fun m' h => hp.2 m s a m' h)⟩

/-- The per-player factors `σ_act · σ_up` of `τ` and `τ'` are within the factor `K` of each
other, on memory modes matched by `e`. -/
def StratClose (τ τ' : FMStrategy A Sig) (e : τ.Mem ≃ τ'.Mem) (K : ℝ) : Prop :=
  ∀ m s a m', τ'.act (e m) s a * τ'.up (e m) s a (e m') ≤ K * (τ.act m s a * τ.up m s a m') ∧
    τ.act m s a * τ.up m s a m' ≤ K * (τ'.act (e m) s a * τ'.up (e m) s a (e m'))

theorem stratClose_refl {K : ℝ} (hK : 1 ≤ K) (τ : FMStrategy A Sig) :
    StratClose τ τ (Equiv.refl _) K := by
  intro m s a m'
  have : 0 ≤ τ.act m s a * τ.up m s a m' :=
    mul_nonneg ((τ.act m s).nonneg a) ((τ.up m s a).nonneg m')
  simp only [Equiv.refl_apply]
  constructor <;> nlinarith

theorem stratClose_round {u : ℕ} (hu : 2 ≤ u) (τ : FMStrategy A Sig) :
    StratClose τ (roundStrat u τ) (Equiv.refl _) (G u ^ 2) := by
  intro m s a m'
  change roundDistr u (τ.act m s) a * roundDistr u (τ.up m s a) m' ≤ _ ∧
    _ ≤ _ * (roundDistr u (τ.act m s) a * roundDistr u (τ.up m s a) m')
  obtain ⟨h1, h2⟩ := roundDistr_bounds hu (τ.act m s) a
  obtain ⟨h3, h4⟩ := roundDistr_bounds hu (τ.up m s a) m'
  have hG := G_pos hu
  have x0 := (τ.act m s).nonneg a
  have y0 := (τ.up m s a).nonneg m'
  have x0' := (roundDistr u (τ.act m s)).nonneg a
  have y0' := (roundDistr u (τ.up m s a)).nonneg m'
  constructor
  · calc _ ≤ (G u * τ.act m s a) * (G u * τ.up m s a m') := mul_le_mul h2 h4 y0' (by positivity)
      _ = _ := by ring
  · calc _ ≤ (G u * roundDistr u (τ.act m s) a) * (G u * roundDistr u (τ.up m s a) m') :=
          mul_le_mul h1 h3 y0 (by positivity)
      _ = _ := by ring

/-- One strategy is the other or its rounding: a memory correspondence fixing the initial
mode, with factor bound `G u ^ 2`. -/
theorem exists_stratClose {u : ℕ} (hu : 2 ≤ u) (t t' : FMStrategy A Sig)
    (h : t' = t ∨ t' = roundStrat u t) :
    ∃ e : t.Mem ≃ t'.Mem, e t.m₀ = t'.m₀ ∧ StratClose t t' e (G u ^ 2) := by
  rcases h with rfl | rfl
  · exact ⟨Equiv.refl _, rfl, stratClose_refl (one_le_G_pow hu 2) _⟩
  · exact ⟨Equiv.refl _, rfl, stratClose_round hu _⟩

variable {k : ℕ}

/-- Factor bounds per player give a bound on `rdist(σ,σ')`. -/
theorem profileRdist_le_of_stratClose (σ σ' : FMProfile k A Sig)
    (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem) {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ j, StratClose (σ j) (σ' j) (e j) K) :
    profileRdist σ σ' e ≤ ENNReal.ofReal (K ^ k - 1) := by
  unfold profileRdist
  refine iSup_le fun m => iSup_le fun s => iSup_le fun a => iSup_le fun m' => ?_
  have hKk : 1 ≤ K ^ k := one_le_pow₀ hK
  have hη : 0 ≤ K ^ k - 1 := by linarith
  have hbound : ∀ (τ : FMProfile k A Sig) (τ' : FMProfile k A Sig)
      (mm : ∀ j, (τ j).Mem) (mm' : ∀ j, (τ j).Mem) (nn : ∀ j, (τ' j).Mem) (nn' : ∀ j, (τ' j).Mem),
      (∀ j, (τ' j).act (nn j) (s j) (a j) * (τ' j).up (nn j) (s j) (a j) (nn' j) ≤
        K * ((τ j).act (mm j) (s j) (a j) * (τ j).up (mm j) (s j) (a j) (mm' j))) →
      Game.jointProb τ' nn s a nn' ≤ K ^ k * Game.jointProb τ mm s a mm' := by
    intro τ τ' mm mm' nn nn' hj
    unfold Game.jointProb
    calc ∏ j, (τ' j).act (nn j) (s j) (a j) * (τ' j).up (nn j) (s j) (a j) (nn' j)
        ≤ ∏ j, K * ((τ j).act (mm j) (s j) (a j) * (τ j).up (mm j) (s j) (a j) (mm' j)) :=
          Finset.prod_le_prod₀ (fun j _ => mul_nonneg ((τ' j).act _ _ |>.nonneg _)
            ((τ' j).up _ _ _ |>.nonneg _)) (fun j _ => hj j)
      _ = K ^ k * ∏ j, (τ j).act (mm j) (s j) (a j) * (τ j).up (mm j) (s j) (a j) (mm' j) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine rdist_le_of_mul_bounds (Game.jointProb_nonneg _ _ _ _ _)
    (Game.jointProb_nonneg _ _ _ _ _) hη ?_ ?_
  · rw [add_sub_cancel]
    exact hbound σ σ' m m' _ _ fun j => (h j (m j) (s j) (a j) (m' j)).1
  · rw [add_sub_cancel]
    exact hbound σ' σ _ _ m m' fun j => (h j (m j) (s j) (a j) (m' j)).2

end Strategies

/-! ### The numerical thresholds -/

section Numbers

/-- With `2^u ≥ 512 (k+1)(N+1) C 2^n` and `ε 2^n ≥ 1`, the profile distance bound
`D = G u ^ (2k) - 1` satisfies the premise `4ND < 1` of Lemma 7.3 and `18 N D C ≤ ε`. The paper's
estimate `Γ_u(t) ≤ 8 t 2^{-u}`, with `t = 2k`. -/
theorem rounding_error_bounds {k N C n u : ℕ} {ε : ℝ} (hε : 1 ≤ ε * 2 ^ n) (hu : 2 ≤ u)
    (hbig : 512 * (k + 1) * (N + 1) * C * 2 ^ n ≤ 2 ^ u) (hC : 1 ≤ C) :
    4 * (N : ℝ) * (G u ^ (2 * k) - 1) < 1 ∧ 18 * (N : ℝ) * (G u ^ (2 * k) - 1) * C ≤ ε := by
  set T : ℝ := 2 ^ u with hTdef
  have hTpos : 0 < T := by positivity
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  set P : ℝ := ((k : ℝ) + 1) * ((N : ℝ) + 1) with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hTPC : 512 * P * C * 2 ^ n ≤ T := by
    have : ((512 * (k + 1) * (N + 1) * C * 2 ^ n : ℕ) : ℝ) ≤ T := by
      rw [hTdef]; exact_mod_cast hbig
    push_cast at this
    rw [hP]; linarith
  have hCn : 1 ≤ (C : ℝ) * 2 ^ n := by nlinarith
  have hTP : 512 * P ≤ T := by
    calc 512 * P = 512 * P * 1 := by ring
      _ ≤ 512 * P * ((C : ℝ) * 2 ^ n) := by gcongr
      _ = 512 * P * C * 2 ^ n := by ring
      _ ≤ T := hTPC
  have hkP : (k : ℝ) ≤ P := by
    rw [hP]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hNkP : (N : ℝ) * k ≤ P := by
    rw [hP]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set h : ℝ := (2 : ℝ) ^ (1 - (u : ℤ)) with hhdef
  have hh : h * T = 2 := by
    rw [hhdef, hTdef, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    norm_num
  have hh0 : 0 ≤ h := (two_zpow_pos u).le
  have hh2 : h ≤ 1 / 2 := two_zpow_le_half hu
  have hG : G u ≤ 1 + 2 * h := by
    rw [G, div_le_iff₀ (by linarith)]
    nlinarith
  have hk : ((2 * k : ℕ) : ℝ) * (2 * h) ≤ 1 / 2 := by
    push_cast
    have : 2 * (k : ℝ) * (2 * h) * T = 8 * k := by
      calc 2 * (k : ℝ) * (2 * h) * T = 4 * k * (h * T) := by ring
        _ = 8 * k := by rw [hh]; ring
    have h8 : 8 * (k : ℝ) ≤ 1 / 2 * T := by linarith
    nlinarith
  have hpow : G u ^ (2 * k) ≤ 1 + 2 * ((2 * k : ℕ) : ℝ) * (2 * h) :=
    (pow_le_pow_left₀ (G_pos hu).le hG _).trans (one_add_pow_le (by positivity) _ hk)
  set D := G u ^ (2 * k) - 1 with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith [one_le_G_pow hu (2 * k)]
  have hDT : D * T ≤ 16 * k := by
    have : D ≤ 8 * k * h := by push_cast at hpow; rw [hD]; linarith
    calc D * T ≤ 8 * k * h * T := by gcongr
      _ = 8 * k * (h * T) := by ring
      _ = 16 * k := by rw [hh]; ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  constructor
  · have h1 : 4 * N * D * T ≤ T / 8 := by
      calc 4 * N * D * T = 4 * N * (D * T) := by ring
        _ ≤ 4 * N * (16 * k) := by gcongr
        _ = 64 * (N * k) := by ring
        _ ≤ 64 * P := by gcongr
        _ ≤ T / 8 := by linarith
    have h2 : 4 * N * D ≤ 1 / 8 := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    linarith
  · have h1 : 18 * N * D * C * T * 2 ^ n ≤ 288 / 512 * T := by
      calc 18 * N * D * C * T * 2 ^ n = 18 * N * (D * T) * C * 2 ^ n := by ring
        _ ≤ 18 * N * (16 * k) * C * 2 ^ n := by gcongr
        _ = 288 * (N * k) * C * 2 ^ n := by ring
        _ ≤ 288 * P * C * 2 ^ n := by gcongr
        _ ≤ 288 / 512 * T := by linarith
    have h2 : 18 * N * D * C * 2 ^ n ≤ 288 / 512 := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    have h2n' : (0 : ℝ) < 2 ^ n := by positivity
    by_contra hc
    have hc := not_le.1 hc
    nlinarith

/-- The threshold `c (n+1)^e` with `c = c₀ + 2k + 16`, `e = e₀ + 1` dominates `u₀ + 3` and
`9 + (2k+4) n`. -/
theorem threshold_bounds {c₀ e₀ k n u : ℕ} (hu : (c₀ + 2 * k + 16) * (n + 1) ^ (e₀ + 1) ≤ u) :
    c₀ * (n + 1) ^ e₀ + 3 ≤ u ∧ 9 + (2 * k + 4) * n ≤ u := by
  have ha : 1 ≤ (n + 1) ^ e₀ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  rw [pow_succ] at hu
  set a := (n + 1) ^ e₀
  have h1 : c₀ * a ≤ c₀ * (a * (n + 1)) :=
    Nat.mul_le_mul_left c₀ (Nat.le_mul_of_pos_right a (by omega))
  have h2 : (2 * k + 16) * (n + 1) ≤ (2 * k + 16) * (a * (n + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)
  have h3 : (c₀ + 2 * k + 16) * (a * (n + 1)) =
      c₀ * (a * (n + 1)) + (2 * k + 16) * (a * (n + 1)) := by ring
  constructor <;> nlinarith

/-- Room for the exponents: `u₀ + 3 ≤ u` gives `u + (2^{u₀} + 1) ≤ 2^u`. -/
theorem exponent_room {u₀ u : ℕ} (h : u₀ + 3 ≤ u) : u + (2 ^ u₀ + 1) ≤ 2 ^ u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h1 : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
  have h2 : 4 * 2 ^ u₀ ≤ 2 ^ v := by
    calc 4 * 2 ^ u₀ = 2 ^ (u₀ + 2) := by ring
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ u₀ := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-- The bound `512 (k+1)(N+1) 2^n 2^n ≤ 2^{9 + (2k+4)n}` when `k`, the state and signal counts
and the memory bounds are at most `n`. -/
theorem big_bound {k n states signals : ℕ} (b : Fin k → ℕ) (hk : k ≤ n) (hs : states ≤ n)
    (hsig : signals ≤ n) (hb : ∀ j, b j ≤ n) :
    512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ n * 2 ^ n ≤
      2 ^ (9 + (2 * k + 4) * n) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hk1 : k + 1 ≤ 2 ^ n := by omega
  have hprod : ∏ j, b j ≤ n ^ k := by
    calc ∏ j, b j ≤ ∏ _j : Fin k, n := Finset.prod_le_prod fun j _ => hb j
      _ = n ^ k := by rw [prod_const, card_univ, Fintype.card_fin]
  have hN : states * signals ^ k * ∏ j, b j ≤ n ^ (2 * k + 1) := by
    calc states * signals ^ k * ∏ j, b j ≤ n * n ^ k * n ^ k := by gcongr
      _ = n ^ (2 * k + 1) := by ring
  have hN1 : states * signals ^ k * ∏ j, b j + 1 ≤ 2 ^ (n * (2 * k + 1)) := by
    have : n ^ (2 * k + 1) < (2 ^ n) ^ (2 * k + 1) := Nat.pow_lt_pow_left hn (by omega)
    rw [← pow_mul] at this
    omega
  calc 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ n * 2 ^ n
      ≤ 2 ^ 9 * 2 ^ n * 2 ^ (n * (2 * k + 1)) * 2 ^ n * 2 ^ n := by gcongr; norm_num
    _ = 2 ^ (9 + (2 * k + 4) * n) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf

end Numbers

/-! ### Bounds from the input length -/

section Input

variable {k states actions signals rewards entries : ℕ}

theorem inputSize_bounds (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) {extra : ℕ} (numbers : Fin extra → InputNumber) :
    k ≤ G.inputSize b numbers ∧ states ≤ G.inputSize b numbers ∧
      signals ≤ G.inputSize b numbers ∧ (∀ j, b j ≤ G.inputSize b numbers) ∧
      (∀ r, (G.reward r).bitSize ≤ G.inputSize b numbers) ∧
      (∀ i, (numbers i).bitSize ≤ G.inputSize b numbers) := by
  have hr : ∀ r, (G.reward r).bitSize ≤ (List.ofFn fun r => (G.reward r).bitSize).sum := by
    intro r
    rw [List.sum_ofFn]
    exact Finset.single_le_sum (f := fun r => (G.reward r).bitSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  have hb : ∀ j, 1 + b j ≤ (List.ofFn fun i => 1 + b i).sum := by
    intro j
    rw [List.sum_ofFn]
    exact Finset.single_le_sum (f := fun i => 1 + b i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hnum : ∀ i, (numbers i).bitSize ≤ (List.ofFn fun i => (numbers i).bitSize).sum := by
    intro i
    rw [List.sum_ofFn]
    exact Finset.single_le_sum (f := fun i => (numbers i).bitSize) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  unfold GameInput.inputSize GameInput.gameSize
  refine ⟨by omega, by omega, by omega, fun j => by have := hb j; omega,
    fun r => by have := hr r; omega, fun i => by have := hnum i; omega⟩

/-- A binary literal has absolute value at most `2^{bitSize}`. -/
theorem abs_value_le_two_pow (x : InputNumber) (hx : ∃ q, x = .binary q) :
    |(x.value : ℝ)| ≤ 2 ^ x.bitSize := by
  obtain ⟨q, rfl⟩ := hx
  simp only [InputNumber.value, InputNumber.bitSize]
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have h1 : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den), Nat.cast_natAbs,
      Int.cast_abs]
    exact div_le_self (abs_nonneg _) hden
  have h2 : q.num.natAbs < 2 ^ (2 + q.num.natAbs.size + q.den.size) :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := h1
    _ ≤ 2 ^ (2 + q.num.natAbs.size + q.den.size) := by exact_mod_cast h2.le

/-- A positive binary literal is at least `2^{-bitSize}`. -/
theorem one_le_value_mul_two_pow (x : InputNumber) (hx : ∃ q, x = .binary q)
    (hpos : 0 < x.value) : 1 ≤ (x.value : ℝ) * 2 ^ x.bitSize := by
  obtain ⟨q, rfl⟩ := hx
  simp only [InputNumber.value, InputNumber.bitSize] at hpos ⊢
  have hnum : (1 : ℝ) ≤ q.num := by exact_mod_cast Rat.num_pos.2 hpos
  have hmul : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hden : (q.den : ℝ) ≤ 2 ^ (2 + q.num.natAbs.size + q.den.size) := by
    have : q.den < 2 ^ (2 + q.num.natAbs.size + q.den.size) :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast this.le
  have hq : (0 : ℝ) ≤ q := by exact_mod_cast hpos.le
  calc (1 : ℝ) ≤ q * q.den := by rw [hmul]; exact hnum
    _ ≤ q * 2 ^ (2 + q.num.natAbs.size + q.den.size) := by gcongr

end Input

/-! ### Payoffs of profiles that differ by rounding -/

section Payoff

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig]

/-- **Lemma 7.3 applied to rounding.** If every strategy of `ρ'` is that of `ρ` or its
rounding, and `4 N D < 1` for `D = G u ^ (2k) - 1`, then the payoffs differ by at most
`9 N D C`. -/
theorem payoff_close {u : ℕ} (hu : 2 ≤ u) (Gm : Game k S A Sig) (C : ℕ) (hC : 1 ≤ C)
    (hrew : ∀ q ∈ Gm.rewards, |(q : ℝ)| ≤ C) (b : Fin k → ℕ) (ρ ρ' : FMProfile k A Sig)
    (hρ : ρ ∈ boundedProfiles b) (hρ' : ρ' ∈ boundedProfiles b)
    (h : ∀ j, ρ' j = ρ j ∨ ρ' j = roundStrat u (ρ j))
    (hsmall : 4 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
      (G u ^ (2 * k) - 1) < 1) (i : Fin k) :
    |Gm.payoff ρ' i - Gm.payoff ρ i| ≤
      9 * ((Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j : ℕ) : ℝ) *
        (G u ^ (2 * k) - 1) * C := by
  choose e he hcl using fun j => exists_stratClose hu (ρ j) (ρ' j) (h j)
  set N := Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j with hN
  set D := G u ^ (2 * k) - 1 with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith [one_le_G_pow hu (2 * k)]
  have hd : profileRdist ρ ρ' e ≤ ENNReal.ofReal D := by
    have := profileRdist_le_of_stratClose ρ ρ' e (one_le_G_pow hu 2) hcl
    rwa [← pow_mul] at this
  have hlt : profileRdist ρ ρ' e < ((4 * N : ℕ) : ENNReal)⁻¹ := by
    refine lt_of_le_of_lt hd ?_
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · rw [hN0]; simp
    · have h4N : (0 : ℝ) < ((4 * N : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h4N,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h4N), inv_eq_one_div, lt_div_iff₀ h4N]
      push_cast
      linarith
  have h73 := lemma_7_3 k S A Sig Gm C b ρ ρ' e hC hrew hρ hρ' he hlt i
  have hγ : (profileRdist ρ ρ' e).toReal ≤ D := ENNReal.toReal_le_of_le_ofReal hD0 hd
  have hγ' : 9 * (N : ℝ) * (profileRdist ρ ρ' e).toReal * C ≤ 9 * (N : ℝ) * D * C := by
    gcongr
  rw [abs_le]
  constructor <;> linarith [h73.1, h73.2]

end Payoff

/-! ### Lemma 7.5 -/

/-- **Lemma 7.5**, `ε`-Nash case. -/
theorem lemma_7_5_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_5_nash_stmt := by
  intro k
  obtain ⟨c₀, e₀, h72⟩ := lemma_7_2_nash hQE hS k
  refine ⟨c₀ + 2 * k + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b ε hv hRep hrewbin hεbin hε u hu
    ⟨σ₀, hσ₀⟩
  obtain ⟨σ, hσ, hp⟩ := h72 states actions signals rewards entries G game b ε hv hRep hε.le
    ⟨σ₀, hσ₀⟩
  set n := G.inputSize b ![ε] with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, hr, hnum⟩ := inputSize_bounds G b ![ε]
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hrew : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ C := by
    intro q hq
    obtain ⟨r, rfl⟩ := (hRep.2.2.1 q).1 hq
    calc |((G.reward r).value : ℝ)| ≤ 2 ^ (G.reward r).bitSize :=
          abs_value_le_two_pow _ (hrewbin r)
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (hr r)
      _ = C := by rw [hCdef]; push_cast; rfl
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 0
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  set σ' : FMProfile k (Fin actions) (Fin signals) := fun j => roundStrat u (σ j) with hσ'
  refine ⟨σ', fun j => roundStrat_isUBitRepresented hu2 hK (hσ.1 j) (hp j), ?_⟩
  refine ⟨fun j => roundStrat_mem (hσ.1 j), ?_⟩
  intro σ'' hσ'' j hagree
  have hρ : Function.update σ j (σ'' j) ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = j
    · subst hl; rw [Function.update_self]; exact hσ'' l
    · rw [Function.update_of_ne hl]; exact hσ.1 l
  have h1 := hσ.2 _ hρ j (fun l hl => Function.update_of_ne hl _ _)
  have h2 := payoff_close hu2 game C hC hrew b _ σ'' hρ hσ'' (fun l => by
    by_cases hl : l = j
    · left; subst hl; rw [Function.update_self]
    · right; rw [Function.update_of_ne hl, hagree l hl]) hsmall j
  have h3 := payoff_close hu2 game C hC hrew b σ σ' hσ.1 (fun l => roundStrat_mem (hσ.1 l))
    (fun l => Or.inr rfl) hsmall j
  rw [abs_le] at h2 h3
  linarith [h2.2, h3.1]

/-- **Lemma 7.5**, `ε`-achieving case: only player 1's strategy is
rounded. -/
theorem lemma_7_5_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_5_achieve_stmt := by
  obtain ⟨c₀, e₀, h72⟩ := lemma_7_2_achieve hQE hS
  refine ⟨c₀ + 2 * 2 + 16, e₀ + 1, ?_⟩
  intro states actions signals rewards entries G game b θ ε hv hRep hzs hrewbin _hθbin hεbin hε
    u hu ⟨τ₀, hτ₀⟩
  obtain ⟨τ, hτ, hp⟩ := h72 states actions signals rewards entries G game b θ ε hv hRep hzs
    hε.le ⟨τ₀, hτ₀⟩
  set n := G.inputSize b (decisionNumbers θ ε) with hn
  obtain ⟨hu₀, hun⟩ := threshold_bounds (k := 2) hu
  have hu2 : 2 ≤ u := by omega
  have hK := exponent_room hu₀
  obtain ⟨hk, hs, hsig, hb, hr, hnum⟩ := inputSize_bounds G b (decisionNumbers θ ε)
  set C := 2 ^ n with hCdef
  have hC : 1 ≤ C := Nat.one_le_two_pow
  have hrew : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ C := by
    intro q hq
    obtain ⟨r, rfl⟩ := (hRep.2.2.1 q).1 hq
    calc |((G.reward r).value : ℝ)| ≤ 2 ^ (G.reward r).bitSize :=
          abs_value_le_two_pow _ (hrewbin r)
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (hr r)
      _ = C := by rw [hCdef]; push_cast; rfl
  have hεn : 1 ≤ (ε.value : ℝ) * 2 ^ n := by
    have h0 : (0 : ℝ) ≤ ε.value := by exact_mod_cast hε.le
    calc (1 : ℝ) ≤ ε.value * 2 ^ ε.bitSize := one_le_value_mul_two_pow ε hεbin hε
      _ ≤ ε.value * 2 ^ n := by gcongr; norm_num; exact hnum 1
  have hbig : 512 * (2 + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ 2 * ∏ j, b j + 1) * C * 2 ^ n
        ≤ 2 ^ u := by
    simp only [Fintype.card_fin]
    exact (big_bound b hk hs hsig hb).trans (Nat.pow_le_pow_right (by norm_num) hun)
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds hεn hu2 hbig hC
  obtain ⟨π₀, hπ₀⟩ := hτ.1
  refine ⟨roundStrat u τ, roundStrat_isUBitRepresented hu2 hK (hπ₀ 0) hp, ⟨π₀, ?_⟩, ?_⟩
  · intro l
    fin_cases l
    · exact roundStrat_mem (hπ₀ 0)
    · exact hπ₀ 1
  · intro π hπ
    have hmem : ![τ, π] ∈ boundedProfiles b := by
      intro l
      fin_cases l
      · exact hπ 0
      · exact hπ 1
    have h1 := hτ.2 π hmem
    have h2 := payoff_close hu2 game C hC hrew b ![τ, π] ![roundStrat u τ, π] hmem hπ (by
      intro l
      fin_cases l
      · exact Or.inr rfl
      · exact Or.inl rfl) hsmall 0
    rw [abs_le] at h2
    linarith [h2.1]

end FMS.Sec7

end
