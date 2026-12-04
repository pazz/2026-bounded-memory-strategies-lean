module

public import FMS.Sec7.TranDiff
public import FMS.Sec7.SolanOriginal
public import FMS.Sec6.ChainTransport

/-!
# Lemma 7.3: small perturbations

Paper: Lemma 7.3 and its proof, with Claim 7.4.

Let `M₁` be the chain induced by `σ` (player `i`'s rewards) and `M₂` the chain induced by `σ'`,
pulled back to the states of `M₁` along the memory correspondence `e`. If
`δ = rdist(σ,σ') < (4N)⁻¹`, the two chains have the same support and edgewise
`rdist(P,P') ≤ δ` (Claim 7.4). The intermediate chain `Mₘ` has the transitions of `M₂` and the
labels of `M₁`.

* `M₁ → Mₘ` (transitions change): shift both reward functions by `c · d` with `c > C`, so they
  become positive with rates at most `C + c`; Lemma 7.9 gives `|Eₘ - E₁| ≤ 4nδ(C + c)`, and
  letting `c ↓ C` gives `8nδC`.
* `Mₘ → M₂` (labels change): the transitions and durations agree and the rewards differ by at
  most `Cδ` on every edge (Claim 7.4), so the mean-payoff ratios differ by at most `Cδ`
  (`expectedMPR_le_add`).

Here `n ≤ N` is the number of induced states, so `8nδC + Cδ ≤ 9NδC`.
-/

@[expose] public section

namespace FMS.Sec7

open MeasureTheory Filter Finset

/-! ### Comparing chains -/

section Chain

variable {St : Type*} [Fintype St] [DecidableEq St]

/-- `M` with rewards shifted by `c` times the durations. -/
def shiftChain (M : MarkovChain St) (c : ℝ) : MarkovChain St :=
  { M with r := fun i j => M.r i j + c * M.d i j }

/-- The chain `M` transported along an equivalence `E : T ≃ St`. -/
def pullChain {T : Type*} [Fintype T] [DecidableEq T] (M : MarkovChain St) (E : T ≃ St) :
    MarkovChain T where
  P t t' := M.P (E t) (E t')
  r t t' := M.r (E t) (E t')
  d t t' := M.d (E t) (E t')
  P_nonneg _ _ := M.P_nonneg _ _
  P_row_sum t := by rw [E.sum_comp (fun s => M.P (E t) s)]; exact M.P_row_sum _
  d_pos _ _ h := M.d_pos _ _ h

theorem cumDuration_pos (M : MarkovChain St) {ω : ℕ → St}
    (hω : ∀ n, 0 < M.P (ω n) (ω (n + 1))) {N : ℕ} (hN : 1 ≤ N) : 0 < M.cumDuration ω N :=
  Finset.sum_pos (fun i _ => M.d_pos _ _ (hω i)) (Finset.nonempty_range_iff.2 (by omega))

variable [MeasurableSpace St] [MeasurableSingletonClass St]

/-- **Edgewise label comparison.** If two chains have the same transitions and durations and
`r' ≤ r + a d` on every edge, then `𝔼'[MPR] ≤ 𝔼[MPR] + a`. -/
theorem expectedMPR_le_add {M M' : MarkovChain St} (hP : M'.P = M.P) (hd : M'.d = M.d) {a : ℝ}
    (hr : ∀ i j, 0 < M.P i j → M'.r i j ≤ M.r i j + a * M.d i j) (s : St) :
    M'.expectedMPR s ≤ M.expectedMPR s + a := by
  have hμ : M'.runMeasure s = M.runMeasure s := M.runMeasure_congr hP s
  have hint' : Integrable M'.MPR (M.runMeasure s) := hμ ▸ M'.integrable_MPR s
  have hlim' := M'.ae_tendsto_ratio s
  rw [hμ] at hlim'
  have hae : ∀ᵐ ω ∂(M.runMeasure s), M'.MPR ω ≤ M.MPR ω + a := by
    filter_upwards [M.ae_edge s, M.ae_tendsto_ratio s, hlim'] with ω hω h1 h2
    refine le_of_tendsto_of_tendsto h2 (h1.add_const a) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hD := cumDuration_pos M hω hN
    have hDD : M'.cumDuration ω N = M.cumDuration ω N := by
      simp only [MarkovChain.cumDuration, hd]
    have hR : M'.cumReward ω N ≤ M.cumReward ω N + a * M.cumDuration ω N := by
      simp only [MarkovChain.cumReward, MarkovChain.cumDuration, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun n _ => hr _ _ (hω n)
    rw [hDD, div_add' _ _ _ hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  unfold MarkovChain.expectedMPR
  rw [hμ]
  calc ∫ ω, M'.MPR ω ∂(M.runMeasure s) ≤ ∫ ω, (M.MPR ω + a) ∂(M.runMeasure s) :=
        integral_mono_ae hint' ((M.integrable_MPR s).add (integrable_const a)) hae
    _ = ∫ ω, M.MPR ω ∂(M.runMeasure s) + a := by
        rw [integral_add (M.integrable_MPR s) (integrable_const a)]; simp

/-- Shifting the rewards by `c · d` adds `c` to the expected mean-payoff ratio. -/
theorem expectedMPR_shiftChain (M : MarkovChain St) (c : ℝ) (s : St) :
    (shiftChain M c).expectedMPR s = M.expectedMPR s + c := by
  refine le_antisymm (expectedMPR_le_add (M := M) (M' := shiftChain M c) rfl rfl
    (fun i j _ => le_rfl) s) ?_
  have := expectedMPR_le_add (M := shiftChain M c) (M' := M) rfl rfl (a := -c)
    (fun i j _ => by
      show M.r i j ≤ (M.r i j + c * M.d i j) + -c * M.d i j
      linarith) s
  linarith

end Chain

/-! ### Induced chains of two profiles -/

section Game

variable {k : ℕ} {S A Sig : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
  [DecidableEq Sig] (G : Game k S A Sig)

/-- The induced-state correspondence `(s,𝐦,𝐬) ↦ (s, e 𝐦, 𝐬)`. -/
def inducedEquiv (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem) :
    G.InducedState σ ≃ G.InducedState σ' where
  toFun X := (X.1, fun j => e j (X.2.1 j), X.2.2)
  invFun Y := (Y.1, fun j => (e j).symm (Y.2.1 j), Y.2.2)
  left_inv _ := Prod.ext rfl (Prod.ext (funext fun j => (e j).symm_apply_apply _) rfl)
  right_inv _ := Prod.ext rfl (Prod.ext (funext fun j => (e j).apply_symm_apply _) rfl)

omit [DecidableEq S] [DecidableEq Sig] in
/-- If `rdist(σ,σ') ≤ η`, the induced transition probabilities satisfy the two multiplicative
bounds with factor `1 + η`. -/
theorem inducedProb_mul_bounds (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem)
    {η : ℝ} (hη : 0 ≤ η) (hδ : profileRdist σ σ' e ≤ ENNReal.ofReal η)
    (X Y : G.InducedState σ) :
    G.inducedProb σ' (inducedEquiv G σ σ' e X) (inducedEquiv G σ σ' e Y) ≤
        (1 + η) * G.inducedProb σ X Y ∧
      G.inducedProb σ X Y ≤
        (1 + η) * G.inducedProb σ' (inducedEquiv G σ σ' e X) (inducedEquiv G σ σ' e Y) := by
  have hJ : ∀ a, Game.jointProb σ' (fun j => e j (X.2.1 j)) X.2.2 a (fun j => e j (Y.2.1 j)) ≤
        (1 + η) * Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ∧
      Game.jointProb σ X.2.1 X.2.2 a Y.2.1 ≤
        (1 + η) * Game.jointProb σ' (fun j => e j (X.2.1 j)) X.2.2 a (fun j => e j (Y.2.1 j)) := by
    intro a
    refine mul_bounds_of_rdist_le (Game.jointProb_nonneg _ _ _ _ _)
      (Game.jointProb_nonneg _ _ _ _ _) hη (le_trans ?_ hδ)
    unfold profileRdist
    exact le_iSup_of_le X.2.1 <| le_iSup_of_le X.2.2 <| le_iSup_of_le a <|
      le_iSup_of_le Y.2.1 le_rfl
  have hT : ∀ a c, 0 ≤ G.trans X.1 a (c, Y.2.2, Y.1) := fun a c => (G.trans _ _).nonneg _
  unfold Game.inducedProb
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ a).1 (hT a c)
  · rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ a).2 (hT a c)

/-- The conditional mean rewards of an induced chain are bounded by the reward bound. -/
theorem abs_inducedChain_r_le (σ : FMProfile k A Sig) (i : Fin k) {C : ℝ} (hC : 0 ≤ C)
    (hrew : ∀ q ∈ G.rewards, |(q : ℝ)| ≤ C) (X Y : G.InducedState σ) :
    |(G.inducedChain σ i).r X Y| ≤ C := by
  change |G.inducedRewardMass σ i X Y / G.inducedProb σ X Y| ≤ C
  rw [abs_div, abs_of_nonneg (G.inducedProb_nonneg σ X Y)]
  rcases (G.inducedProb_nonneg σ X Y).eq_or_lt with h | h
  · rw [← h, div_zero]; exact hC
  rw [div_le_iff₀ h]
  unfold Game.inducedRewardMass Game.inducedProb
  rw [mul_comm, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have hw : 0 ≤ Game.jointProb σ X.2.1 X.2.2 a Y.2.1 * G.trans X.1 a (c, Y.2.2, Y.1) :=
    mul_nonneg (Game.jointProb_nonneg _ _ _ _ _) ((G.trans _ _).nonneg _)
  rw [mul_assoc, abs_mul, abs_of_nonneg hw, mul_comm]
  exact mul_le_mul_of_nonneg_left (hrew _ (c i).2) hw

end Game

/-- **Lemma 7.3**, from Lemma 7.9. -/
theorem lemma_7_3_of_original (h79 : FMS.Statements.lemma_7_9_stmt) :
    FMS.Statements.lemma_7_3_stmt := by
  intro k S A Sig _ _ _ _ _ G C b σ σ' e hC hrew hb _ he0 N γ hlt i
  have htop : profileRdist σ σ' e ≠ ⊤ := hlt.ne_top
  obtain ⟨η, hη0, hδη⟩ : ∃ η : ℝ, 0 ≤ η ∧ profileRdist σ σ' e = ENNReal.ofReal η :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hγ : γ = 9 * N * η * C := by simp only [γ, hδη, ENNReal.toReal_ofReal hη0]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set E := inducedEquiv G σ σ' e with hE
  have hbnd := inducedProb_mul_bounds G σ σ' e hη0 hδη.le
  have hsupp : ∀ X Y, 0 < G.inducedProb σ X Y ↔ 0 < G.inducedProb σ' (E X) (E Y) := by
    intro X Y
    have h1 := G.inducedProb_nonneg σ X Y
    have h2 := G.inducedProb_nonneg σ' (E X) (E Y)
    obtain ⟨b1, b2⟩ := hbnd X Y
    constructor
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
    · intro h
      by_contra h'
      push Not at h'
      nlinarith
  -- the chains
  let M1 := G.inducedChain σ i
  let M2 := pullChain (G.inducedChain σ' i) E
  have hd12 : M2.d = M1.d := by
    funext X Y
    show (if 0 < G.inducedProb σ' (E X) (E Y) then (1 : ℝ) else 0) =
      if 0 < G.inducedProb σ X Y then 1 else 0
    by_cases h : 0 < G.inducedProb σ X Y
    · simp [h, (hsupp X Y).1 h]
    · simp [h, show ¬ 0 < G.inducedProb σ' (E X) (E Y) from fun h' => h ((hsupp X Y).2 h')]
  let Mm : MarkovChain (G.InducedState σ) :=
    { P := M2.P, r := M1.r, d := M1.d, P_nonneg := M2.P_nonneg, P_row_sum := M2.P_row_sum,
      d_pos := fun X Y h => M1.d_pos X Y ((hsupp X Y).2 h) }
  have hd1 : ∀ X Y, 0 < M1.P X Y → M1.d X Y = 1 := fun X Y h => G.inducedChain_d_of_pos σ i h
  have hr1 : ∀ X Y, |M1.r X Y| ≤ C := fun X Y => abs_inducedChain_r_le G σ i hC0 hrew X Y
  -- the number of induced states
  set n := Fintype.card (G.InducedState σ) with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨G.initState σ⟩
  have hnN : n ≤ N := by
    change Fintype.card (S × ((j : Fin k) → (σ j).Mem) × (Fin k → Sig)) ≤
      Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
    have : ∏ j, Fintype.card (σ j).Mem ≤ ∏ j, b j := Finset.prod_le_prod fun j _ => hb j
    calc Fintype.card S * ((∏ j, Fintype.card (σ j).Mem) * Fintype.card Sig ^ k)
        = Fintype.card S * Fintype.card Sig ^ k * ∏ j, Fintype.card (σ j).Mem := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have hηN : η < ((4 * N : ℕ) : ℝ)⁻¹ := by
    have h4 : ((4 * N : ℕ) : ENNReal)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega : 4 * N ≠ 0))
    have := ENNReal.toReal_strict_mono h4 hlt
    rwa [hδη, ENNReal.toReal_ofReal hη0, ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
  have hηn : η ≤ ((4 * n : ℕ) : ℝ)⁻¹ :=
    hηN.le.trans (inv_anti₀ (by exact_mod_cast (by omega : 0 < 4 * n))
      (by exact_mod_cast (by omega : 4 * n ≤ 4 * N)))
  set s := G.initState σ
  -- step A: change the transitions (Lemma 7.9 on shifted chains)
  have hA : ∀ c : ℝ, (C : ℝ) < c →
      |Mm.expectedMPR s - M1.expectedMPR s| ≤ 4 * n * η * (C + c) := by
    intro c hc
    have h := h79 (G.InducedState σ) (shiftChain M1 c) (shiftChain Mm c) η.toNNReal (C + c)
      (fun X Y => hsupp X Y) ?_ ?_ ?_ ?_ s
    · rw [expectedMPR_shiftChain, expectedMPR_shiftChain, Real.coe_toNNReal _ hη0] at h
      convert h using 2; ring
    · intro X Y hXY
      refine ⟨rfl, rfl, ?_⟩
      show 0 < M1.r X Y + c * M1.d X Y
      rw [hd1 X Y hXY]
      have := hr1 X Y
      rw [abs_le] at this
      linarith
    · intro X Y _
      exact rdist_le_of_mul_bounds (G.inducedProb_nonneg σ X Y)
        (G.inducedProb_nonneg σ' (E X) (E Y)) hη0 (hbnd X Y).1 (hbnd X Y).2
    · rw [Real.coe_toNNReal _ hη0]; exact hηn
    · intro X Y hXY
      show (M1.r X Y + c * M1.d X Y) / M1.d X Y ≤ C + c
      rw [hd1 X Y hXY, div_one]
      have := hr1 X Y
      rw [abs_le] at this
      linarith
  have hA' : |Mm.expectedMPR s - M1.expectedMPR s| ≤ 8 * n * η * C := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK : 0 ≤ 4 * (n : ℝ) * η := by positivity
    set t := ε / (4 * n * η + 1) with ht
    have ht0 : 0 < t := by positivity
    have hKt : 4 * n * η * t ≤ ε := by
      rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have := hA (C + t) (by linarith)
    have e1 : 4 * (n : ℝ) * η * (C + (C + t)) = 8 * n * η * C + 4 * n * η * t := by ring
    linarith
  -- step B: change the labels (Claim 7.4)
  have hlab : ∀ X Y, 0 < M1.P X Y → |M1.r X Y - M2.r X Y| ≤ C * η := by
    intro X Y h
    have hcl := (claim_7_4 k S A Sig G C σ σ' e hC hrew X Y h ((hsupp X Y).1 h)).1 i
    rw [hδη, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 hη0)] at hcl
    exact hcl
  have hB1 : M2.expectedMPR s ≤ Mm.expectedMPR s + C * η := by
    refine expectedMPR_le_add (M := Mm) (M' := M2) rfl hd12 (fun X Y h => ?_) s
    have h1 : 0 < M1.P X Y := (hsupp X Y).2 h
    show M2.r X Y ≤ M1.r X Y + C * η * M1.d X Y
    rw [hd1 X Y h1, mul_one]
    have := hlab X Y h1
    rw [abs_le] at this
    linarith
  have hB2 : Mm.expectedMPR s ≤ M2.expectedMPR s + C * η := by
    refine expectedMPR_le_add (M := M2) (M' := Mm) rfl hd12.symm (fun X Y h => ?_) s
    have h1 : 0 < M1.P X Y := (hsupp X Y).2 h
    show M1.r X Y ≤ M2.r X Y + C * η * M2.d X Y
    rw [hd12, hd1 X Y h1, mul_one]
    have := hlab X Y h1
    rw [abs_le] at this
    linarith
  -- transport the payoff of `σ'`
  have hE0 : E s = G.initState σ' := Prod.ext rfl (Prod.ext (funext fun j => he0 j) rfl)
  have hpay' : G.payoff σ' i = M2.expectedMPR s := by
    unfold Game.payoff
    rw [← hE0]
    exact FMS.Sec6.expectedMPR_map M2 (G.inducedChain σ' i) E E.injective (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) s
  have hpay : G.payoff σ i = M1.expectedMPR s := rfl
  have hfin : |G.payoff σ' i - G.payoff σ i| ≤ 9 * N * η * C := by
    rw [hpay', hpay]
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (hn1.trans hnN)
    have hX : 0 ≤ η * C := mul_nonneg hη0 hC0
    have hsum : 8 * n * η * C + C * η ≤ 9 * N * η * C := by
      nlinarith [mul_nonneg hX (sub_nonneg.2 hnN'), mul_nonneg hX (sub_nonneg.2 h1N)]
    rw [abs_le] at hA' ⊢
    constructor <;> linarith [hA'.1, hA'.2]
  rw [hγ]
  rw [abs_le] at hfin
  constructor <;> linarith [hfin.1, hfin.2]

/-- **Lemma 7.3**. -/
theorem lemma_7_3 : FMS.Statements.lemma_7_3_stmt :=
  lemma_7_3_of_original lemma_7_9

end FMS.Sec7

end
