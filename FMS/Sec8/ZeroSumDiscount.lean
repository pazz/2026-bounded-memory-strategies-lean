module

public import FMS.Sec8.HistoryObserved
public import FMS.Defs.Applications.DiscountInput
public import FMS.Sec6.ElimInit

/-!
# The absorbing-discount game of Corollary 8.6: the properties used

Every fact about `GameInput.discountInput` (the absorbing table with the original alphabet) that
Corollaries 8.6 and 8.7 use is isolated here. Corollary 8.6 runs on `discountInputFresh`, which is
reduced to this table in `FMS/Sec8/ZeroSumFresh.lean`; the nested run of Corollary 8.7 uses this
table directly.

* `discount_playPayoff`: for every behavioural profile `ρ` and player `j`, the expected mean
  payoff of `ρ` in the represented absorbing game `h` is the expected normalised
  `λ`-discounted reward of `ρ` in the original game, `λ = discountHazard Q`
  (proof of Corollary 8.6, "the payoff of `H` under any strategy profile is exactly
  the `λ`-discounted payoff of the original game").
* `gameSize_discountInput_le'`: a polynomial size bound for two players.
* Validity, the ANR convention and binary rewards: `valid_discountInput`,
  `hasANR_discountInput` (in `FMS/Defs/Applications/DiscountInput.lean`) and
  `discountInput_reward` here.

**Encoding-specific part.** Only the following lemmas read the entry table of `discountInput`:
`sum_discountEntries` (the three blocks of entries), `probability_continue`,
`probability_absorb`, `entryRewards_continue/absorb/loop`, and from them the transition facts
`trans_live` (live to live: `(1-λ)` times `game`), `trans_absorb` and `sum_trans_absorb`
(live to the absorbing states over one original target: `λ` times `game`) and
`trans_from_absorb` (absorbing states loop with the reward of their entry). The rest of the
proof of `discount_playPayoff` uses only these four facts, the state layout (`liveState`,
`absorbState`, `base`), and that `h` starts in the live copy of the initial state with the
initial signal of `game`:

* `sum_step_live`, `sum_step_absorb`: one stage of `h` from a live state, read in `game`;
* `live_transfer`, `absorb_transfer`: by induction on the stage, live plays of `h` are
  distributed as plays of `game`, weighted `(1-λ)^(n+1)`, and the first absorption at stage
  `n` has weight `λ(1-λ)^n` (one-step decomposition `play_integral_succ` of the play measure);
* `ae_absorbed`, `ae_frozen`, `LMP_of_firstAbs`: almost surely `h` is absorbed, after which its
  state and rewards are frozen, so its mean payoff is the reward of the absorbing stage;
* `playPayoff_hg`: summing over the absorption stage gives the discounted reward.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open MeasureTheory ProbabilityTheory Filter Topology
open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-- The normalised `λ`-discounted reward of player `j` on a play:
`∑ₜ λ (1-λ)^t r_t[j]`. -/
noncomputable def discPlay {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : Game k S A Sig) (lam : ℝ) (j : Fin k) (ω : ℕ → G.Step) : ℝ :=
  ∑' t, lam * (1 - lam) ^ t * (((ω t).reward j : ℚ) : ℝ)

section DiscPlay

variable {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig] (G : Game k S A Sig)

theorem hasSum_weights {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasSum (fun t : ℕ => lam * (1 - lam) ^ t) 1 := by
  have := (hasSum_geometric_of_lt_one (r := 1 - lam) (by linarith) (by linarith)).mul_left lam
  convert this using 1
  rw [sub_sub_cancel, mul_inv_cancel₀ h0.ne']

theorem weight_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : ℕ) :
    0 ≤ lam * (1 - lam) ^ t :=
  mul_nonneg h0.le (pow_nonneg (by linarith) _)

/-- A bound on all rewards of a game. -/
noncomputable def rewardBd : ℝ := ∑ q ∈ G.rewards, |(q : ℝ)|

theorem abs_le_rewardBd : ∀ q ∈ G.rewards, |(q : ℝ)| ≤ rewardBd G := fun _ hq =>
  Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun _ _ => abs_nonneg _) hq

theorem summable_discTerm {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (j : Fin k) (ω : ℕ → G.Step) :
    Summable fun t => lam * (1 - lam) ^ t * (((ω t).reward j : ℚ) : ℝ) := by
  refine Summable.of_norm_bounded (g := fun t : ℕ => lam * (1 - lam) ^ t * rewardBd G)
    ((hasSum_weights h0 h1).mul_right (rewardBd G)).summable fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg h0 h1 t)]
  exact mul_le_mul_of_nonneg_left (abs_le_rewardBd G _ ((ω t).reward j).2)
    (weight_nonneg h0 h1 t)

theorem abs_discPlay_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (j : Fin k) (B : ℝ)
    (hB : ∀ q ∈ G.rewards, |(q : ℝ)| ≤ B) (ω : ℕ → G.Step) : |discPlay G lam j ω| ≤ B := by
  have hg := (hasSum_weights h0 h1).mul_right B
  rw [one_mul] at hg
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (f := fun t => lam * (1 - lam) ^ t * (((ω t).reward j : ℚ) : ℝ))
    hg fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg h0 h1 t)]
  exact mul_le_mul_of_nonneg_left (hB _ ((ω t).reward j).2) (weight_nonneg h0 h1 t)

theorem measurable_discPlay {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (j : Fin k) :
    Measurable (discPlay G lam j) := by
  refine measurable_of_tendsto_metrizable (f := fun N ω =>
    ∑ t ∈ Finset.range N, lam * (1 - lam) ^ t * (((ω t).reward j : ℚ) : ℝ)) (fun N => ?_) ?_
  · exact Finset.measurable_sum _ fun t _ => measurable_const.mul
      ((measurable_of_countable (fun x : G.Step => (((x.reward j : ℚ) : ℝ)))).comp
        (measurable_pi_apply t))
  · rw [tendsto_pi_nhds]
    intro ω
    exact (summable_discTerm G h0 h1 j ω).hasSum.tendsto_sum_nat

/-- Almost surely every stage of a play is a transition of positive probability. -/
theorem ae_trans_pos (ρ : HistoryProfile k A Sig) :
    ∀ᵐ ω ∂G.playMeasure ρ, ∀ t,
      0 < G.trans (G.playState ω t) (ω t).act ((ω t).reward, (ω t).sig, (ω t).state) := by
  classical
  have hg := FMS.Sec8.Traj.ae_good (G.stepDistr ρ G.s₀ G.sig₀ (fun _ => []))
    (fun n z => G.stepDistr ρ (G.playState (Game.extendHist z) (n + 1))
      (G.playSig (Game.extendHist z) (n + 1)) (G.playPast (Game.extendHist z) (n + 1)))
    (G.stageKernel ρ) (fun n z => by simp only [Game.stageKernel, Kernel.ofFunOfCountable,
      Kernel.coe_mk])
  filter_upwards [hg] with ω hω t
  cases t with
  | zero =>
    have h0 := (hω 0).1
    rw [Game.stepDistr_apply] at h0
    exact pos_of_mul_pos_right h0 (Finset.prod_nonneg fun i _ => (ρ i _ _).nonneg _)
  | succ t =>
    have h1 := (hω (t + 1)).2 t (by omega)
    simp only at h1
    rw [Game.stepDistr_apply] at h1
    have hagree : ∀ i < t + 1, Game.extendHist (Preorder.frestrictLe t ω) i = ω i := by
      intro i hi
      simp only [Game.extendHist_of_le _ (Nat.lt_succ_iff.1 hi), Preorder.frestrictLe,
        Finset.restrict]
    rw [G.playState_congr hagree] at h1
    exact pos_of_mul_pos_right h1 (Finset.prod_nonneg fun i _ => (ρ i _ _).nonneg _)

theorem integrable_discPlay {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (j : Fin k)
    (ρ : HistoryProfile k A Sig) : Integrable (discPlay G lam j) (G.playMeasure ρ) :=
  Integrable.of_bound (measurable_discPlay G h0 h1 j).aestronglyMeasurable (rewardBd G)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_discPlay_le G h0 h1 j _ (abs_le_rewardBd G) ω)

/-- The stage law of a play after a prefix. -/
theorem play_integral_succ (ρ : HistoryProfile k A Sig) (n : ℕ)
    (Gf : (ℕ → G.Step) → G.Step → ℝ)
    (hGf : ∀ ω ω' x, (∀ i ≤ n, ω i = ω' i) → Gf ω x = Gf ω' x) :
    ∫ ω, Gf ω (ω (n + 1)) ∂G.playMeasure ρ =
      ∫ ω, ∑ x, G.stepDistr ρ (G.playState ω (n + 1)) (G.playSig ω (n + 1))
        (G.playPast ω (n + 1)) x * Gf ω x ∂G.playMeasure ρ := by
  classical
  have h := FMS.Sec8.Traj.integral_dep_succ (G.stepDistr ρ G.s₀ G.sig₀ (fun _ => []))
    (fun n z => G.stepDistr ρ (G.playState (Game.extendHist z) (n + 1))
      (G.playSig (Game.extendHist z) (n + 1)) (G.playPast (Game.extendHist z) (n + 1)))
    (G.stageKernel ρ) (fun n z => by simp only [Game.stageKernel, Kernel.ofFunOfCountable,
      Kernel.coe_mk]) n Gf hGf
  refine h.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  have hagree : ∀ i < n + 1, Game.extendHist (Preorder.frestrictLe n ω) i = ω i := by
    intro i hi
    simp only [Game.extendHist_of_le _ (Nat.lt_succ_iff.1 hi), Preorder.frestrictLe,
      Finset.restrict]
  simp only [G.playState_congr hagree, G.playSig_congr hagree, G.playPast_congr hagree]

/-- The law of the first stage. -/
theorem play_integral_zero (ρ : HistoryProfile k A Sig) (g : G.Step → ℝ) :
    ∫ ω, g (ω 0) ∂G.playMeasure ρ = ∑ x, G.stepDistr ρ G.s₀ G.sig₀ (fun _ => []) x * g x := by
  rw [Game.playMeasure, FMS.Traj.integral_comp_zero_trajMeasure, FMS.Traj.integral_toPMF]

end DiscPlay

variable {k states actions signals rewards entries : ℕ}

/-- The hazard `λ = d/(1+d)` lies in `(0, 1)`. -/
theorem discountHazard_pos (Q : ℕ) : 0 < discountHazard Q := by
  unfold discountHazard discountWeight; positivity

theorem discountHazard_lt_one (Q : ℕ) : discountHazard Q < 1 := by
  unfold discountHazard
  have : 0 < discountWeight Q := by unfold discountWeight; positivity
  rw [div_lt_one (by linarith)]; linarith

/-- `λ ≤ d = 2^(-2^Q)`. -/
theorem discountHazard_le_weight (Q : ℕ) : discountHazard Q ≤ discountWeight Q := by
  unfold discountHazard
  have : 0 < discountWeight Q := by unfold discountWeight; positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem discountInput_reward (G : GameInput k states actions signals rewards entries) (Q : ℕ) :
    (G.discountInput Q).reward = G.reward := rfl

theorem discountInput_precision (G : GameInput k states actions signals rewards entries)
    (Q : ℕ) : (G.discountInput Q).precision = G.precision := rfl

/-! ### Transitions of the absorbing game -/

section Absorb

variable (G : GameInput k states actions signals rewards entries)
  (game : Game k (Fin states) (Fin actions) (Fin signals)) (Q : ℕ)
  (T : Fin (states + entries) → (Fin k → Fin actions) →
    Distr ((Fin k → game.rewards) × (Fin k → Fin signals) × Fin (states + entries)))
  (s0 : Fin (states + entries)) (sg0 : Fin k → Fin signals)

/-- The absorbing game, with the reward set of `game` (every represented absorbing game has
this form, `discount_playPayoff`). -/
abbrev hg : Game k (Fin (states + entries)) (Fin actions) (Fin signals) :=
  ⟨game.rewards, T, s0, sg0⟩

omit G in
/-- Sums over the entries of the absorbing game, by blocks. -/
theorem sum_discountEntries {M : Type*} [AddCommMonoid M]
    (F : Fin (discountEntries k actions entries) → M) :
    ∑ j, F j = ∑ e, F (continueIndex e) + ∑ e, F (absorbIndex e) +
      ∑ e, ∑ b : Fin k → Fin actions, F (loopIndex e b) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, add_assoc]
  congr 2
  rw [← (finProdFinEquiv.trans (Equiv.refl _)).sum_comp]
  simp only [Equiv.trans_apply, Equiv.refl_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← finFunctionFinEquiv.sum_comp]

theorem probability_continue (hv : G.Valid) (e : Fin entries) :
    (G.discountInput Q).probability (continueIndex e) =
      (1 - discountHazard Q) * G.probability e := by
  have hd : 0 < discountWeight Q := by unfold discountWeight; positivity
  have hm := hv.2.1 (G.entry e).source (G.entry e).action
  simp only [GameInput.probability, discountInput_entry_continue, rowMass_discountInput_live]
  unfold discountHazard
  field_simp
  ring

theorem probability_absorb (hv : G.Valid) (e : Fin entries) :
    (G.discountInput Q).probability (absorbIndex e) = discountHazard Q * G.probability e := by
  have hd : 0 < discountWeight Q := by unfold discountWeight; positivity
  have hm := hv.2.1 (G.entry e).source (G.entry e).action
  have h1 := G.discountInput_absorb_value Q e
  simp only [GameInput.probability, discountInput_entry_absorb, rowMass_discountInput_live] at h1 ⊢
  rw [h1]
  unfold discountHazard
  field_simp

omit G in
theorem absorb_ne_live (e : Fin entries) (v : Fin states) :
    (absorbState (states := states) e = liveState (entries := entries) v) ↔ False :=
  ⟨fun h => live_ne_absorb v e h.symm, False.elim⟩

omit G in
theorem live_ne_absorb' (e : Fin entries) (v : Fin states) :
    (liveState (entries := entries) v = absorbState (states := states) e) ↔ False :=
  ⟨fun h => live_ne_absorb v e h, False.elim⟩

omit G in
theorem live_inj (v v' : Fin states) :
    (liveState (entries := entries) v = liveState v') ↔ v = v' := Fin.castAdd_inj

omit G in
theorem absorb_inj (e e' : Fin entries) :
    (absorbState (states := states) e = absorbState e') ↔ e = e' := Fin.natAdd_inj states

theorem entryRewards_continue (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (e : Fin entries) :
    Sec6.entryRewards hH (continueIndex e) = Sec6.entryRewards hRep e := by
  funext i
  apply Subtype.ext
  simp [Sec6.entryRewards, discountInput_reward]

theorem entryRewards_absorb (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (e : Fin entries) :
    Sec6.entryRewards hH (absorbIndex e) = Sec6.entryRewards hRep e := by
  funext i
  apply Subtype.ext
  simp [Sec6.entryRewards, discountInput_reward]

theorem entryRewards_loop (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (e : Fin entries)
    (b : Fin k → Fin actions) :
    Sec6.entryRewards hH (loopIndex e b) = Sec6.entryRewards hRep e := by
  funext i
  apply Subtype.ext
  simp [Sec6.entryRewards, discountInput_reward]

/-- **Continuation.** From a live state to a live state, the absorbing game moves as `game`,
scaled by `1 - λ`. -/
theorem trans_live (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (v : Fin states)
    (a : Fin k → Fin actions) (c : Fin k → game.rewards) (t : Fin k → Fin signals)
    (v' : Fin states) :
    T (liveState v) a (c, t, liveState v') =
      (1 - (discountHazard Q : ℝ)) * game.trans v a (c, t, v') := by
  have h1 := Sec6.trans_eq_table hH (liveState v) a c t (liveState v')
  change T _ _ _ = _ at h1
  rw [h1, Sec6.trans_eq_table hRep, sum_discountEntries, Finset.mul_sum]
  simp only [discountInput_entry_continue, discountInput_entry_absorb, discountInput_entry_loop,
    entryRewards_continue G game Q T s0 sg0 hRep hH, entryRewards_absorb G game Q T s0 sg0 hRep hH,
    entryRewards_loop G game Q T s0 sg0 hRep hH, live_inj, absorb_ne_live,
    false_and, and_false, ite_false, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [probability_continue G Q hv e]; push_cast; ring
  · simp

/-- **Absorption.** From a live state into the absorbing state of entry `e`. -/
theorem trans_absorb (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (v : Fin states)
    (a : Fin k → Fin actions) (c : Fin k → game.rewards) (t : Fin k → Fin signals)
    (e : Fin entries) :
    T (liveState v) a (c, t, absorbState e) =
      if (G.entry e).source = v ∧ (G.entry e).action = a ∧ (G.entry e).signal = t ∧
        Sec6.entryRewards hRep e = c then (discountHazard Q : ℝ) * G.probability e else 0 := by
  have h1 := Sec6.trans_eq_table hH (liveState v) a c t (absorbState e)
  change T _ _ _ = _ at h1
  rw [h1, sum_discountEntries]
  simp only [discountInput_entry_continue, discountInput_entry_absorb, discountInput_entry_loop,
    entryRewards_continue G game Q T s0 sg0 hRep hH, entryRewards_absorb G game Q T s0 sg0 hRep hH,
    entryRewards_loop G game Q T s0 sg0 hRep hH, live_inj, absorb_ne_live, live_ne_absorb',
    absorb_inj, false_and, and_false, ite_false, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single e]
  · split_ifs with h2 h3 h3
    · rw [probability_absorb G Q hv e]; push_cast; ring
    · exact absurd ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩ h3
    · exact absurd ⟨h3.1, h3.2.1, h3.2.2.1, rfl, h3.2.2.2⟩ h2
    · rfl
  · intro e' _ he'
    rw [ite_eq_right (fun h => he' h.2.2.2.1)]
  · simp

/-- Absorption into the absorbing states over one original target. -/
theorem sum_trans_absorb (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (v : Fin states)
    (a : Fin k → Fin actions) (c : Fin k → game.rewards) (t : Fin k → Fin signals)
    (v' : Fin states) :
    ∑ e, (if (G.entry e).target = v' then T (liveState v) a (c, t, absorbState e) else 0) =
      (discountHazard Q : ℝ) * game.trans v a (c, t, v') := by
  rw [Sec6.trans_eq_table hRep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [trans_absorb G game Q T s0 sg0 hv hRep hH]
  by_cases h1 : (G.entry e).target = v'
  · simp only [h1, true_and, ite_true]
    split_ifs <;> simp
  · simp [h1]

/-- **Absorbing states loop.** -/
theorem trans_from_absorb (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0)) (e : Fin entries)
    (a : Fin k → Fin actions) (c : Fin k → game.rewards) (t : Fin k → Fin signals)
    (y : Fin (states + entries)) (hpos : 0 < T (absorbState e) a (c, t, y)) :
    y = absorbState e ∧ c = Sec6.entryRewards hRep e := by
  have h1 := Sec6.trans_eq_table hH (absorbState e) a c t y
  change T _ _ _ = _ at h1
  rw [h1] at hpos
  obtain ⟨J, -, hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  by_cases hc : ((G.discountInput Q).entry J).source = absorbState e ∧
      ((G.discountInput Q).entry J).action = a ∧ ((G.discountInput Q).entry J).signal = t ∧
      ((G.discountInput Q).entry J).target = y ∧ Sec6.entryRewards hH J = c
  · rcases discount_index_cases J with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨e', b, rfl⟩
    · rw [discountInput_entry_continue] at hc
      exact absurd hc.1 (by rw [live_ne_absorb']; exact id)
    · rw [discountInput_entry_absorb] at hc
      exact absurd hc.1 (by rw [live_ne_absorb']; exact id)
    · rw [discountInput_entry_loop, entryRewards_loop G game Q T s0 sg0 hRep hH] at hc
      have he : e' = e := (absorb_inj e' e).1 hc.1
      subst he
      exact ⟨hc.2.2.2.1.symm, hc.2.2.2.2.symm⟩
  · exact absurd (ite_eq_right hc) hJ

/-! ### One stage of the absorbing game read in `game` -/

/-- The original state behind a state of the absorbing game. -/
def base : Fin (states + entries) → Fin states :=
  Fin.addCases (fun v => v) (fun e => (G.entry e).target)

/-- A stage of the absorbing game read as a stage of `game`. -/
def proj (x : (hg game T s0 sg0).Step) : game.Step :=
  show (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) × Fin states from
    (x.1, x.2.1, x.2.2.1, base G x.2.2.2)

/-- A stage that ends in a live state. -/
abbrev IsLive (x : (hg game T s0 sg0).Step) : Prop := (x.2.2.2 : ℕ) < states

/-- The first `n` stages of a play are live. -/
def LiveTo (n : ℕ) (ω : ℕ → (hg game T s0 sg0).Step) : Prop := ∀ i < n, IsLive game T s0 sg0 (ω i)

instance (n : ℕ) (ω : ℕ → (hg game T s0 sg0).Step) : Decidable (LiveTo game T s0 sg0 n ω) := by
  unfold LiveTo; infer_instance

theorem liveTo_succ (n : ℕ) (ω : ℕ → (hg game T s0 sg0).Step) :
    LiveTo game T s0 sg0 (n + 1) ω ↔ LiveTo game T s0 sg0 n ω ∧ IsLive game T s0 sg0 (ω n) :=
  ⟨fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩, fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [h.1 i hi, h.2]⟩

theorem liveTo_zero (ω : ℕ → (hg game T s0 sg0).Step) : LiveTo game T s0 sg0 0 ω :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem liveTo_dep {n : ℕ} {ω ω' : ℕ → (hg game T s0 sg0).Step} (h : ∀ i < n, ω i = ω' i) :
    LiveTo game T s0 sg0 n ω ↔ LiveTo game T s0 sg0 n ω' :=
  forall₂_congr fun i hi => by rw [h i hi]

/-- **One live stage.** -/
theorem sum_step_live (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) (v : Fin states) (s : Fin k → Fin signals)
    (p : Fin k → PersonalPast (Fin actions) (Fin signals)) (f : game.Step → ℝ) :
    ∑ y, (hg game T s0 sg0).stepDistr ρ (liveState v) s p y *
        (if IsLive game T s0 sg0 y then f (proj G game T s0 sg0 y) else 0) =
      (1 - (discountHazard Q : ℝ)) * ∑ x, game.stepDistr ρ v s p x * f x := by
  simp only [Game.stepDistr_apply]
  change ∑ y : (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
      Fin (states + entries), _ = _ * ∑ x : (Fin k → Fin actions) × (Fin k → game.rewards) ×
      (Fin k → Fin signals) × Fin states, _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∀ e : Fin entries, ¬ IsLive game T s0 sg0
      (show (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
        Fin (states + entries) from (a, c, t, Fin.natAdd states e)) := by
    intro e; simp [IsLive]
  have h2 : ∀ v' : Fin states, IsLive game T s0 sg0
      (show (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
        Fin (states + entries) from (a, c, t, Fin.castAdd entries v')) := by
    intro v'; simp [IsLive]
  simp only [h1, h2, ite_true, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun v' _ => ?_
  simp only [Game.Step.act, Game.Step.reward, Game.Step.sig, Game.Step.state, proj, base,
    Fin.addCases_left]
  change _ * T (liveState v) a (c, t, liveState v') * _ = _
  rw [trans_live G game Q T s0 sg0 hv hRep hH]
  ring

/-- **One absorbing stage.** -/
theorem sum_step_absorb (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) (v : Fin states) (s : Fin k → Fin signals)
    (p : Fin k → PersonalPast (Fin actions) (Fin signals)) (f : game.Step → ℝ) :
    ∑ y, (hg game T s0 sg0).stepDistr ρ (liveState v) s p y *
        (if IsLive game T s0 sg0 y then 0 else f (proj G game T s0 sg0 y)) =
      (discountHazard Q : ℝ) * ∑ x, game.stepDistr ρ v s p x * f x := by
  simp only [Game.stepDistr_apply]
  change ∑ y : (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
      Fin (states + entries), _ = _ * ∑ x : (Fin k → Fin actions) × (Fin k → game.rewards) ×
      (Fin k → Fin signals) × Fin states, _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∀ e : Fin entries, ¬ IsLive game T s0 sg0
      (show (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
        Fin (states + entries) from (a, c, t, Fin.natAdd states e)) := by
    intro e; simp [IsLive]
  have h2 : ∀ v' : Fin states, IsLive game T s0 sg0
      (show (Fin k → Fin actions) × (Fin k → game.rewards) × (Fin k → Fin signals) ×
        Fin (states + entries) from (a, c, t, Fin.castAdd entries v')) := by
    intro v'; simp [IsLive]
  simp only [h1, h2, ite_true, ite_false, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [Game.Step.act, Game.Step.reward, Game.Step.sig, Game.Step.state, proj, base,
    Fin.addCases_right]
  have h3 := fun v' => sum_trans_absorb G game Q T s0 sg0 hv hRep hH v a c t v'
  set J := ∏ i, (ρ i (p i) (s i)).prob (a i)
  calc _ = ∑ e : Fin entries, ∑ v' : Fin states, (if (G.entry e).target = v' then
        J * T (liveState v) a (c, t, absorbState e) * f (a, c, t, v') else 0) :=
        Finset.sum_congr rfl fun e _ => by rw [Finset.sum_ite_eq]; simp
    _ = ∑ v' : Fin states, ∑ e : Fin entries, (if (G.entry e).target = v' then
        J * T (liveState v) a (c, t, absorbState e) * f (a, c, t, v') else 0) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun v' _ => ?_
      have := h3 v'
      change ∑ e, (if (G.entry e).target = v' then (T (liveState v) a).prob
        (c, t, absorbState e) else 0) = _ at this
      change _ = (discountHazard Q : ℝ) * (J * game.trans v a (c, t, v') * f (a, c, t, v'))
      rw [show (discountHazard Q : ℝ) * (J * game.trans v a (c, t, v') * f (a, c, t, v')) =
        J * ((discountHazard Q : ℝ) * game.trans v a (c, t, v')) * f (a, c, t, v') by ring,
        ← this, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp

/-! ### Plays of the absorbing game read in `game` -/

/-- A play of the absorbing game read in `game`. -/
def projPlay (ω : ℕ → (hg game T s0 sg0).Step) : ℕ → game.Step :=
  fun i => proj G game T s0 sg0 (ω i)

theorem live_eq (x : Fin (states + entries)) (h : (x : ℕ) < states) :
    x = liveState (base G x) := by
  have e : x = Fin.castAdd entries ⟨x, h⟩ := Fin.ext rfl
  rw [e, base, Fin.addCases_left]

theorem playSig_proj (hsig : sg0 = game.sig₀) (ω : ℕ → (hg game T s0 sg0).Step) :
    ∀ n, (hg game T s0 sg0).playSig ω n = game.playSig (projPlay G game T s0 sg0 ω) n
  | 0 => hsig
  | _ + 1 => rfl

theorem playPast_proj (hsig : sg0 = game.sig₀) (ω : ℕ → (hg game T s0 sg0).Step) :
    ∀ n, (hg game T s0 sg0).playPast ω n = game.playPast (projPlay G game T s0 sg0 ω) n
  | 0 => rfl
  | n + 1 => by
    funext j
    simp only [Game.playPast, playPast_proj hsig ω n, playSig_proj G game T s0 sg0 hsig ω n]
    rfl

theorem playState_proj (hs : s0 = liveState game.s₀) (ω : ℕ → (hg game T s0 sg0).Step) :
    ∀ n, (∀ i < n, IsLive game T s0 sg0 (ω i)) →
      (hg game T s0 sg0).playState ω n = liveState (game.playState (projPlay G game T s0 sg0 ω) n)
  | 0, _ => hs
  | n + 1, hl => live_eq G _ (hl n (by omega))

theorem projPlay_update (ω : ℕ → (hg game T s0 sg0).Step) (n : ℕ) (y : (hg game T s0 sg0).Step) :
    projPlay G game T s0 sg0 (Function.update ω n y) =
      Function.update (projPlay G game T s0 sg0 ω) n (proj G game T s0 sg0 y) := by
  funext i
  by_cases hi : i = n
  · subst hi; simp [projPlay]
  · simp [projPlay, Function.update_of_ne hi]

/-- **Live plays.** The absorbing game stays live for `n + 1` stages with probability
`(1-λ)^(n+1)`, and its live plays are distributed as the plays of `game`. -/
theorem live_transfer (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) :
    ∀ n (F : (ℕ → game.Step) → ℝ), (∀ ω ω', (∀ i ≤ n, ω i = ω' i) → F ω = F ω') →
      ∫ ω, (if LiveTo game T s0 sg0 (n + 1) ω then F (projPlay G game T s0 sg0 ω) else 0)
        ∂(hg game T s0 sg0).playMeasure ρ =
      (1 - (discountHazard Q : ℝ)) ^ (n + 1) * ∫ ω, F ω ∂game.playMeasure ρ := by
  have hs : s0 = liveState game.s₀ := by rw [hRep.1]; exact hH.1
  have hsig : sg0 = game.sig₀ := by rw [hRep.2.1]; exact hH.2.1
  intro n
  induction n with
  | zero =>
    intro F hF
    have e : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        (if LiveTo game T s0 sg0 (0 + 1) ω then F (projPlay G game T s0 sg0 ω) else 0) =
        (fun y => if IsLive game T s0 sg0 y then F (fun _ => proj G game T s0 sg0 y) else 0)
          (ω 0) := by
      intro ω
      beta_reduce
      have h1 : LiveTo game T s0 sg0 (0 + 1) ω ↔ IsLive game T s0 sg0 (ω 0) := by
        rw [liveTo_succ]; exact ⟨fun h => h.2, fun h => ⟨liveTo_zero game T s0 sg0 ω, h⟩⟩
      by_cases hl : IsLive game T s0 sg0 (ω 0)
      · rw [ite_eq_left (h1.2 hl), ite_eq_left hl]
        exact hF _ _ fun i hi => by rw [Nat.le_zero.1 hi]; rfl
      · rw [ite_eq_right (fun h => hl (h1.1 h)), ite_eq_right hl]
    refine (integral_congr_ae (ae_of_all _ e)).trans
      ((play_integral_zero (hg game T s0 sg0) ρ (fun y => if IsLive game T s0 sg0 y then
        F (fun _ => proj G game T s0 sg0 y) else 0)).trans ?_)
    have e2 : ∀ ω : ℕ → game.Step, F ω = (fun x => F (fun _ => x)) (ω 0) := fun ω =>
      hF _ _ fun i hi => by rw [Nat.le_zero.1 hi]
    rw [integral_congr_ae (ae_of_all _ e2), play_integral_zero game ρ (fun x => F fun _ => x)]
    rw [show (hg game T s0 sg0).s₀ = liveState game.s₀ from hs,
      show (hg game T s0 sg0).sig₀ = game.sig₀ from hsig,
      sum_step_live G game Q T s0 sg0 hv hRep hH ρ game.s₀ game.sig₀ (fun _ => [])
        (fun x => F fun _ => x), zero_add, pow_one]
  | succ n ih =>
    intro F hF
    -- the next-stage function in `game`
    set H : (ℕ → game.Step) → ℝ := fun ω' => ∑ x, game.stepDistr ρ (game.playState ω' (n + 1))
      (game.playSig ω' (n + 1)) (game.playPast ω' (n + 1)) x *
        F (Function.update ω' (n + 1) x) with hHdef
    have hFupd : ∀ ω ω' : ℕ → game.Step, (∀ i ≤ n, ω i = ω' i) → ∀ x,
        F (Function.update ω (n + 1) x) = F (Function.update ω' (n + 1) x) := by
      intro ω ω' h x
      refine hF _ _ fun i hi => ?_
      by_cases hin : i = n + 1
      · subst hin; simp
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]; exact h i (by omega)
    have hHdep : ∀ ω ω' : ℕ → game.Step, (∀ i ≤ n, ω i = ω' i) → H ω = H ω' := by
      intro ω ω' h
      have h' : ∀ i < n + 1, ω i = ω' i := fun i hi => h i (by omega)
      simp only [hHdef, game.playState_congr h', game.playSig_congr h', game.playPast_congr h',
        hFupd ω ω' h]
    have hH_int : ∫ ω, H ω ∂game.playMeasure ρ = ∫ ω, F ω ∂game.playMeasure ρ := by
      have := play_integral_succ game ρ n (fun ω x => F (Function.update ω (n + 1) x))
        (fun ω ω' x h => hFupd ω ω' h x)
      simp only [Function.update_eq_self] at this
      exact this.symm
    -- the integrand as a function of the prefix and the next stage
    set Gf : (ℕ → (hg game T s0 sg0).Step) → (hg game T s0 sg0).Step → ℝ := fun ω y =>
      if LiveTo game T s0 sg0 (n + 1) ω then
        (if IsLive game T s0 sg0 y then F (projPlay G game T s0 sg0 (Function.update ω (n + 1) y)) else 0) else 0
      with hGf
    have hGfdep : ∀ ω ω' y, (∀ i ≤ n, ω i = ω' i) → Gf ω y = Gf ω' y := by
      intro ω ω' y h
      have hl := liveTo_dep game T s0 sg0 (fun i hi => h i (by omega) : ∀ i < n + 1, ω i = ω' i)
      have hF' : F (projPlay G game T s0 sg0 (Function.update ω (n + 1) y)) = F (projPlay G game T s0 sg0 (Function.update ω' (n + 1) y)) := by
        rw [projPlay_update, projPlay_update]
        exact hFupd (projPlay G game T s0 sg0 ω) (projPlay G game T s0 sg0 ω') (fun i hi => by simp only [projPlay, h i hi]) _
      simp only [hGf]
      by_cases h1 : LiveTo game T s0 sg0 (n + 1) ω
      · rw [ite_eq_left h1, ite_eq_left (hl.1 h1), hF']
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hl.2 h))]
    have e1 : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        (if LiveTo game T s0 sg0 (n + 1 + 1) ω then F (projPlay G game T s0 sg0 ω) else 0) = Gf ω (ω (n + 1)) := by
      intro ω
      have := liveTo_succ game T s0 sg0 (n + 1) ω
      simp only [hGf, Function.update_eq_self]
      by_cases h1 : LiveTo game T s0 sg0 (n + 1) ω <;> by_cases h2 : IsLive game T s0 sg0 (ω (n + 1))
        <;> simp [h1, h2, this]
    have e2 : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        ∑ y, (hg game T s0 sg0).stepDistr ρ ((hg game T s0 sg0).playState ω (n + 1))
          ((hg game T s0 sg0).playSig ω (n + 1)) ((hg game T s0 sg0).playPast ω (n + 1)) y *
            Gf ω y =
        if LiveTo game T s0 sg0 (n + 1) ω then (1 - (discountHazard Q : ℝ)) * H (projPlay G game T s0 sg0 ω) else 0 := by
      intro ω
      by_cases hl : LiveTo game T s0 sg0 (n + 1) ω
      · simp only [hGf, ite_eq_left hl, projPlay_update]
        rw [playState_proj G game T s0 sg0 (by rw [hRep.1]; exact hH.1) ω (n + 1) hl,
          playSig_proj G game T s0 sg0 hsig, playPast_proj G game T s0 sg0 hsig,
          sum_step_live G game Q T s0 sg0 hv hRep hH ρ _ _ _ (fun x => F (Function.update (projPlay G game T s0 sg0 ω) (n + 1) x))]
      · simp [hGf, hl]
    rw [integral_congr_ae (ae_of_all _ e1),
      play_integral_succ (hg game T s0 sg0) ρ n Gf hGfdep, integral_congr_ae (ae_of_all _ e2)]
    have hih := ih (fun ω' => (1 - (discountHazard Q : ℝ)) * H ω') (fun ω ω' h => by
      simp only [hHdep ω ω' h])
    rw [hih, integral_const_mul, hH_int]
    ring

/-- **Absorption at stage `n`.** The absorbing game is first absorbed at stage `n` with
probability `λ(1-λ)^n`, and the stages up to `n` are then distributed as the plays of `game`. -/
theorem absorb_transfer (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) (n : ℕ) (F : (ℕ → game.Step) → ℝ)
    (hF : ∀ ω ω', (∀ i ≤ n, ω i = ω' i) → F ω = F ω') :
    ∫ ω, (if LiveTo game T s0 sg0 n ω ∧ ¬ IsLive game T s0 sg0 (ω n) then
        F (projPlay G game T s0 sg0 ω) else 0) ∂(hg game T s0 sg0).playMeasure ρ =
      (discountHazard Q : ℝ) * (1 - (discountHazard Q : ℝ)) ^ n * ∫ ω, F ω ∂game.playMeasure ρ := by
  have hs : s0 = liveState game.s₀ := by rw [hRep.1]; exact hH.1
  have hsig : sg0 = game.sig₀ := by rw [hRep.2.1]; exact hH.2.1
  cases n with
  | zero =>
    have e : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        (if LiveTo game T s0 sg0 0 ω ∧ ¬ IsLive game T s0 sg0 (ω 0) then
          F (projPlay G game T s0 sg0 ω) else 0) =
        (fun y => if IsLive game T s0 sg0 y then 0 else F (fun _ => proj G game T s0 sg0 y))
          (ω 0) := by
      intro ω
      beta_reduce
      by_cases hl : IsLive game T s0 sg0 (ω 0)
      · rw [ite_eq_right (fun h => h.2 hl), ite_eq_left hl]
      · rw [ite_eq_left ⟨liveTo_zero game T s0 sg0 ω, hl⟩, ite_eq_right hl]
        exact hF _ _ fun i hi => by rw [Nat.le_zero.1 hi]; rfl
    refine (integral_congr_ae (ae_of_all _ e)).trans
      ((play_integral_zero (hg game T s0 sg0) ρ (fun y => if IsLive game T s0 sg0 y then 0 else
        F (fun _ => proj G game T s0 sg0 y))).trans ?_)
    have e2 : ∀ ω : ℕ → game.Step, F ω = (fun x => F (fun _ => x)) (ω 0) := fun ω =>
      hF _ _ fun i hi => by rw [Nat.le_zero.1 hi]
    rw [integral_congr_ae (ae_of_all _ e2), play_integral_zero game ρ (fun x => F fun _ => x)]
    rw [show (hg game T s0 sg0).s₀ = liveState game.s₀ from hs,
      show (hg game T s0 sg0).sig₀ = game.sig₀ from hsig,
      sum_step_absorb G game Q T s0 sg0 hv hRep hH ρ game.s₀ game.sig₀ (fun _ => [])
        (fun x => F fun _ => x), pow_zero, mul_one]
  | succ n =>
    set H : (ℕ → game.Step) → ℝ := fun ω' => ∑ x, game.stepDistr ρ (game.playState ω' (n + 1))
      (game.playSig ω' (n + 1)) (game.playPast ω' (n + 1)) x *
        F (Function.update ω' (n + 1) x) with hHdef
    have hFupd : ∀ ω ω' : ℕ → game.Step, (∀ i ≤ n, ω i = ω' i) → ∀ x,
        F (Function.update ω (n + 1) x) = F (Function.update ω' (n + 1) x) := by
      intro ω ω' h x
      refine hF _ _ fun i hi => ?_
      by_cases hin : i = n + 1
      · subst hin; simp
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]; exact h i (by omega)
    have hHdep : ∀ ω ω' : ℕ → game.Step, (∀ i ≤ n, ω i = ω' i) → H ω = H ω' := by
      intro ω ω' h
      have h' : ∀ i < n + 1, ω i = ω' i := fun i hi => h i (by omega)
      simp only [hHdef, game.playState_congr h', game.playSig_congr h', game.playPast_congr h',
        hFupd ω ω' h]
    have hH_int : ∫ ω, H ω ∂game.playMeasure ρ = ∫ ω, F ω ∂game.playMeasure ρ := by
      have := play_integral_succ game ρ n (fun ω x => F (Function.update ω (n + 1) x))
        (fun ω ω' x h => hFupd ω ω' h x)
      simp only [Function.update_eq_self] at this
      exact this.symm
    set Gf : (ℕ → (hg game T s0 sg0).Step) → (hg game T s0 sg0).Step → ℝ := fun ω y =>
      if LiveTo game T s0 sg0 (n + 1) ω then
        (if IsLive game T s0 sg0 y then 0 else
          F (projPlay G game T s0 sg0 (Function.update ω (n + 1) y))) else 0
      with hGf
    have hGfdep : ∀ ω ω' y, (∀ i ≤ n, ω i = ω' i) → Gf ω y = Gf ω' y := by
      intro ω ω' y h
      have hl := liveTo_dep game T s0 sg0 (fun i hi => h i (by omega) : ∀ i < n + 1, ω i = ω' i)
      have hF' : F (projPlay G game T s0 sg0 (Function.update ω (n + 1) y)) =
          F (projPlay G game T s0 sg0 (Function.update ω' (n + 1) y)) := by
        rw [projPlay_update, projPlay_update]
        exact hFupd _ _ (fun i hi => by simp only [projPlay, h i hi]) _
      simp only [hGf]
      by_cases h1 : LiveTo game T s0 sg0 (n + 1) ω
      · rw [ite_eq_left h1, ite_eq_left (hl.1 h1), hF']
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hl.2 h))]
    have e1 : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        (if LiveTo game T s0 sg0 (n + 1) ω ∧ ¬ IsLive game T s0 sg0 (ω (n + 1)) then
          F (projPlay G game T s0 sg0 ω) else 0) = Gf ω (ω (n + 1)) := by
      intro ω
      simp only [hGf, Function.update_eq_self]
      by_cases h1 : LiveTo game T s0 sg0 (n + 1) ω <;> by_cases h2 : IsLive game T s0 sg0 (ω (n + 1))
        <;> simp [h1, h2]
    have e2 : ∀ ω : ℕ → (hg game T s0 sg0).Step,
        ∑ y, (hg game T s0 sg0).stepDistr ρ ((hg game T s0 sg0).playState ω (n + 1))
          ((hg game T s0 sg0).playSig ω (n + 1)) ((hg game T s0 sg0).playPast ω (n + 1)) y *
            Gf ω y =
        if LiveTo game T s0 sg0 (n + 1) ω then
          (discountHazard Q : ℝ) * H (projPlay G game T s0 sg0 ω) else 0 := by
      intro ω
      by_cases hl : LiveTo game T s0 sg0 (n + 1) ω
      · simp only [hGf, ite_eq_left hl, projPlay_update]
        rw [playState_proj G game T s0 sg0 hs ω (n + 1) hl,
          playSig_proj G game T s0 sg0 hsig, playPast_proj G game T s0 sg0 hsig,
          sum_step_absorb G game Q T s0 sg0 hv hRep hH ρ _ _ _
            (fun x => F (Function.update (projPlay G game T s0 sg0 ω) (n + 1) x))]
      · simp [hGf, hl]
    rw [integral_congr_ae (ae_of_all _ e1),
      play_integral_succ (hg game T s0 sg0) ρ n Gf hGfdep, integral_congr_ae (ae_of_all _ e2)]
    have hih := live_transfer G game Q T s0 sg0 hv hRep hH ρ n
      (fun ω' => (discountHazard Q : ℝ) * H ω') (fun ω ω' h => by simp only [hHdep ω ω' h])
    rw [hih, integral_const_mul, hH_int]
    ring

/-! ### Almost sure absorption and the payoff -/

/-- First absorption at stage `m`. -/
def FirstAbs (m : ℕ) (ω : ℕ → (hg game T s0 sg0).Step) : Prop :=
  LiveTo game T s0 sg0 m ω ∧ ¬ IsLive game T s0 sg0 (ω m)

instance (m : ℕ) (ω : ℕ → (hg game T s0 sg0).Step) : Decidable (FirstAbs game T s0 sg0 m ω) := by
  unfold FirstAbs; infer_instance

theorem firstAbs_unique {m m' : ℕ} {ω : ℕ → (hg game T s0 sg0).Step}
    (h : FirstAbs game T s0 sg0 m ω) (h' : FirstAbs game T s0 sg0 m' ω) : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd (h'.1 m hlt) h.2
  · exact heq
  · exact absurd (h.1 m' hgt) h'.2

theorem absorb_eq (x : Fin (states + entries)) (h : ¬ (x : ℕ) < states) :
    ∃ e : Fin entries, x = absorbState e :=
  ⟨⟨x - states, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The absorbing game is absorbed almost surely. -/
theorem ae_absorbed (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) :
    ∀ᵐ ω ∂(hg game T s0 sg0).playMeasure ρ, ∃ m, FirstAbs game T s0 sg0 m ω := by
  set μ := (hg game T s0 sg0).playMeasure ρ
  set lam : ℝ := (discountHazard Q : ℝ)
  have hl0 : 0 < lam := Rat.cast_pos.mpr (discountHazard_pos Q)
  have hl1 : lam < 1 := by
    have : (discountHazard Q : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr (discountHazard_lt_one Q)
    simpa using this
  rw [ae_iff]
  set N := {ω : ℕ → (hg game T s0 sg0).Step | ¬ ∃ m, FirstAbs game T s0 sg0 m ω}
  have hsub : ∀ n, N ⊆ {ω | LiveTo game T s0 sg0 (n + 1) ω} := by
    intro n ω hω
    simp only [N, Set.mem_ofPred_eq, not_exists, FirstAbs, not_and, not_not] at hω ⊢
    induction n with
    | zero => exact (liveTo_succ game T s0 sg0 0 ω).2 ⟨liveTo_zero game T s0 sg0 ω,
        hω 0 (liveTo_zero game T s0 sg0 ω)⟩
    | succ n ih => exact (liveTo_succ game T s0 sg0 (n + 1) ω).2 ⟨ih, hω _ ih⟩
  have hreal : ∀ n, μ.real {ω | LiveTo game T s0 sg0 (n + 1) ω} = (1 - lam) ^ (n + 1) := by
    intro n
    have hS : MeasurableSet {ω : ℕ → (hg game T s0 sg0).Step | LiveTo game T s0 sg0 (n + 1) ω} :=
      Game.measurableSet_of_dep n fun ω ω' h =>
        liveTo_dep game T s0 sg0 fun i hi => h i (by omega)
    have h1 := live_transfer G game Q T s0 sg0 hv hRep hH ρ n (fun _ => 1) (fun _ _ _ => rfl)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    rw [← h1, ← integral_indicator_one hS]
    congr 1; funext ω
    simp [Set.indicator_apply]
  have hle : ∀ n, μ.real N ≤ (1 - lam) ^ (n + 1) := fun n =>
    (measureReal_mono (hsub n)).trans (hreal n).le
  have hlim : Tendsto (fun n : ℕ => (1 - lam) ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  have h0 : μ.real N ≤ 0 := ge_of_tendsto' hlim hle
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

/-- After absorption the state and the rewards are frozen. -/
theorem ae_frozen (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) :
    ∀ᵐ ω ∂(hg game T s0 sg0).playMeasure ρ, ∀ t (e : Fin entries),
      (ω t).2.2.2 = absorbState e →
        (ω t).2.1 = Sec6.entryRewards hRep e ∧ (ω (t + 1)).2.2.2 = absorbState e := by
  filter_upwards [ae_trans_pos (hg game T s0 sg0) ρ] with ω hω t e he
  constructor
  · have hp := hω t
    change 0 < T ((hg game T s0 sg0).playState ω t) (ω t).1 ((ω t).2.1, (ω t).2.2.1, (ω t).2.2.2)
      at hp
    rw [he] at hp
    by_cases hlv : ((hg game T s0 sg0).playState ω t : ℕ) < states
    · rw [live_eq G _ hlv, trans_absorb G game Q T s0 sg0 hv hRep hH] at hp
      split_ifs at hp with hc
      · exact hc.2.2.2.symm
      · exact absurd hp (lt_irrefl 0)
    · obtain ⟨e', he'⟩ := absorb_eq _ hlv
      rw [he'] at hp
      obtain ⟨h1, h2⟩ := trans_from_absorb G game Q T s0 sg0 hRep hH e' _ _ _ _ hp
      have : e = e' := (absorb_inj e e').1 h1
      subst this
      exact h2
  · have hp := hω (t + 1)
    change 0 < T ((ω t).2.2.2) (ω (t + 1)).1
      ((ω (t + 1)).2.1, (ω (t + 1)).2.2.1, (ω (t + 1)).2.2.2) at hp
    rw [he] at hp
    exact (trans_from_absorb G game Q T s0 sg0 hRep hH e _ _ _ _ hp).1

/-- Mean payoff of a play first absorbed at stage `m`. -/
theorem LMP_of_firstAbs (hRep : G.Represents game) (ω : ℕ → (hg game T s0 sg0).Step)
    (hfr : ∀ t (e : Fin entries), (ω t).2.2.2 = absorbState e →
      (ω t).2.1 = Sec6.entryRewards hRep e ∧ (ω (t + 1)).2.2.2 = absorbState e)
    {m : ℕ} (hm : FirstAbs game T s0 sg0 m ω) (j : Fin k) :
    (hg game T s0 sg0).LMP j ω = (((ω m).2.1 j : ℚ) : ℝ) := by
  obtain ⟨e, he⟩ := absorb_eq _ hm.2
  have hconst : ∀ t, m ≤ t → (ω t).2.2.2 = absorbState e ∧ (ω t).2.1 = (ω m).2.1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨he, rfl⟩
    | succ t ht ih =>
      have h1 := (hfr t e ih.1).2
      refine ⟨h1, ?_⟩
      rw [(hfr (t + 1) e h1).1, ← ih.2, (hfr t e ih.1).1]
  have hu : Tendsto (fun i => ((((ω i).reward j : ℚ)) : ℝ)) atTop (𝓝 (((ω m).2.1 j : ℚ) : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun t ht => by
      simp only [Game.Step.reward, (hconst t ht).2]⟩)
  unfold Game.LMP Game.playAverageReward
  exact (hu.cesaro.congr fun N => by rw [div_eq_inv_mul]).liminf_eq

/-- **Payoff of the absorbing game**, for the game with the reward set of `game`. -/
theorem playPayoff_hg (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents (hg game T s0 sg0))
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) (j : Fin k) :
    (hg game T s0 sg0).playPayoff ρ j =
      game.playExpectedObjective (discPlay game (discountHazard Q) j) ρ := by
  set μ := (hg game T s0 sg0).playMeasure ρ with hμ
  set ν := game.playMeasure ρ with hν
  set lam : ℝ := (discountHazard Q : ℝ) with hlam
  have hl0 : 0 < lam := Rat.cast_pos.mpr (discountHazard_pos Q)
  have hl1 : lam < 1 := by
    have : (discountHazard Q : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr (discountHazard_lt_one Q)
    simpa using this
  have hne : Nonempty (hg game T s0 sg0).Step :=
    FMS.Sec8.Traj.nonempty_of_distr ((hg game T s0 sg0).stepDistr ρ s0 sg0 (fun _ => []))
  set r : ℕ → (ℕ → game.Step) → ℝ := fun m ω => (((ω m).reward j : ℚ) : ℝ) with hr
  set f : ℕ → (ℕ → (hg game T s0 sg0).Step) → ℝ := fun m ω =>
    if FirstAbs game T s0 sg0 m ω then (((ω m).2.1 j : ℚ) : ℝ) else 0 with hf
  set B := rewardBd game
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrB : ∀ m ω, |r m ω| ≤ B := fun m ω => abs_le_rewardBd game _ ((ω m).reward j).2
  have hr_meas : ∀ m, Measurable (r m) := fun m =>
    (measurable_of_countable (fun x : game.Step => (((x.reward j : ℚ)) : ℝ))).comp
      (measurable_pi_apply m)
  have hr_int : ∀ m, Integrable (r m) ν := fun m =>
    Integrable.of_bound (hr_meas m).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hrB m ω)
  have hf_dep : ∀ m ω ω', (∀ i ≤ m, ω i = ω' i) → f m ω = f m ω' := by
    intro m ω ω' h
    have h1 : FirstAbs game T s0 sg0 m ω ↔ FirstAbs game T s0 sg0 m ω' := by
      unfold FirstAbs
      rw [liveTo_dep game T s0 sg0 fun i hi => h i hi.le, h m le_rfl]
    simp only [hf, h1, h m le_rfl]
  have hf_meas : ∀ m, Measurable (f m) := fun m =>
    FMS.MarkovChain.measurable_of_dep (hf_dep m) (Classical.choice hne)
  have hfB : ∀ m ω, |f m ω| ≤ B := by
    intro m ω
    simp only [hf]
    split_ifs
    · exact abs_le_rewardBd game _ ((ω m).2.1 j).2
    · simpa using hB0
  have hf_int : ∀ m, Integrable (f m) μ := fun m =>
    Integrable.of_bound (hf_meas m).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfB m ω)
  have hf_eq : ∀ m, ∫ ω, f m ω ∂μ = lam * (1 - lam) ^ m * ∫ ω, r m ω ∂ν := fun m =>
    absorb_transfer G game Q T s0 sg0 hv hRep hH ρ m (r m) (fun ω ω' h => by
      simp only [hr, h m le_rfl])
  have hfn_eq : ∀ m, ∫ ω, ‖f m ω‖ ∂μ = lam * (1 - lam) ^ m * ∫ ω, |r m ω| ∂ν := by
    intro m
    have := absorb_transfer G game Q T s0 sg0 hv hRep hH ρ m (fun ω => |r m ω|)
      (fun ω ω' h => by simp only [hr, h m le_rfl])
    rw [← this]
    congr 1; funext ω
    simp only [hf, Real.norm_eq_abs]
    by_cases h : FirstAbs game T s0 sg0 m ω
    · rw [ite_eq_left h, ite_eq_left (show LiveTo game T s0 sg0 m ω ∧ ¬ IsLive game T s0 sg0 (ω m) from h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ (LiveTo game T s0 sg0 m ω ∧ ¬ IsLive game T s0 sg0 (ω m))
        from h), abs_zero]
  have hrabs : ∀ m, ∫ ω, |r m ω| ∂ν ≤ B := by
    intro m
    calc ∫ ω, |r m ω| ∂ν ≤ ∫ _ω, B ∂ν :=
          integral_mono (hr_int m).abs (integrable_const B) fun ω => hrB m ω
      _ = B := by simp
  have hgeo := (hasSum_weights hl0 hl1).mul_right B
  have hsum_f : Summable fun m => ∫ ω, ‖f m ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) hgeo.summable
    rw [hfn_eq m]
    exact mul_le_mul_of_nonneg_left (hrabs m) (weight_nonneg hl0 hl1 m)
  have hae : (hg game T s0 sg0).LMP j =ᵐ[μ] fun ω => ∑' m, f m ω := by
    filter_upwards [ae_absorbed G game Q T s0 sg0 hv hRep hH ρ,
      ae_frozen G game Q T s0 sg0 hv hRep hH ρ] with ω ha hfr
    obtain ⟨m, hm⟩ := ha
    rw [tsum_eq_single m (fun m' hm' => by
      simp only [hf]; rw [ite_eq_right (fun h => hm' (firstAbs_unique game T s0 sg0 h hm))])]
    simp only [hf, ite_eq_left hm]
    exact LMP_of_firstAbs G game T s0 sg0 hRep ω hfr hm j
  unfold Game.playPayoff Game.playExpectedObjective
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm hf_int hsum_f]
  simp_rw [hf_eq]
  -- the discounted side
  have hF_int : ∀ m, Integrable (fun ω => lam * (1 - lam) ^ m * r m ω) ν := fun m =>
    (hr_int m).const_mul _
  have hF_sum : Summable fun m => ∫ ω, ‖lam * (1 - lam) ^ m * r m ω‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) hgeo.summable
    have e : ∀ ω, ‖lam * (1 - lam) ^ m * r m ω‖ = lam * (1 - lam) ^ m * |r m ω| := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hl0 hl1 m)]
    simp only [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrabs m) (weight_nonneg hl0 hl1 m)
  unfold discPlay
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun m => ?_
  rw [integral_const_mul]

end Absorb

/-- **Payoff of the absorbing game.** For every behavioural profile, the expected mean payoff
in the represented absorbing game `h` is the expected normalised `λ`-discounted reward in the
original game. -/
theorem discount_playPayoff (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (h : Game k (Fin (states + entries)) (Fin actions) (Fin signals)) (Q : ℕ)
    (hv : G.Valid) (hRep : G.Represents game) (hH : (G.discountInput Q).Represents h)
    (ρ : HistoryProfile k (Fin actions) (Fin signals)) (j : Fin k) :
    h.playPayoff ρ j = game.playExpectedObjective (discPlay game (discountHazard Q) j) ρ := by
  obtain ⟨R, T, s0, sg0⟩ := h
  have hR : R = game.rewards := by
    ext q
    rw [hH.2.2.1 q, hRep.2.2.1 q]
    rfl
  subst hR
  exact playPayoff_hg G game Q T s0 sg0 hv hRep hH ρ j

/-- Size of the absorbing game for two players: polynomial in the size of `G` and in `Q`. -/
theorem gameSize_discountInput_le' (G : GameInput 2 states actions signals rewards entries)
    (Q : ℕ) : (G.discountInput Q).gameSize + 1 ≤ 1024 * (G.gameSize + Q + 1) ^ 6 := by
  have h := G.gameSize_discountInput_le Q
  obtain ⟨hs, ha, hsg, hr, he, hp, -⟩ := G.dims_le_gameSize
  set g := G.gameSize
  set X := g + Q + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hgX : g ≤ X := by omega
  have hQX : Q ≤ X := by omega
  have hX3 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) _
  have hDE : discountEntries 2 actions entries ≤ 3 * X ^ 3 := by
    have : entries * actions ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have e : X * X ^ 2 = X ^ 3 := by ring
    unfold discountEntries; omega
  have hf1 : 1 + rewards + discountEntries 2 actions entries ≤ 5 * X ^ 3 := by omega
  have hf2 : 4 + (states + entries) + actions + signals + rewards + discountEntries 2 actions entries +
      G.precision + g + (2 * g + Q + 3) ≤ 30 * X ^ 3 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hf1) hf2
  have e : 5 * (5 * X ^ 3) * (30 * X ^ 3) = 750 * X ^ 6 := by ring
  have h6 : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ hX1
  have e5 : (2 + 3 : ℕ) = 5 := rfl
  rw [e5] at h
  omega

end FMS.Sec8.ZeroSum

end
