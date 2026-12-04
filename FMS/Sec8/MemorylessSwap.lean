module

public import FMS.Sec7.MainTwo
public import FMS.Sec6.ElimInit
public import FMS.Sec6.ChainTransport
public import FMS.Sec2.MeanPayoff
public import FMS.Defs.Applications.RewardInput

/-!
# Swapping the two players of an encoded game (Corollary 8.7(2))

The proof of Corollary 8.7(2) runs the threshold search "for the requested player; the
minimiser is symmetric". Lemma 7.5 (`lemma_7_5_achieve`) is stated for player 1
only, so the minimiser's rounding step is obtained from it on the encoded game with the two
players exchanged.

* `GameInput.swapPlayers`: every action, reward and signal vector of the outcome table, and the
  initial signal vector, read with the players exchanged (`swapIdx = ![1, 0]`). Probabilities,
  rewards and sizes are unchanged (`probability_swap`, `inputSize_swap`).
* `payoff_swap`: if `G` represents `game` and `G.swapPlayers` represents `gs`, then
  `gs.payoff (σ ∘ swapIdx) j = game.payoff σ (swapIdx j)` (an injective map of induced chains,
  `Sec6.expectedMPR_map`).
* `small_candidates_min`: the minimiser version of Lemma 7.5 for memory bound one.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS FMS.FOR.ExFOR FMS.Sec6

/-- The exchange of the two players. -/
def swapIdx : Fin 2 → Fin 2 := ![1, 0]

@[simp] theorem swapIdx_zero : swapIdx 0 = 1 := rfl
@[simp] theorem swapIdx_one : swapIdx 1 = 0 := rfl

@[simp] theorem swapIdx_swapIdx (i : Fin 2) : swapIdx (swapIdx i) = i := by
  fin_cases i <;> rfl

theorem comp_swap_inj {X : Type*} {f g : Fin 2 → X} (h : (fun i => f (swapIdx i)) = fun i => g (swapIdx i)) :
    f = g := by
  funext i
  have := congrFun h (swapIdx i)
  simpa using this

theorem comp_swap_iff {X : Type*} {f g : Fin 2 → X} :
    ((fun i => f (swapIdx i)) = fun i => g (swapIdx i)) ↔ f = g :=
  ⟨comp_swap_inj, fun h => by rw [h]⟩

variable {states actions signals rewards entries : ℕ}

/-- The encoded game with the two players exchanged. -/
def swapPlayers (G : GameInput 2 states actions signals rewards entries) :
    GameInput 2 states actions signals rewards entries where
  precision := G.precision
  initial := G.initial
  initialSignal := fun i => G.initialSignal (swapIdx i)
  reward := G.reward
  entry := fun t =>
    { source := (G.entry t).source
      action := fun i => (G.entry t).action (swapIdx i)
      reward := fun i => (G.entry t).reward (swapIdx i)
      signal := fun i => (G.entry t).signal (swapIdx i)
      target := (G.entry t).target
      coeff := (G.entry t).coeff }

variable (G : GameInput 2 states actions signals rewards entries)

theorem rowMass_swap (v : Fin states) (a : Fin 2 → Fin actions) :
    (swapPlayers G).rowMass v a = G.rowMass v (fun i => a (swapIdx i)) := by
  rw [GameInput.rowMass_eq_sum_ite, GameInput.rowMass_eq_sum_ite]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : ((fun i => (G.entry t).action (swapIdx i)) = a) ↔
      (G.entry t).action = fun i => a (swapIdx i) := by
    rw [← comp_swap_iff (f := (G.entry t).action)]
    simp
  simp only [swapPlayers, this]

theorem probability_swap (t : Fin entries) : (swapPlayers G).probability t = G.probability t := by
  unfold GameInput.probability
  simp only
  rw [rowMass_swap]
  simp only [swapPlayers, swapIdx_swapIdx]

theorem valid_swap (hv : G.Valid) : (swapPlayers G).Valid := by
  refine ⟨hv.1, fun v a => by rw [rowMass_swap]; exact hv.2.1 _ _, ?_, hv.2.2.2⟩
  intro t t' h
  apply hv.2.2.1
  simp only [swapPlayers, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, comp_swap_inj h2, comp_swap_inj h3, comp_swap_inj h4, h5⟩

theorem gameSize_swap : (swapPlayers G).gameSize = G.gameSize := rfl

theorem inputSize_swap {extra : ℕ} (b : Fin 2 → ℕ) (numbers : Fin extra → InputNumber) :
    (swapPlayers G).inputSize b numbers = G.inputSize b numbers := rfl

theorem binary_swap (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) :
    ∀ r, ∃ q, (swapPlayers G).reward r = InputNumber.binary q := hrew

variable {G}
variable {game gs : Game 2 (Fin states) (Fin actions) (Fin signals)}

/-- The swapped profile. -/
def swapProfile (σ : FMProfile 2 (Fin actions) (Fin signals)) : FMProfile 2 (Fin actions) (Fin signals) :=
  fun j => σ (swapIdx j)

theorem swapProfile_pair (a b : FMStrategy (Fin actions) (Fin signals)) :
    swapProfile ![a, b] = ![b, a] := by
  funext j; fin_cases j <;> rfl

theorem jointProb_swap (σ : FMProfile 2 (Fin actions) (Fin signals))
    (m m' : (j : Fin 2) → (σ j).Mem) (s : Fin 2 → Fin signals) (a : Fin 2 → Fin actions) :
    Game.jointProb (swapProfile σ) (fun j => m (swapIdx j)) (fun j => s (swapIdx j))
      (fun j => a (swapIdx j)) (fun j => m' (swapIdx j)) = Game.jointProb σ m s a m' := by
  unfold Game.jointProb
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [swapProfile, swapIdx_zero, swapIdx_one]
  ring

/-- **Payoffs of the swapped game.** -/
theorem payoff_swap (hRep : G.Represents game) (hRs : (swapPlayers G).Represents gs)
    (σ : FMProfile 2 (Fin actions) (Fin signals)) (j : Fin 2) :
    gs.payoff (swapProfile σ) j = game.payoff σ (swapIdx j) := by
  classical
  let F : game.InducedState σ → gs.InducedState (swapProfile σ) :=
    fun X => (X.1, fun j => X.2.1 (swapIdx j), fun j => X.2.2 (swapIdx j))
  have hF : Function.Injective F := by
    intro X Y h
    have h1 : X.1 = Y.1 := congrArg (fun Z : gs.InducedState (swapProfile σ) => Z.1) h
    have h2 : ∀ j, X.2.1 (swapIdx j) = Y.2.1 (swapIdx j) := fun j =>
      congrFun (congrArg (fun Z : gs.InducedState (swapProfile σ) => Z.2.1) h) j
    have h3 : (fun j => X.2.2 (swapIdx j)) = fun j => Y.2.2 (swapIdx j) :=
      congrArg (fun Z : gs.InducedState (swapProfile σ) => Z.2.2) h
    refine Prod.ext h1 (Prod.ext ?_ (comp_swap_inj h3))
    funext i
    fin_cases i
    · exact h2 1
    · exact h2 0
  have hcond : ∀ (t : Fin entries) (X Y : game.InducedState σ),
      ((swapPlayers G).entry t).source = (F X).1 ∧ ((swapPlayers G).entry t).target = (F Y).1 ∧
        ((swapPlayers G).entry t).signal = (F Y).2.2 ↔
      (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧ (G.entry t).signal = Y.2.2 := by
    intro t X Y
    simp only [swapPlayers, F]
    rw [comp_swap_iff]
  have hP : ∀ X Y, gs.inducedProb (swapProfile σ) (F X) (F Y) = game.inducedProb σ X Y := by
    intro X Y
    rw [inducedProb_eq_table hRs (swapProfile σ) (F X) (F Y), inducedProb_eq_table hRep σ X Y]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
        (G.entry t).signal = Y.2.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcond t X Y).2 hc)), ite_eq_left_of_eq_true _ _ (eq_true hc), probability_swap]
      congr 1
      exact jointProb_swap σ X.2.1 Y.2.1 X.2.2 (G.entry t).action
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc ((hcond t X Y).1 h))), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  have hM : ∀ X Y, gs.inducedRewardMass (swapProfile σ) j (F X) (F Y) =
      game.inducedRewardMass σ (swapIdx j) X Y := by
    intro X Y
    rw [inducedRewardMass_eq_table hRs (swapProfile σ) j (F X) (F Y),
      inducedRewardMass_eq_table hRep σ (swapIdx j) X Y]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : (G.entry t).source = X.1 ∧ (G.entry t).target = Y.1 ∧
        (G.entry t).signal = Y.2.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcond t X Y).2 hc)), ite_eq_left_of_eq_true _ _ (eq_true hc), probability_swap]
      congr 2
      exact jointProb_swap σ X.2.1 Y.2.1 X.2.2 (G.entry t).action
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc ((hcond t X Y).1 h))), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  have hinit : F (game.initState σ) = gs.initState (swapProfile σ) := by
    simp only [F, Game.initState, hRep.1, hRep.2.1, hRs.1, hRs.2.1]
    rfl
  unfold Game.payoff
  rw [← hinit]
  refine expectedMPR_map (game.inducedChain σ (swapIdx j)) (gs.inducedChain (swapProfile σ) j) F
    hF hP (fun X Y => ?_) (fun X Y => ?_) _
  · change gs.inducedRewardMass (swapProfile σ) j (F X) (F Y) /
        gs.inducedProb (swapProfile σ) (F X) (F Y) =
      game.inducedRewardMass σ (swapIdx j) X Y / game.inducedProb σ X Y
    rw [hM, hP]
  · change (if 0 < gs.inducedProb (swapProfile σ) (F X) (F Y) then (1 : ℝ) else 0) =
      if 0 < game.inducedProb σ X Y then 1 else 0
    rw [hP]

/-- The swapped game of a zero-sum game is zero-sum. -/
theorem isZeroSum_swap (hv : G.Valid) (hRep : G.Represents game)
    (hRs : (swapPlayers G).Represents gs) (hzs : game.IsZeroSum) : gs.IsZeroSum := by
  classical
  intro v a c t v' hpos
  rw [trans_eq_table hRs] at hpos
  obtain ⟨e, -, he⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ => (0 : ℝ)) (by simpa using hpos)
  split_ifs at he with hcond
  swap
  · exact absurd he (lt_irrefl _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
  have hprob : (0 : ℝ) < G.probability e := by rw [← probability_swap]; exact he
  have hgame : 0 < game.trans (G.entry e).source (G.entry e).action
      (entryRewards hRep e, (G.entry e).signal, (G.entry e).target) := by
    rw [trans_eq_table hRep]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e' => if (G.entry e').source =
      (G.entry e).source ∧ (G.entry e').action = (G.entry e).action ∧
      (G.entry e').signal = (G.entry e).signal ∧ (G.entry e').target = (G.entry e).target ∧
      entryRewards hRep e' = entryRewards hRep e then (G.probability e' : ℝ) else 0)
      (fun e' _ => by
        split_ifs
        · exact_mod_cast Sec7.entry_probability_nonneg hv e'
        · exact le_rfl) (Finset.mem_univ e))
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl, rfl, rfl⟩)]
    exact hprob
  have hz := hzs _ _ _ _ _ hgame
  rw [← h5]
  simp only [entryRewards] at hz ⊢
  simp only [swapPlayers, swapIdx_zero, swapIdx_one]
  rw [hz, neg_neg]

/-! ### Lemma 7.5 for the minimiser, memory bound one -/

/-- **Small candidates for player 2.** If a memory-one strategy of player 2 keeps player 1's
payoff at most `θ + ε` against every memory-one strategy of player 1, some `u`-bit represented
memory-one strategy keeps it at most `θ + 2ε`. -/
theorem small_candidates_min (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) :
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (θ ε : ℚ),
      G.Valid → G.Represents game → game.IsZeroSum →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
      ∀ u : ℕ, c * (G.inputSize (fun _ => 1)
          (decisionNumbers (InputNumber.binary (-θ)) (InputNumber.binary ε)) + 1) ^ e ≤ u →
        ∀ π₀ ∈ boundedStrategies 1,
          (∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π₀] 0 ≤ θ + ε) →
          ∃ π : FMStrategy (Fin actions) (Fin signals), π.IsUBitRepresented u 1 ∧
            ∀ σ ∈ boundedStrategies 1, game.payoff ![σ, π] 0 ≤ θ + 2 * ε := by
  classical
  obtain ⟨c, e, h5⟩ := Sec7.lemma_7_5_achieve hQE hS
  refine ⟨c, e, ?_⟩
  intro states actions signals rewards entries G game θ ε hv hRep hzs hrew hε u hu π₀ hπ₀ hle
  obtain ⟨gs, hRs⟩ := (swapPlayers G).exists_represents (valid_swap G hv)
  have hzs' := isZeroSum_swap hv hRep hRs hzs
  have hpay : ∀ a b : FMStrategy (Fin actions) (Fin signals),
      gs.payoff ![b, a] 0 = -game.payoff ![a, b] 0 := by
    intro a b
    rw [← swapProfile_pair, payoff_swap hRep hRs, swapIdx_zero, Game.payoff_one_eq_neg game hzs]
  have hadm : ∀ a b : FMStrategy (Fin actions) (Fin signals),
      ![a, b] ∈ boundedProfiles (fun _ : Fin 2 => 1) ↔
        a ∈ boundedStrategies 1 ∧ b ∈ boundedStrategies 1 := by
    intro a b
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨ha, hb⟩ i; fin_cases i
      · exact ha
      · exact hb
  obtain ⟨π, hπrep, hπ⟩ := h5 states actions signals rewards entries (swapPlayers G) gs
    (fun _ => 1) (InputNumber.binary (-θ)) (InputNumber.binary ε) (valid_swap G hv) hRs hzs'
    (binary_swap G hrew) ⟨_, rfl⟩ ⟨_, rfl⟩ hε u (by rw [inputSize_swap]; exact hu)
    ⟨π₀, ⟨⟨π₀, (hadm _ _).2 ⟨hπ₀, hπ₀⟩⟩, fun σ hσ => by
      rw [hpay]
      have := hle σ ((hadm _ _).1 hσ).2
      simp only [InputNumber.value]
      push_cast
      linarith⟩⟩
  refine ⟨π, hπrep, fun σ hσ => ?_⟩
  have := hπ.2 σ ((hadm _ _).2 ⟨hπrep.1, hσ⟩)
  rw [hpay] at this
  simp only [InputNumber.value] at this
  push_cast at this
  linarith

end FMS.Sec8.ZeroSum

end
