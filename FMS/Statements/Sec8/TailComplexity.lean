module

public import FMS.Hypotheses
public import FMS.Defs.PlayMeasure
public import FMS.Defs.ExFOR
public import FMS.Defs.Applications.TailSearch
public import FMS.Defs.Applications.RewardInput

/-!
# Corollary 8.8: liminf threshold search

The search uses the component minima of the induced chain and the semantic
bridge in `Tail.lean`. Its evaluator rounds the transition rows and uses the
auxiliary-chain rewards, as in Section 8.1.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput Filter

/-- **Corollary 8.8**. Published statement:

```tex
The following is in \FNPNP.
Given a two-player zero-sum perfect-information concurrent game $G$ with a
liminf objective for player~$1$ and rational rewards, a rational $\eps>0$ and
a rational $\theta\le\valueof{G}$, all encoded in binary, find a memoryless
player~$1$ strategy in $G$ that guarantees expected outcome at least $\theta-\eps$
against all player~$2$ strategies.
```

Its proof:

```tex
Without loss of generality, assume rewards in $[0,1]$ and $\eps\le1/4$.
Otherwise, we rescale rewards and $\theta$ by $x\mapsto(x-r_{\min})/c$ and
$\eps$ by $1/c$, where $r_{\min}$ and $r_{\max}$ are the smallest and largest
rewards and $c=\max(r_{\max}-r_{\min},4\eps)$. Since $\liminf$
commutes with increasing affine maps, payoffs and thresholds rescale accordingly.

By \cite[Theorem~4.16]{Sec1998}, player~$1$ has a memoryless strategy that
guarantees $\valueof{G}-\eps/4\ge \theta-\eps/4$ against all player~$2$ strategies.
Therefore, the promise of Theorem 3.3(2) holds for $\vec{b}=\vec{1}$, and it
finds a memoryless strategy $\sigma$ guaranteeing $\theta-\eps$ against all
memoryless player~$2$ strategies.
Fixing $\sigma$ yields a finite MDP for player~$2$ whose states
are the current signals, with the objective of maximising the expected
value of $\limsup_t(-r_t)$. Pure memoryless strategies are optimal in it
\cite{CH2008}. Hence, $\sigma$ guarantees
$\theta-\eps$ against all player~$2$ strategies.
```

The proof uses the extension of Theorem 3.3 to liminf objectives:

```tex
Liminf and limsup objectives are given by weighted Emerson--Lei conditions (Section 8.1),
so Theorems 3.2 and 3.3 extend to them.
```

Reading choices.
* **Semantics.** The expected outcome is taken under the play measure, as in
  `liminf_payoff_eq_play_stmt`: player 1's objective is
  `obj ω = liminf_t c_t[1]` (rational rewards cast to `ℝ`), and
  `game.playExpectedObjective obj ![τ, η]` its expectation when player 1 uses the behavioural
  strategy `τ` and player 2 uses `η`. `val(G)` is the lower value `⨆ τ, ⨅ η` of this
  expectation; it equals the upper value by `Hypotheses.LimsupGameValue` (MaSu1993, by
  duality). "Guarantees at least `θ - ε` against all player-2 strategies" is
  `game.EpsAchievesPlay obj Set.univ ε θ σ.toHistoryStrategy`. A memoryless strategy is a
  one-mode `FMStrategy`, reading the current signal.
* **Rescaling.** `Gs = G.liminfInput ε` (`x ↦ (x - r_min)/c`, `c = max(r_max - r_min, 4ε)`),
  `θs = G.liminfThreshold θ ε`, `εs = G.liminfError ε = ε/c ≤ 1/4`. `r_min, r_max` range over
  the reward literals, which by `Represents` are the rewards of the game.
* **Search.** Theorem 3.3(2) on `Gs` with `𝐛 = (1,1)` and target `εs`, i.e. the threshold
  search at tolerance `δ = εs/3` (scale one, since `εs < 1/2`) and threshold `θs`, read
  through an evaluator implementing the tail-chain construction with the liminf component
  values of the represented game `gs` (`TailSearch.Implements Gs gs gs.liminfValue …`).
  Precisions `u = c * (L+1)^e`, `u' = c * (L+u+1)^e` for
  `L = G.inputSize (fun _ => 1) (decisionNumbers (.binary θ) (.binary ε))`; budgets as in
  `theorem_3_3_achieve_stmt` with `𝐛 = (1,1)`.
* **Soundness.** Every accepted `σ` (`ApproxSearch.AchieveAccepts`) is memoryless and
  guarantees `θ - ε` in the **original** game against all player-2 strategies.
* **Completeness.** The only promise is `θ ≤ val(G)` ("we need no promise about the existence
  of such strategies, only that $\theta\le\valueof{G}$"); under it the search has an accepting guess.
* Premises: `Hypotheses.SecchiStationaryLimsup` (Sec1998, Thm 4.16),
  `Hypotheses.LimsupGameValue` (MaSu1993) and `Hypotheses.FiniteLimsupMDP` (CH2008), as cited;
  `G.Valid`, `G.HasANR`, `G.Represents game`, perfect information, zero sum, binary reward
  literals, `0 < ε`, and `0 < actions` (every player selects an action at every stage; without
  actions there is no strategy and completeness would fail).
* **Added premise `game.SignalRevealsPublicObservation`**: the initial signal also reveals
  the initial state. Without it the initial signal may coincide with a later signal carrying
  another state, so Secchi's stationary witness need not be memoryless and "a finite MDP for
  player 2 whose states are the current signals" is not Markov at stage 0. Under perfect
  information it constrains only the initial signal. See the module docstring of
  `ZeroSumComplexity.lean`.
* Proof obligations recorded in `TailSearch.Builds`: the rounded rows must have exactly the
  support of the exact induced chain. -/
def corollary_8_8_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (θ ε : ℚ),
      let one : Fin 2 → ℕ := fun _ => 1
      let L := G.inputSize one (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let Gs := G.liminfInput ε
      let θs := G.liminfThreshold θ ε
      let δ := G.liminfError ε / 3
      let obj : (ℕ → game.Step) → ℝ := fun ω => liminf (fun t => (((ω t).reward 0 : ℚ) : ℝ)) atTop
      let value : ℝ := ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
        ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playExpectedObjective obj ![τ, η]
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u 1 →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals 1 u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals 1 u') ∧
      ApproxSearch.strategyBits actions signals 1 u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals 1 u' ≤ c * (L + u' + 1) ^ e ∧
      (Hypotheses.SecchiStationaryLimsup → Hypotheses.LimsupGameValue →
        Hypotheses.FiniteLimsupMDP →
        G.Valid → G.HasANR → G.Represents game → game.IsPerfectInformation →
          game.SignalRevealsPublicObservation → game.IsZeroSum →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < actions → 0 < ε →
        ∃ gs : Game 2 (Fin states) (Fin actions) (Fin signals), Gs.Represents gs ∧
          (∃ eval, TailSearch.Implements Gs gs gs.liminfValue one u u' δ eval) ∧
          ∀ eval, TailSearch.Implements Gs gs gs.liminfValue one u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval one θs δ u u' σ →
              σ.IsMemoryless ∧
                game.EpsAchievesPlay obj Set.univ (ε : ℝ) (θ : ℝ) σ.toHistoryStrategy) ∧
            ((θ : ℝ) ≤ value → ApproxSearch.AchieveSucceeds eval one θs δ u u'))

end FMS.Statements

end
