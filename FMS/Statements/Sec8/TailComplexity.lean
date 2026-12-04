module

public import FMS.Hypotheses
public import FMS.Defs.PlayMeasure
public import FMS.Defs.ExFOR
public import FMS.Defs.Applications.TailSearch
public import FMS.Defs.Applications.RewardInput

/-!
# Section 8: parity, liminf and limsup objectives, search statements

Corollary 8.8 (Section 8.3.3), the unnumbered transfer of Theorem 3.3 to parity objectives
(Section 8.1) and the unnumbered transfer of Theorem 3.3 to liminf and limsup objectives
(Section 8.3.3). The evaluator is the tail-chain construction of
`FMS/Defs/Applications/TailSearch.lean`: Lemma 7.14's rounded rows with the exact
auxiliary-chain rewards (each internal transition of a BSCC gets its component value, all
other transitions reward zero), then Lemma 7.13. The semantic bridges
`parity_payoff_eq_play_stmt` and `liminf_payoff_eq_play_stmt` are in `Tail.lean`.

Conventions as in `FMS/Statements/Sec7/ApproxSearch.lean` (Theorem 3.3): the search claims
copy `theorem_3_3_nash_stmt` and `theorem_3_3_achieve_stmt`, with `ApproxSearch.Implements`
replaced by `TailSearch.Implements` for the relevant component values; correctness holds for
every implementing evaluator and one exists. FNP^NP is documented, not claimed. The scale
`s = if ε < 1/2 then 1 else 4ε` is `main2Scale` inlined (this file imports only `Defs`,
`Hypotheses` and Mathlib). Player 1 is `0 : Fin 2`.

**Not in scope here.** The exact transfer of Theorem 3.2 to parity, liminf and limsup
objectives (Sections 8.1 and 8.3.3) needs a concrete payoff formula and is not stated in this
file. The approximate transfer for liminf and limsup in general games (beyond Corollary 8.8) is
stated at the end of this file (`liminf_transfer_approx_{nash,achieve}_stmt`,
`limsup_transfer_approx_{nash,achieve}_stmt`), in the shape of the parity statements with
`liminfValue`/`limsupValue`.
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

The extension of Theorems 3.2 and 3.3 to liminf objectives that the proof uses is the
unnumbered transfer of Section 8.3.3 ("For approximation, we assign each internal transition
its component's value and assign reward zero elsewhere. Rounding preserves these values, so the
same auxiliary-chain argument applies, with $C$ bounding the absolute rewards.").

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

/-- Section 8.1, the parity transfer of Theorem 3.3(1) (unnumbered). The paper's text:

```tex
The upper bounds of Theorems 3.2 and 3.3 also hold for
multi-player partial-information parity games, with the same memory
bounds. We prove this by replacing the mean-payoff evaluation of each
induced Markov chain with a reachability calculation.

For parity objectives, rewards $\colour_t[j]$ are non-negative
integer priorities. Player $j$ receives payoff $1$ if
$\limsup_{t\to\infty}\colour_t[j]$, the largest priority occurring
infinitely often, is even, and $0$ otherwise.
...
For Theorem 3.3, the approximation algorithm relies on rounding
strategy probabilities without changing expected payoffs by much.
To extend it to parity objectives, we establish the payoff
perturbation bound of Lemma 7.3 for these objectives.
Rounding as in Lemma 7.5 preserves which labelled
edges have positive probability, so it preserves the BSCCs and which
of them are good. Consider the auxiliary mean-payoff chain obtained
by assigning reward $1$ to edges inside good BSCCs and $0$ elsewhere.
This reward assignment is the same before and after rounding, and
its expected mean payoff equals the expected parity payoff.
This proves the analogue of Lemma 7.3 with $C=1$.

The approximation algorithm must also evaluate represented strategy
profiles. For each profile, we compute the support of the induced chain,
its BSCCs and the good ones exactly from the input coefficients. The
exact transition probabilities are not given by $u$-bit ANRs, so, as in
Section 7.4, we apply the construction of
Lemma 7.14 to the auxiliary chain with its $0/1$
rewards, and then
Lemma 7.13.
Together with the perturbation bound, this allows the payoff
estimates and oracle tests of Section 7.4 to be used with
the same error bounds, proving Theorem 3.3 for parity objectives.
```

with Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** is `theorem_3_3_nash_stmt` with every payoff replaced by the parity payoff
  `game.parityPayoff σ j` (the probability of reaching a BSCC good for player `j`, labelled
  transitions kept distinct; equal to the expected parity objective on plays by the frozen
  `parity_payoff_eq_play_stmt`). The `ε`-NE with respect to `𝓑(𝐛)` is written out as in
  `Game.IsEpsNashWrt (boundedProfiles b)`, with `parityPayoff` in place of `payoff`.
* **Priorities.** "Rewards are non-negative integer priorities" is `game.HasNaturalPriorities`.
  Priorities must not be rescaled, so for `ε ≥ 1/2` the scaling of Theorem 3.3 divides the
  component values (`parityValue / s`), not the reward literals; the search runs on `G` and
  `game` themselves at tolerance `δ = ε/(3s)`.
* **Evaluator.** `TailSearch.Implements G game (fun j l => game.parityValue j l / s) b u u' δ`:
  Lemma 7.14's rounded rows with reward `parityValue / s` on the internal transitions of each
  BSCC and `0` elsewhere (the auxiliary chain), then Lemma 7.13. Its precision selector uses
  `C = 2·maxReward G + 1 ≥ 1`, which bounds the component values.
* Everything else (precisions, budgets, output, promise, input class) as in
  `theorem_3_3_nash_stmt`, with `game.HasNaturalPriorities` added. -/
def parity_transfer_approx_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMProfile k (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σ u b →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals b u) ∧
      (∀ (i : Fin k) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (b i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + k.size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals b u') ∧
      ApproxSearch.profileBits actions signals b u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals b u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game → game.HasNaturalPriorities →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.parityValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.parityValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) → game.parityPayoff σ' j ≤ game.parityPayoff σ j + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    game.parityPayoff σ' j ≤ game.parityPayoff σ j + ε') →
              ApproxSearch.NashSucceeds eval b δ u u'))

/-- Section 8.1, the parity transfer of Theorem 3.3(2) (unnumbered). The paper's text is
quoted at `parity_transfer_approx_nash_stmt`, with Theorem 3.3 as quoted at
`theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** is `theorem_3_3_achieve_stmt` with player 1's payoff replaced by the parity
  payoff `game.parityPayoff ![σ, π] 0`; `ε`-achieving with respect to `𝓑(𝐛)` is written out as
  in `Game.EpsAchievesWrt (boundedProfiles b)`. The search is
  `ApproxSearch.AchieveAccepts eval b (θ/s) δ u u'` with the parity tail evaluator.
* **Zero sum.** For parity, the two-player zero-sum reading is that player 2 minimises
  player 1's parity payoff (negating natural priorities is not the zero-sum premise; Section
  8.1 subtracts `1` from player 2's payoff instead). The threshold problem reads only player 1's payoff, so no `IsZeroSum`
  premise is used; the statement covers every two-player game with natural priorities.
* Priorities, scaling, evaluator and everything else as in `parity_transfer_approx_nash_stmt`
  and `theorem_3_3_achieve_stmt` (including its acceptance test). -/
def parity_transfer_approx_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game → game.HasNaturalPriorities →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.parityValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.parityValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ game.parityPayoff ![σ, π] 0) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ game.parityPayoff ![σ, π] 0) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u'))

/-- Section 8.3.3, the liminf transfer of Theorem 3.3(1) (unnumbered). The paper's text:

```tex
A \emph{liminf} objective for player~$j$ assigns to a play with reward vectors
$(\colour_t)_{t\ge0}$
the value $\liminf_{t\to\infty}\colour_t[j]$.
Similarly, a \emph{limsup} objective
assigns $\limsup_{t\to\infty}\colour_t[j]$.
...
The arguments of Section 8.1 also extend
Theorems 3.2 and 3.3 to liminf and limsup objectives.
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions. These component values
replace the good and bad BSCC payoffs in the exact encoding.
For approximation, we assign each internal transition its component's
value and assign reward zero elsewhere. Rounding preserves these
values, so the same auxiliary-chain argument applies, with $C$
bounding the absolute rewards. Lemmas 7.2, 7.5 and 7.6 carry over with
the same proofs, using this payoff formula and perturbation bound.
```

with the parity transfer of Theorem 3.3 as quoted at `parity_transfer_approx_nash_stmt` and
Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** is `parity_transfer_approx_nash_stmt` with `game.parityPayoff` replaced by
  `game.liminfPayoff` (the expected mean payoff of the auxiliary chain whose internal BSCC
  transitions carry the smallest reward of player `j` among the positive-probability labelled
  transitions of the BSCC; it is the expected liminf objective on plays by the frozen
  `liminf_payoff_eq_play_stmt`) and the parity component values by
  `game.liminfValue`. The `ε`-NE with respect to `𝓑(𝐛)` is written out as in
  `parity_transfer_approx_nash_stmt`.
* **Scaling.** "we divide all rewards and `θ` by `4ε`" (proof of Theorem 3.3, Section 7.4)
  divides every liminf component value by `s`, since the smallest reward of a BSCC scales with
  the rewards. As for parity, the division is applied to the component values
  (`liminfValue / s`) and the search runs on `G` and `game` themselves at tolerance
  `δ = ε/(3s)`; this is the same auxiliary chain as on the scaled game.
* **Evaluator.** `TailSearch.Implements G game (fun j l => game.liminfValue j l / s) b u u' δ`:
  Lemma 7.14's rounded rows with reward `liminfValue / s` on the internal transitions of each
  BSCC and `0` elsewhere ("we assign each internal transition its component's value and assign
  reward zero elsewhere"), then Lemma 7.13. Its precision selector uses
  `C = 2·maxReward G + 1`, which bounds the absolute component values ("with `C` bounding the
  absolute rewards").
* **Scope.** The text sits in the subsection on two-player zero-sum concurrent games, but it
  extends Theorem 3.3 itself, so the statement is for every `k`-player partial-information
  game, as Theorem 3.3(1) is (as for `liminf_transfer_exact_nash_stmt`). Rewards are arbitrary
  binary rationals; there is no `HasNaturalPriorities` premise.
* Everything else (precisions, budgets, output, promise, input class) as in
  `theorem_3_3_nash_stmt` and `parity_transfer_approx_nash_stmt`. -/
def liminf_transfer_approx_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMProfile k (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σ u b →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals b u) ∧
      (∀ (i : Fin k) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (b i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + k.size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals b u') ∧
      ApproxSearch.profileBits actions signals b u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals b u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.liminfValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.liminfValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) → game.liminfPayoff σ' j ≤ game.liminfPayoff σ j + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    game.liminfPayoff σ' j ≤ game.liminfPayoff σ j + ε') →
              ApproxSearch.NashSucceeds eval b δ u u'))

/-- Section 8.3.3, the liminf transfer of Theorem 3.3(2) (unnumbered). The paper's text is quoted
at `liminf_transfer_approx_nash_stmt`, with Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`, and
the zero-sum reading of the same section:

```tex
In a two-player zero-sum game we write $r_t$ for player~$1$'s reward
$\colour_t[1]$; player~$2$ receives $-r_t$. Since
$-\liminf_t r_t=\limsup_t(-r_t)$, a liminf objective for player~$1$ is a
limsup objective for player~$2$.
```

Reading choices.
* **The claim** is `parity_transfer_approx_achieve_stmt` with player 1's payoff
  `game.parityPayoff ![σ, π] 0` replaced by `game.liminfPayoff ![σ, π] 0` and the component
  values by `game.liminfValue / s`; `ε`-achieving with respect to `𝓑(𝐛)` is written out as in
  `parity_transfer_approx_achieve_stmt`. The search is
  `ApproxSearch.AchieveAccepts eval b (θ/s) δ u u'` ("we divide all rewards and `θ` by `4ε`").
* **Zero sum.** No `Game.IsZeroSum` premise, as in the frozen `liminf_transfer_exact_achieve_stmt`
  and `parity_transfer_approx_achieve_stmt`: the search and the claim read only player 1's
  payoff, so the statement holds for every two-player game; the paper's zero-sum case (player 2
  receives `-r_t`, a limsup objective) is a special case, and dropping the premise only strengthens the
  statement.
* Scaling, evaluator, scope and everything else as in `liminf_transfer_approx_nash_stmt` and
  `theorem_3_3_achieve_stmt` (including its acceptance test). -/
def liminf_transfer_approx_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.liminfValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.liminfValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ game.liminfPayoff ![σ, π] 0) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ game.liminfPayoff ![σ, π] 0) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u'))

/-- Section 8.3.3, the limsup transfer of Theorem 3.3(1) (unnumbered). The paper's text:

```tex
A \emph{liminf} objective for player~$j$ assigns to a play with reward vectors
$(\colour_t)_{t\ge0}$
the value $\liminf_{t\to\infty}\colour_t[j]$.
Similarly, a \emph{limsup} objective
assigns $\limsup_{t\to\infty}\colour_t[j]$.
...
The arguments of Section 8.1 also extend
Theorems 3.2 and 3.3 to liminf and limsup objectives.
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions. These component values
replace the good and bad BSCC payoffs in the exact encoding.
For approximation, we assign each internal transition its component's
value and assign reward zero elsewhere. Rounding preserves these
values, so the same auxiliary-chain argument applies, with $C$
bounding the absolute rewards. Lemmas 7.2, 7.5 and 7.6 carry over with
the same proofs, using this payoff formula and perturbation bound.
```

with the parity transfer of Theorem 3.3 as quoted at `parity_transfer_approx_nash_stmt` and
Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** is `parity_transfer_approx_nash_stmt` with `game.parityPayoff` replaced by
  `game.limsupPayoff` (the expected mean payoff of the auxiliary chain whose internal BSCC
  transitions carry the largest reward of player `j` among the positive-probability labelled
  transitions of the BSCC; it is the expected limsup objective on plays by the frozen
  `limsup_payoff_eq_play_stmt`) and the parity component values by
  `game.limsupValue`. The `ε`-NE with respect to `𝓑(𝐛)` is written out as in
  `parity_transfer_approx_nash_stmt`.
* **Scaling.** "we divide all rewards and `θ` by `4ε`" (proof of Theorem 3.3, Section 7.4)
  divides every limsup component value by `s`, since the largest reward of a BSCC scales with
  the rewards. As for parity, the division is applied to the component values
  (`limsupValue / s`) and the search runs on `G` and `game` themselves at tolerance
  `δ = ε/(3s)`; this is the same auxiliary chain as on the scaled game.
* **Evaluator.** `TailSearch.Implements G game (fun j l => game.limsupValue j l / s) b u u' δ`:
  Lemma 7.14's rounded rows with reward `limsupValue / s` on the internal transitions of each
  BSCC and `0` elsewhere ("we assign each internal transition its component's value and assign
  reward zero elsewhere"), then Lemma 7.13. Its precision selector uses
  `C = 2·maxReward G + 1`, which bounds the absolute component values ("with `C` bounding the
  absolute rewards").
* **Scope.** The text sits in the subsection on two-player zero-sum concurrent games, but it
  extends Theorem 3.3 itself, so the statement is for every `k`-player partial-information
  game, as Theorem 3.3(1) is (as for `limsup_transfer_exact_nash_stmt`). Rewards are arbitrary
  binary rationals; there is no `HasNaturalPriorities` premise.
* Everything else (precisions, budgets, output, promise, input class) as in
  `theorem_3_3_nash_stmt` and `parity_transfer_approx_nash_stmt`. -/
def limsup_transfer_approx_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMProfile k (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σ u b →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals b u) ∧
      (∀ (i : Fin k) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (b i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + k.size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals b u') ∧
      ApproxSearch.profileBits actions signals b u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals b u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.limsupValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.limsupValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) → game.limsupPayoff σ' j ≤ game.limsupPayoff σ j + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    game.limsupPayoff σ' j ≤ game.limsupPayoff σ j + ε') →
              ApproxSearch.NashSucceeds eval b δ u u'))

/-- Section 8.3.3, the limsup transfer of Theorem 3.3(2) (unnumbered). The paper's text is quoted
at `limsup_transfer_approx_nash_stmt`, with Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`, and
the zero-sum reading of the same section:

```tex
In a two-player zero-sum game we write $r_t$ for player~$1$'s reward
$\colour_t[1]$; player~$2$ receives $-r_t$. Since
$-\liminf_t r_t=\limsup_t(-r_t)$, a liminf objective for player~$1$ is a
limsup objective for player~$2$.
```

Reading choices.
* **The claim** is `parity_transfer_approx_achieve_stmt` with player 1's payoff
  `game.parityPayoff ![σ, π] 0` replaced by `game.limsupPayoff ![σ, π] 0` and the component
  values by `game.limsupValue / s`; `ε`-achieving with respect to `𝓑(𝐛)` is written out as in
  `parity_transfer_approx_achieve_stmt`. The search is
  `ApproxSearch.AchieveAccepts eval b (θ/s) δ u u'` ("we divide all rewards and `θ` by `4ε`").
* **Zero sum.** No `Game.IsZeroSum` premise, as in the frozen `limsup_transfer_exact_achieve_stmt`
  and `parity_transfer_approx_achieve_stmt`: the search and the claim read only player 1's
  payoff, so the statement holds for every two-player game; the paper's zero-sum case (player 2
  receives `-r_t`, a liminf objective) is a special case, and dropping the premise only strengthens the
  statement.
* Scaling, evaluator, scope and everything else as in `limsup_transfer_approx_nash_stmt` and
  `theorem_3_3_achieve_stmt` (including its acceptance test). -/
def limsup_transfer_approx_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.Implements G game (fun j l => game.limsupValue j l / s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.Implements G game (fun j l => game.limsupValue j l / s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ game.limsupPayoff ![σ, π] 0) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ game.limsupPayoff ![σ, π] 0) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u'))

end FMS.Statements

end
