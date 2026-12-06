module

public import FMS.Defs.ExFOR
public import FMS.Defs.Applications.WeightedELSearch

/-!
# Weighted Emerson–Lei conditions: approximate transfer of Theorem 3.3

Source: Section 8.1 ("Multiplayer partial-information games with weighted Emerson–Lei
conditions", unnumbered), as rewritten by the paper change of 4 December 2026. The exact
transfer (Theorem 3.2), the payoff formula and the play bridge are in
`FMS/Statements/Sec8/WeightedEL.lean`.

Statements: `wel_transfer_approx_nash_stmt`, `wel_transfer_approx_achieve_stmt`.

Conventions as in `FMS/Statements/Sec8/TailComplexity.lean` (the parity, liminf and limsup
transfers of Theorem 3.3), which copy `theorem_3_3_nash_stmt` and `theorem_3_3_achieve_stmt`:
correctness holds for every implementing evaluator and one exists; FNP^NP is documented, not
claimed; the scale `s = if ε < 1/2 then 1 else 4ε` is `main2Scale` inlined. Changes for
weighted conditions:
* the evaluator is `TailSearch.ImplementsC` (`FMS/Defs/Applications/WeightedELSearch.lean`),
  the tail-chain evaluator of `TailSearch.Implements` with the bound `C` on the absolute
  component values as a parameter;
* `C` is the integer `weightBound = max 1 ⌈∑ᵢ |wᵢ|⌉₊` of the normalised conditions, the largest
  over the players;
* the normalisation for `ε ≥ 1/2` divides the weights (`WELCondition.scale (1/s)`), not the
  rewards;
* the input length `L` adds the size of the conditions, `∑ j, (cond j).size`.
Player 1 is `0 : Fin 2`.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-- Section 8.1, Theorem 3.3 item (1) for weighted Emerson–Lei conditions (unnumbered).
Published text:

```tex
The upper bounds of Theorems 3.2 and 3.3 also hold, with the
same memory bounds, for multiplayer partial-information games with
objectives given by weighted Emerson--Lei conditions, defined below,
which depend only on the rewards that occur infinitely often.
...
Our bounds are in terms of the size of this representation,
where weights $w_i$ are given in binary.
...
Now give every transition inside a BSCC~$B$ the reward $c_j(B)$, and
every other transition reward~$0$. The expected mean payoff of this
auxiliary chain is $\ExpOf{\sigma}{}{\obj_j}$, so the mean-payoff
arguments apply to it.
...
For Theorem 3.3, rounding as in Lemma 7.5
preserves supports, and hence BSCCs and component values, so the
results of Section 7.4 carry over with $r_{\max}$ replaced by an
integer upper bound on $\sum_i|w_i|$ ($1$ for Emerson--Lei conditions). For
$\eps\ge1/2$, the normalisation divides the weights~$w_i$ instead of
the rewards.
```

with Theorem 3.3 as quoted at `theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** uses the search of `theorem_3_3_nash_stmt` with payoff `game.welPayoff σ j (cond j)`, the expected mean payoff of the
  auxiliary chain with component values `c_j(B) = ∑ᵢ wᵢ ⟦φᵢ⟧(R_j(B))` (the expected objective on
  plays by `wel_payoff_eq_play_stmt`). The Nash clause quantifies over profiles and unilateral
  deviations in `𝓑(𝐛)`.
* **Input and its length.** The conditions `cond : Fin k → WELCondition` are part of the input
  ("our bounds are in terms of the size of this representation, where weights are given in
  binary"), so the input length is `L = G.inputSize b ![.binary ε] + ∑ j, (cond j).size`, and
  the precisions `u`, `u'` and the guess/witness budgets are polynomial in it, with `c e`
  depending only on `k ≥ 1`.
* **Normalisation.** "For `ε ≥ 1/2`, the normalisation divides the weights `wᵢ` instead of the
  rewards": the evaluator receives the component values of the scaled conditions
  `condS j = (cond j).scale (1/s)` (weights `wᵢ/s`), whose values are those of `cond j`
  divided by `s` (`WELCondition.valueQ_div`). The search runs on `G` and `game` themselves at
  tolerance `δ = ε/(3s)`; the claim is about the original payoffs.
* **Reward bound.** The integer weight bound replaces the reward bound. Here `Cw` is the largest over the
  players of `weightBound (condS j) = max 1 ⌈∑ᵢ |wᵢ/s|⌉₊`, an integer upper bound on the
  absolute weight sum of every normalised condition, and so on every absolute component value.
  It is the bound of the evaluator relation `TailSearch.ImplementsC … Cw …`, whose Lemma 7.14
  precision uses `2·Cw + 1` where the reward version uses `2·maxReward + 1`. For Emerson–Lei
  conditions and `ε < 1/2`, `Cw = 1`.
* **Evaluator.** `TailSearch.ImplementsC G game (fun j l => game.welValue j (condS j) l) Cw b u
  u' δ`: Lemma 7.14's rounded rows with reward `welValue (condS j)` on the internal transitions
  of each BSCC and `0` elsewhere (the auxiliary chain), then Lemma 7.13.
* **Scope.** Every `k`-player partial-information game; rewards are arbitrary binary rationals
  (as in `theorem_3_3_nash_stmt`, the premise `∀ r, ∃ q, G.reward r = .binary q`); no priority
  or zero-sum premise. Everything else (precisions, budgets, output, promise, input class) as in
  `theorem_3_3_nash_stmt`. -/
def wel_transfer_approx_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (cond : Fin k → WELCondition) (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε] + ∑ j, (cond j).size
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      let condS : Fin k → WELCondition := fun j => (cond j).scale (1 / s)
      let Cw : ℚ := ((Finset.univ.sup fun j => (condS j).weightBound : ℕ) : ℚ)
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
          (∃ eval, TailSearch.ImplementsC G game (fun j l => game.welValue j (condS j) l) Cw
            b u u' δ eval) ∧
          ∀ eval, TailSearch.ImplementsC G game (fun j l => game.welValue j (condS j) l) Cw
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) →
                  game.welPayoff σ' j (cond j) ≤ game.welPayoff σ j (cond j) + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    game.welPayoff σ' j (cond j) ≤ game.welPayoff σ j (cond j) + ε') →
              ApproxSearch.NashSucceeds eval b δ u u'))

/-- Section 8.1, Theorem 3.3 item (2) for weighted Emerson–Lei conditions (unnumbered). The
paper's text is quoted at `wel_transfer_approx_nash_stmt`, with Theorem 3.3 as quoted at
`theorem_3_3_nash_stmt`.

Reading choices.
* **The claim** uses the search of `theorem_3_3_achieve_stmt` with player 1's payoff
  `game.welPayoff ![σ, π] 0 (cond 0)`. The achievement guarantee quantifies over opponents in
  `𝓑(𝐛)`. The search is
  `ApproxSearch.AchieveAccepts eval b (θ/s) δ u u'` ("divide all rewards and `θ` by `4ε`", with
  the weights divided instead of the rewards).
* **Zero sum.** As in `wel_transfer_exact_achieve_stmt`: zero-sum is a property of the two
  objectives, which `Game.IsZeroSum` (opposite rewards) does not express; the acceptance test and
  the achievement guarantee read only player 1's payoff, so there is no zero-sum premise and
  the statement holds for every two-player game and every `cond 1`. The evaluator's existence
  and implementation clauses do cover both players, and `cond 1` enters the bound `Cw` and
  the input length.
* **Input length, normalisation, `C`, evaluator.** As in `wel_transfer_approx_nash_stmt`, with
  `L = G.inputSize b (decisionNumbers (.binary θ) (.binary ε)) + ∑ j, (cond j).size` and the
  evaluator for both players' normalised conditions (`TailSearch.ImplementsC` quantifies over
  every player; `Cw` is the larger of the two `weightBound`s). -/
def wel_transfer_approx_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (cond : Fin 2 → WELCondition) (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) +
        ∑ j, (cond j).size
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      let condS : Fin 2 → WELCondition := fun j => (cond j).scale (1 / s)
      let Cw : ℚ := ((Finset.univ.sup fun j => (condS j).weightBound : ℕ) : ℚ)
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
          (∃ eval, TailSearch.ImplementsC G game (fun j l => game.welValue j (condS j) l) Cw
            b u u' δ eval) ∧
          ∀ eval, TailSearch.ImplementsC G game (fun j l => game.welValue j (condS j) l) Cw
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ game.welPayoff ![σ, π] 0 (cond 0)) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ game.welPayoff ![σ, π] 0 (cond 0)) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u'))

end FMS.Statements

end
