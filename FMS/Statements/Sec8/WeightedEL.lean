module

public import FMS.Defs.Applications.WeightedELSentence
public import FMS.Defs.Applications.WeightedELSearch
public import FMS.Defs.PlayMeasure
public import FMS.Defs.FORClear
public import FMS.Defs.ExFORWitness

/-!
# Weighted Emerson–Lei conditions: play bridge and exact transfer of Theorem 3.2

Source: Section 8.1 ("Multiplayer partial-information games with weighted Emerson–Lei
conditions", unnumbered results), as rewritten by the paper change of 4 December 2026.

Section 8.1 transfers the upper bounds of Theorems 3.2 and 3.3 to objectives given by weighted
Emerson–Lei conditions `f_j(ρ) = ∑ᵢ wᵢ φᵢ(ρ)`, where each `φᵢ` is a Boolean formula over the
atoms `x ∈ Inf_j(ρ)`. The definitions are in `FMS/Defs/Applications/WeightedEL.lean`
(`LabelFormula`, `WELCondition`, `Game.welValue`, `Game.welPayoff`),
`FMS/Defs/Applications/WeightedELSentence.lean` (the payoff block `GameInput.welBlock` and the
sentences `welNashSentence`, `welThresholdSentence`) and
`FMS/Defs/Applications/WeightedELSearch.lean` (the play objective `welObjective`); their module
docstrings record the design choices.

Statements:
* `wel_payoff_eq_play_stmt`: the expected objective on plays is the BSCC evaluation
  `Game.welPayoff` (the semantic step the transfer rests on);
* `wel_payoff_formula_stmt`: the payoff block defines the payoff (the Lemma 6.3 analogue);
* `wel_transfer_exact_nash_stmt`, `wel_transfer_exact_achieve_stmt`: Theorem 3.2 for weighted
  Emerson–Lei conditions.

The approximate transfer (Theorem 3.3) is in `FMS/Statements/Sec8/WeightedELComplexity.lean`.

Conventions.
* A condition is given per player, `cond : Fin k → WELCondition`; atoms are reward **values**
  (`x` stands for `x ∈ Inf_j`). An atom that is not a reward value is false.
* "The size of this representation, where weights are given in binary" is
  `(cond j).size` (binary bit size of every weight and of every atom, plus the formula nodes);
  the bounds are polynomial in `G.inputSize … + ∑ j, (cond j).size`.
* Complexity as bounds: size, integer coefficients, `matrixBounds` and `altDepth ≤ 2`, with
  the degree ceiling `max 3 (2k+2)` of Theorem 3.2. PSPACE is documented (Basu–Pollack–Roy,
  Remark 13.10), not formalised.
* Lean player `j : Fin k` is the paper's player `j + 1`; player 1 is `0 : Fin 2`.
* Not stated (commented out in the TeX, so not paper claims): the size of the instance
  representations (parity, liminf, limsup, Muller) and the zero-sum convention paragraph.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR FMS.FOR.ExFOR MeasureTheory Filter

universe u v w

/-- Section 8.1, the weighted Emerson–Lei payoff of a finite-memory profile (unnumbered).
Published text:

```tex
Let $R_j$ denote the finite set of different transition rewards for player~$j$.
For a play $\rho$ with reward vectors $(\colour_t)_{t\ge0}$, let
$\mathrm{Inf}_j(\rho)\subseteq R_j$ be the set of values $x$ such that
$\colour_t[j]=x$ for infinitely many $t$.
A \emph{weighted Emerson--Lei condition} for player~$j$ is an objective
of the form
$f_j(\rho)=\sum_{i=1}^{\ell}w_i\,\varphi_i(\rho)$ with rational weights
$w_i$. Here each $\varphi_i$ is a Boolean formula over the
atoms $x\in\mathrm{Inf}_j(\rho)$ for $x\in R_j$, and $\varphi_i(\rho)$
is $1$ if $\varphi_i$ holds and $0$ otherwise.
...
The property we rely on is that once a finite-memory strategy profile~$\sigma$ is fixed,
almost surely, its induced chain~$M$ (with initial state~$1$, as in
Section 6) reaches a BSCC and every
transition with positive probability inside that component occurs
infinitely often. Hence, almost surely, $\mathrm{Inf}_j(\rho)$ is the
set $R_j(B)$ of player~$j$'s rewards on the positive-probability
transitions inside the reached BSCC~$B$, so the payoff $f_j(\rho)$ is
determined by~$B$; we call it the \emph{component value} $c_j(B)$ of~$B$.
The expected payoff is therefore
\[
  \ExpOf{\sigma}{}{\obj_j}=\sum_{B}\ProbOf{M}{1}{\Reach{B}}\cdot c_j(B),
\]
where the sum ranges over all BSCCs~$B$.
...
Now give every transition inside a BSCC~$B$ the reward $c_j(B)$, and
every other transition reward~$0$. The expected mean payoff of this
auxiliary chain is $\ExpOf{\sigma}{}{\obj_j}$, so the mean-payoff
arguments apply to it.
```

Reading choices.
* `G.rewards` is a common reward alphabet (a finite set of rationals) that contains every
  `R_j`; filtering it by infinite occurrence of player `j`'s rewards gives the same
  `Inf_j(ρ)` as filtering `R_j`. `Inf_j(ρ)` is `infValues G.rewards (fun t => (ω t).reward j)`, the rewards of
  player `j` taken infinitely often. The objective `f_j` is
  `welObjective C G.rewards (fun t => (ω t).reward j) = C.value (Inf_j(ρ))`.
* The expected objective of a finite-memory profile is its integral over the play measure,
  `G.playExpectedObjective obj σ.toHistoryProfile`, as in `parity_payoff_eq_play_stmt`.
* The right-hand side `G.welPayoff σ j C` is the expected mean payoff of the auxiliary chain
  ("give every transition inside a BSCC `B` the reward `c_j(B)`, and every other transition
  reward `0`") with `c_j(B) = C.value (R_j(B))`, where `R_j(B)` is the set of player `j`'s
  rewards on the positive-probability labelled transitions inside `B`
  (`Game.infLabels j (componentLabels σ B)`). The displayed sum over BSCCs is how this chain's
  expected mean payoff is computed, and is not stated separately.
* One condition `C` for player `j`, any `j`; no restriction on the rewards. -/
def wel_payoff_eq_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k) (C : WELCondition),
    G.playExpectedObjective
        (fun ω => welObjective C G.rewards (fun t => ((ω t).reward j : ℚ)))
        σ.toHistoryProfile =
      G.welPayoff σ j C

/-- Section 8.1, the payoff formula for weighted Emerson–Lei conditions (unnumbered). The
analogue of Lemma 6.3 (`lemma_6_3_stmt`). Published text:

```tex
By this observation, the only other ingredient is to characterise reachability in the
support graph of the induced chain. We keep transitions with different
rewards distinct and write $p_e$ for the probability of transition~$e$,
so the tests $p_e>0$ determine the support graph. With auxiliary Boolean
variables, we express reachability by $\lceil\log_2N\rceil$ rounds of
squaring the reflexive closure of its adjacency relation, where $N$ is
the number of states of the induced chain.
A state $v$ lies in a BSCC if every state reachable from $v$ can reach $v$.
In that case, the atom for $x$ holds if a positive-probability transition
with reward~$x$ for player~$j$ starts at a state reachable from~$v$.
Now give every transition inside a BSCC~$B$ the reward $c_j(B)$, and
every other transition reward~$0$. The expected mean payoff of this
auxiliary chain is $\ExpOf{\sigma}{}{\obj_j}$, so the mean-payoff
arguments apply to it.
For Theorem 3.2, the formulas of Section 6 now have rewards
defined by Boolean combinations of polynomial constraints instead of
constants, and remain of polynomial size.
```

Reading choices.
* **Shape.** The weighted block `G.welBlock cond b` (standalone layout `(x, y, w, c)`: `payoffMatrixWith`,
  `payoffAssignmentWith`) gives `Valᵢ` as `G.welValueFormula cond numbers b hb i`. The payoff is
  `game.welPayoff σ i (cond i)` of the decoded profile `σ = decodeProfileAssignment x hx`, the
  expected objective on plays by `wel_payoff_eq_play_stmt`.
* **The block** (`FMS/Defs/Applications/WeightedELSentence.lean`): the tail witness of
  `ParitySentence.lean` (labelled transitions kept distinct by the payoff player's reward
  index; reachability, bottom and occurrence flags), flags `sat x i` pinned to `⟦φᵢ⟧` on the
  occurring reward values from `x`, and at bottom states the linear equation
  `value x = ∑ᵢ wᵢ · sat x i` ("rewards defined by Boolean combinations of polynomial
  constraints"); first-step equations elsewhere. BSCC values give the boundary
  conditions, and sign tests determine the presence flags.
* "Remain of polynomial size" is not stated here; it enters through the sentence bounds of
  `wel_transfer_exact_nash_stmt` and `wel_transfer_exact_achieve_stmt`.
* Input class `G.Valid`, `G.Represents game` as in Lemma 6.3. The premise
  `hb : ∀ j, 0 < b j` is needed to build the block. One condition per player
  (`cond : Fin k → WELCondition`); the block of player `i` reads `cond i`. -/
def wel_payoff_formula_stmt : Prop :=
  ∀ (k states actions signals rewards entries extra : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (numbers : Fin extra → InputNumber) (cond : Fin k → WELCondition),
    G.Valid → G.Represents game →
      ∀ (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
        (x : Fin (profileWidth signals actions b) → ℝ)
        (hx : (stratProfile signals actions b).realize x) (y : ℝ),
        (∀ c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c →
          ((∃ w, (G.payoffMatrixWith numbers b (G.welBlock cond b) hb i).realize
              (G.payoffAssignmentWith numbers b (G.welBlock cond b) x y w c)) ↔
            y = game.welPayoff (decodeProfileAssignment x hx) i (cond i))) ∧
        ((G.welValueFormula cond numbers b hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
          y = game.welPayoff (decodeProfileAssignment x hx) i (cond i))

/-- Section 8.1, Theorem 3.2 item (1) for weighted Emerson–Lei conditions (unnumbered).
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
For Theorem 3.2, the formulas of Section 6 now have rewards
defined by Boolean combinations of polynomial constraints instead of
constants, and remain of polynomial size.
```

with Theorem 3.2 as quoted at `theorem_3_2_nash_stmt`:

```tex
For every fixed $k\ge 1$ the following is in \PSPACE.
\begin{enumerate}
    \item Given a $k$-player game, bounds $\vec{b}\in\mathbb Z_+^k$ and $\eps\ge 0$,
    check whether an $\eps$-Nash equilibrium
    exists with respect to $\BSB{\vec{b}}$.
    ...
\end{enumerate}
```

Reading choices.
* **The claim** uses the Nash sentence
  `(G.welNashSentence cond b (.binary 0) ε).clearDenominators` (the Section 6 Nash sentence
  with the weighted payoff block of `wel_payoff_formula_stmt`) and the weighted payoff
  `game.welPayoff σ j (cond j)` ("with the same memory bounds": the ε-NE is with respect to
  `boundedProfiles b`).
* **Input.** The conditions `cond : Fin k → WELCondition` are part of the input, one per
  player, quantified with the game input. "Bounds in terms of the size of this representation,
  where weights `wᵢ` are given in binary": the size bound is polynomial in
  `G.inputSize b (fun _ => ε) + ∑ j, (cond j).size`, with `C e` depending only on `k ≥ 1`.
  Coefficients of the cleared sentence include the cleared weights, so the coefficient bit
  bound of `matrixBounds` is measured on the same scale.
* **Bounds.** Integer coefficients, `matrixBounds B (max 3 (2k+2)) B` (the degree ceiling of
  Theorem 3.2) and `altDepth ≤ 2` exactly as in `theorem_3_2_nash_stmt`. PSPACE: documented
  (Basu–Pollack–Roy, Remark 13.10), not formalised.
* **Scope.** Rewards are arbitrary rationals; no priority or zero-sum premise. Input class
  `G.Valid`, `G.Represents game`, `0 ≤ ε.value`; zero bounds give a false sentence and no
  admissible profile, as for `theorem_3_2_nash_stmt`. -/
def wel_transfer_exact_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (cond : Fin k → WELCondition) (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.welNashSentence cond b (.binary 0) ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + ∑ j, (cond j).size + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                IsEpsNashWrtPayoff (fun σ j => game.welPayoff σ j (cond j)) (boundedProfiles b)
                  (ε.value : ℝ) σ))

/-- Section 8.1, Theorem 3.2 item (2) for weighted Emerson–Lei conditions (unnumbered).
Published text as quoted at `wel_transfer_exact_nash_stmt`, with Theorem 3.2 item (2) as quoted
at `theorem_3_2_achieve_stmt`:

```tex
    \item Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, a rational $\theta$ and $\eps\ge 0$, check whether there exists a player~$1$ strategy that $\eps$-achieves value $\theta$
        with respect to $\BSB{\vec{b}}$.
```

Reading choices.
* **The claim** uses the threshold sentence
  `(G.welThresholdSentence cond b θ ε).clearDenominators` and reads player 1's payoff as
  `game.welPayoff ![σ, π] 0 (cond 0)`.
* **Zero sum.** For weighted conditions, "zero-sum" is a property of the two objectives, not
  of the rewards: `Game.IsZeroSum` (opposite rewards) does not express it. The threshold
  sentence and the claim read only player 1's payoff (the block of player 1 uses `cond 0`), so
  there is no zero-sum premise and the statement holds for every two-player game and every
  `cond 1`; the zero-sum case is a special case. `cond 1` still enters the sentence (the block
  width is the larger term count), hence the size bound counts `∑ j, (cond j).size`.
* **Bounds.** As in `theorem_3_2_achieve_stmt`, with size measured by
  `G.inputSize b (decisionNumbers θ ε) + ∑ j, (cond j).size`: absolute `C e`,
  `matrixBounds B 6 B` (`6 = max 3 (2·2+2)`), `altDepth ≤ 2`. PSPACE: as for item (1).
* Input class, `0 ≤ ε.value` and zero bounds as in `wel_transfer_exact_nash_stmt`. -/
def wel_transfer_exact_achieve_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (cond : Fin 2 → WELCondition) (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := (G.welThresholdSentence cond b θ ε).clearDenominators
      let B := C * (G.inputSize b (decisionNumbers θ ε) + ∑ j, (cond j).size + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                EpsAchievesWrtPayoff (fun σ j => game.welPayoff σ j (cond j))
                  (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ))

end FMS.Statements

end
