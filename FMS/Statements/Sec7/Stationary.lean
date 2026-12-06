module

public import FMS.Defs.ANR
public import FMS.Defs.ExFOR
public import FMS.Defs.Solution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Section 7.2: small witnesses and perturbation bounds

Lemma 7.2, Lemma 7.3 with Claim 7.4 in its proof, Lemma 7.5 and Lemma 7.6 (Section 7.2),
and Lemma 7.9 (Section 7.3).

Section context (Section 7.2):

```tex
For the remainder of the section, fix a $k$-player game $G$ with $n$ states, and let $C\ge1$ be an integer upper bound on the absolute value of every reward. Also, fix some vector $\vec{b}\in\mathbb Z_+^k$ of memory bounds.
Let $N\eqdef \card{\states}\cdot\card{\signals}^k\cdot \prod_j \vec{b}[j]$.
```

`N` counts the states of the induced chain, as in Section 6; here
`N = card S * card Sig ^ k * ∏ j, b j`, with `S` the state type and `Sig` the signal type.

Conventions shared with the Section 6 statements (`FMS/Statements/Sec6.lean`):

* Lemmas 7.2, 7.5 and 7.6 speak of encoded input, "polynomial in the total input length (…)
  and computable from it in polynomial time". The game is encoded input
  `G : GameInput k states actions signals rewards entries` (Section 6) with `G.Valid`,
  representing the semantic game `game` (`G.Represents game`); the input length is
  `G.inputSize b numbers` (unary memory bounds, binary numbers `numbers`). Mathlib has no
  model of polynomial-time computation, so the polynomial-time-computable bound is an explicit
  polynomial `c * (n + 1) ^ e` in the input length `n`, which is computable in polynomial
  time from `n`; the claims are monotone in the bound, so this is equivalent to the existence
  of some polynomially bounded threshold. As in Lemma 6.4, on which these lemmas rest, the
  polynomial is for fixed `k`: `c e` are quantified after `k` (Theorem 3.3 is for every
  fixed `k`).
* `ε`-NE and `ε`-achieving with respect to `𝓑(𝐛)` are `Game.IsEpsNashBounded` and
  `Game.EpsAchievesWrt (boundedProfiles b)`; `ε ≥ 0` is a hypothesis (Definition 3.1, "Let
  `ε ≥ 0`"). `ε`-achieving is defined (Definition 3.1, `FMS/Defs/Solution.lean`) for player 1
  (`0 : Fin 2`) of a two-player zero-sum game (`Game.IsZeroSum`).
* The paper's memory bounds lie in `\mathbb Z_+`; the statements take `b : Fin k → ℕ`, and a
  zero bound makes `𝓑(𝐛)` empty.
* "`u`-bit represented" (Definition 7.1) is `FMStrategy.IsUBitRepresented τ u (b j)` /
  `FMProfile.IsUBitRepresented σ u b`, which include membership in `𝓑ⱼ(𝐛)` / `𝓑(𝐛)`.
* The profile distance `rdist(σ,σ')` of Definition 7.1 compares `J_σ` and `J_σ'` on the
  same memory coordinates; for two implementations with possibly different memory types it is
  `profileRdist σ σ' e` for a per-player memory correspondence `e`. The values of `σ'` depend
  on its initial modes, so Lemma 7.3 assumes that `e` maps initial modes to initial modes
  (the paper's implementations use mode `1` as initial mode).
-/

@[expose] public section

namespace FMS

namespace Statements

open scoped ENNReal NNReal
open FMS.FOR.ExFOR

/-- Every positive action probability and every positive memory-update probability of `τ` is
at least `p` (the conclusion of Lemma 7.2). -/
def positiveProbsAtLeast {A Sig : Type*} [Fintype A] (τ : FMStrategy A Sig) (p : ℝ) : Prop :=
  (∀ m s a, 0 < τ.act m s a → p ≤ τ.act m s a) ∧
    (∀ m s a m', 0 < τ.up m s a m' → p ≤ τ.up m s a m')

/-- **Lemma 7.2** (Lower-bounded probabilities), `ε`-Nash case.

```tex
Fix binary-encoded numerical parameters and a witness condition of
one of the following forms: a bounded-memory
$\epsilon$-Nash equilibrium, or a strategy that $\epsilon$-achieves
a binary-encoded value.  There is a number $u_0$, polynomial in the
total input length (including the unary memory bounds) and computable
from it in polynomial time, such that
if this condition has a witness in $\BSB{\vec b}$, it also has
one in which every positive action and memory-update probability is
at least $2^{-2^{u_0}}$.
```

The numerical parameter is `ε` (input length `G.inputSize b ![ε]`), and
`u₀ = c * (inputSize + 1) ^ e` for constants depending on the fixed `k` (module docstring).
A witness is a profile `σ` with `game.IsEpsNashBounded b ε σ` (which includes `σ ∈ 𝓑(𝐛)`).
The achieving case is `lemma_7_2_achieve_stmt`. -/
def lemma_7_2_nash_stmt : Prop :=
  ∀ k : ℕ, ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → 0 ≤ ε.value →
        let u₀ := c * (G.inputSize b ![ε] + 1) ^ e
        (∃ σ : FMProfile k (Fin actions) (Fin signals),
            game.IsEpsNashBounded b (ε.value : ℝ) σ) →
          ∃ σ : FMProfile k (Fin actions) (Fin signals),
            game.IsEpsNashBounded b (ε.value : ℝ) σ ∧
              ∀ j, positiveProbsAtLeast (σ j) ((2 : ℝ) ^ 2 ^ u₀)⁻¹

/-- **Lemma 7.2** (Lower-bounded probabilities), `ε`-achieving case. The published
statement is quoted at `lemma_7_2_nash_stmt`.

Two-player zero-sum game; the numerical parameters are `θ, ε` (input length
`G.inputSize b (decisionNumbers θ ε)`, as in Lemma 6.4). A witness is a player-1 strategy
`τ` with `game.EpsAchievesWrt (boundedProfiles b) ε θ τ` (which includes `τ ∈ 𝓑₁(𝐛)`). -/
def lemma_7_2_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      G.Valid → G.Represents game → game.IsZeroSum → 0 ≤ ε.value →
        let u₀ := c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
        (∃ τ : FMStrategy (Fin actions) (Fin signals),
            game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ ∧
              positiveProbsAtLeast τ ((2 : ℝ) ^ 2 ^ u₀)⁻¹

/-- **Lemma 7.3** (Small perturbations).

```tex
Consider any two profiles $\sigma,\sigma'\in \BSB{\vec{b}}$ and let
$\vec{v},\vec{v'} \in\R^k$ denote their expected payoff vectors.

If $\rdist(\sigma,\sigma')<(4N)^{-1}$
then $\vec{v'} \in [\vec{v}-\gamma,\vec{v}+\gamma]$,
where $\gamma=9\cdot N\cdot \rdist(\sigma,\sigma')C$.
```

Section context: `G` a `k`-player game, `C ≥ 1` an integer bound on the absolute value of
every reward (every element of `G.rewards`), `N = card S * card Sig ^ k * ∏ b j`. The value
witnessed for player `i` is `G.payoff σ i`. `rdist(σ,σ')` is `profileRdist σ σ' e` for any
memory correspondence `e` that maps initial modes to initial modes (module docstring); the
premise `< (4N)^{-1}` makes it finite, so it is used as a real number (`toReal`) in `γ`. -/
def lemma_7_3_stmt : Prop :=
  ∀ (k : ℕ) (S A Sig : Type) [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
    [DecidableEq Sig] (G : Game k S A Sig) (C : ℕ) (b : Fin k → ℕ)
    (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem),
    1 ≤ C → (∀ q ∈ G.rewards, |(q : ℝ)| ≤ C) →
    σ ∈ boundedProfiles b → σ' ∈ boundedProfiles b →
    (∀ j, e j (σ j).m₀ = (σ' j).m₀) →
      let N := Fintype.card S * Fintype.card Sig ^ k * ∏ j, b j
      let γ := 9 * (N : ℝ) * (profileRdist σ σ' e).toReal * C
      profileRdist σ σ' e < ((4 * N : ℕ) : ℝ≥0∞)⁻¹ →
        ∀ i, G.payoff σ i - γ ≤ G.payoff σ' i ∧ G.payoff σ' i ≤ G.payoff σ i + γ

/-- **Claim 7.4**, stated inside the proof of Lemma 7.3, where `M` and `M'` are the Markov
chains induced by `σ` and `σ'`.

```tex
Let $(\state,\vec{m},\vec s)\to (\state',\vec{m}',\vec s')$ be an edge of the Markov chains $M$ and $M'$.
\begin{itemize}
    \item The difference in rewards in the edge $(\state,\vec{m},\vec s) \to (\state',\vec{m}',\vec s')$ in $M$ and $M'$
    is at most $C\cdot \rdist(\sigma,\sigma')$.
    \item     Let $P$ and $P'$ be the probability to go from $(\state,\vec{m},\vec s)$ to $(\state',\vec{m}',\vec s')$ in $M$ and $M'$ respectively.
    Then, $\rdist(P,P')\leq \rdist(\sigma,\sigma')$.
\end{itemize}
```

`M` is `G.inducedChain σ i` (one chain per player `i`, which only changes the reward);
`P = G.inducedProb σ X Y`, and the reward on the edge is player `i`'s conditional mean
reward `(G.inducedChain σ i).r X Y` (the proof bounds "the conditional label"). The state
`X = (s,𝐦,𝐬)` of `M` is the state `X' = (s, e 𝐦, 𝐬)` of `M'` under the memory
correspondence `e`. The bounds are in `ℝ≥0∞`, so they hold trivially when the distance is
infinite. `C ≥ 1` bounds every reward (section context). The claim does not use `𝐛`, the
initial modes, or the premise `rdist(σ,σ') < (4N)^{-1}` of Lemma 7.3, so they are not
assumed. -/
def claim_7_4_stmt : Prop :=
  ∀ (k : ℕ) (S A Sig : Type) [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
    [DecidableEq Sig] (G : Game k S A Sig) (C : ℕ)
    (σ σ' : FMProfile k A Sig) (e : ∀ j, (σ j).Mem ≃ (σ' j).Mem),
    1 ≤ C → (∀ q ∈ G.rewards, |(q : ℝ)| ≤ C) →
    ∀ X Y : G.InducedState σ,
      let X' : G.InducedState σ' := (X.1, fun j => e j (X.2.1 j), X.2.2)
      let Y' : G.InducedState σ' := (Y.1, fun j => e j (Y.2.1 j), Y.2.2)
      0 < G.inducedProb σ X Y → 0 < G.inducedProb σ' X' Y' →
        (∀ i, ENNReal.ofReal |(G.inducedChain σ i).r X Y - (G.inducedChain σ' i).r X' Y'|
            ≤ C * profileRdist σ σ' e) ∧
        rdist (G.inducedProb σ X Y) (G.inducedProb σ' X' Y') ≤ profileRdist σ σ' e

/-- **Lemma 7.5** (Small candidates), first assertion.

```tex
For every binary-encoded $\eps>0$ there is a threshold $u_*\in\N$,
polynomial in the total input length and computable from it in
polynomial time, such that for every $u\ge u_*$:
\begin{enumerate}
\item If an $\eps$-NE exists with respect to $\BSB{\vec b}$,
then a $u$-bit represented $2\eps$-NE exists with respect
to $\BSB{\vec b}$.
\item If a player-$1$ strategy in a two-player zero-sum game $\eps$-achieves a
binary-encoded value $\theta$ with respect to $\BSB{\vec b}$,
then a $u$-bit represented strategy $2\eps$-achieves $\theta$
with respect to $\BSB{\vec b}$.
\end{enumerate}
```

Input length `G.inputSize b ![ε]`; `u_* = c * (inputSize + 1) ^ e` for constants depending
on the fixed `k` (module docstring). The second assertion is
`lemma_7_5_achieve_stmt`.

**Binary numerical input.** The game's reward literals and the numerical inputs (`ε`) are
ordinary binary rationals (`InputNumber.binary`), as in the paper's input encoding
(Section 3: "The inputs $\eps$, $\theta$ and rewards are given in binary"). `InputNumber`
also allows succinct literals `.scaled f e = f·2^{-e}`, whose encoding length is only
logarithmic in `|e|`; with those, a numerical input or the reward bound `C` can be doubly
exponential in `inputSize`, and the polynomial precision claimed here fails. The ANR
probability coefficients of the game may stay succinct. -/
def lemma_7_5_nash_stmt : Prop :=
  ∀ k : ℕ, ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → (∃ q, ε = InputNumber.binary q) →
      0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b ![ε] + 1) ^ e ≤ u →
          (∃ σ : FMProfile k (Fin actions) (Fin signals),
              game.IsEpsNashBounded b (ε.value : ℝ) σ) →
            ∃ σ : FMProfile k (Fin actions) (Fin signals),
              FMProfile.IsUBitRepresented σ u b ∧
                game.IsEpsNashBounded b (2 * (ε.value : ℝ)) σ

/-- **Lemma 7.5** (Small candidates), second assertion. The published statement is quoted at
`lemma_7_5_nash_stmt`.

`ε`-achieving is defined in Definition 3.1 only for player 1 of a two-player zero-sum game
("In the zero-sum case", proof of the lemma), so `j` is player 1 (`0 : Fin 2`) and the game
is zero-sum, as the published item (2) says. Input length `G.inputSize b (decisionNumbers θ ε)`.

**Binary numerical input.** The game's reward literals and the numerical inputs (`θ`, `ε`) are
ordinary binary rationals (`InputNumber.binary`), as in the paper's input encoding
(Section 3: "The inputs $\eps$, $\theta$ and rewards are given in binary"). `InputNumber`
also allows succinct literals `.scaled f e = f·2^{-e}`, whose encoding length is only
logarithmic in `|e|`; with those, a numerical input or the reward bound `C` can be doubly
exponential in `inputSize`, and the polynomial precision claimed here fails. The ANR
probability coefficients of the game may stay succinct. -/
def lemma_7_5_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      G.Valid → G.Represents game → game.IsZeroSum →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, θ = InputNumber.binary q) → (∃ q, ε = InputNumber.binary q) →
      0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
              game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u (b 0) ∧
                game.EpsAchievesWrt (boundedProfiles b) (2 * (ε.value : ℝ)) (θ.value : ℝ) τ

/-- **Lemma 7.6** (Small responses).

```tex
Given a game $G$, players $i$ and $j$, and a $u$-bit represented profile for the
players other than $i$, let $t$ be a binary-encoded threshold or player~$j$'s payoff under a
$u$-bit represented profile plus a binary-encoded offset. For every
$\eps\in(0,1)$, there is a threshold $u'_*$, polynomial in the input
size, $u$, $\log(1/\eps)$ and the encoding length of the binary part
of $t$, and computable from these in polynomial time (and otherwise
independent of the fixed profile and of $t$), such that for
every $u'\ge u'_*$ the following hold.
\begin{enumerate}
\item If some strategy for player $i$ in $\BSP{i}{\vec b}$ gives player~$j$ payoff greater than $t$,
then a $u'$-bit represented strategy in $\BSP{i}{\vec b}$ gives player~$j$ payoff greater than $t-\eps$;
\item If some strategy for player $i$ in $\BSP{i}{\vec b}$ gives player~$j$ payoff less than $t$,
then a $u'$-bit represented strategy in $\BSP{i}{\vec b}$ gives player~$j$ payoff less than $t+\eps$.
\end{enumerate}
```

Formalisation. The fixed profile is `σ`, whose strategies `σ l` for `l ≠ i` are `u`-bit
represented (`σ i` is irrelevant: it is replaced). Player `i`'s strategy `τ` gives the
profile `Function.update σ i τ`. The binary part of `t` is `θ`: either `t = θ`, or
`t = 𝔼^ρ[𝒪_l] + θ` for a `u`-bit represented profile `ρ` and some player `l`. The paper
takes player `j`'s payoff, `l = j`; the statement allows every player `l`, which includes
that case. The input size together with the
encoding length of `θ` is `G.inputSize b ![θ]`, `log(1/ε)` is `⌈log₂(1/ε)⌉₊`, and
`u'_* = c * (inputSize + u + ⌈log₂(1/ε)⌉₊ + 1) ^ e` for constants depending on the fixed `k`
(module docstring); it depends on nothing else.

**Binary numerical input.** The game's reward literals and the numerical inputs (`θ`) are
ordinary binary rationals (`InputNumber.binary`), as in the paper's input encoding
(Section 3: "The inputs $\eps$, $\theta$ and rewards are given in binary"). `InputNumber`
also allows succinct literals `.scaled f e = f·2^{-e}`, whose encoding length is only
logarithmic in `|e|`; with those, a numerical input or the reward bound `C` can be doubly
exponential in `inputSize`, and the polynomial precision claimed here fails. The ANR
probability coefficients of the game may stay succinct. -/
def lemma_7_6_stmt : Prop :=
  ∀ k : ℕ, ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) → (∃ q, θ = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.payoff ρ l + θ.value) →
      0 < ε → ε < 1 →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < game.payoff (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ t - ε < game.payoff (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), game.payoff (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧ game.payoff (Function.update σ i τ) j < t + ε)

/-- **Lemma 7.9** (Transition perturbation).

```tex
Let $M$ and $M'$ have the same $N$ states and transition support,
    and identical positive reward and duration labels.
    Suppose that
    $\rdist(\probm(i,j),\probm'(i,j))\leq\eta$ on every edge,
    $\eta\leq(4N)^{-1}$, and
    $\rew(i,j)/\dur(i,j)\leq C$ on every edge.
    Then their expected mean-payoff values from any common initial state
    differ by at most $4N\eta C$.
```

Both chains live on the same finite state type `St` with `N = card St`. "Same transition
support": `P(i,j) > 0 ↔ P'(i,j) > 0`. Labels are compared, and required positive, on edges
(off-support labels do not affect the value; durations are positive on edges by
`MarkovChain.d_pos`). `η` is a non-negative real (`ℝ≥0`), as `rdist ≤ η` forces in the paper.
`C` is any real bound (the section's `C` is an integer `≥ 1`; the lemma is applied to chains
with shifted rewards, and its proof does not use integrality). The value from `s` is
`expectedMPR s` (Equation (1)). -/
def lemma_7_9_stmt : Prop :=
  ∀ (St : Type) [Fintype St] [DecidableEq St] [MeasurableSpace St]
    [MeasurableSingletonClass St] (M M' : MarkovChain St) (η : ℝ≥0) (C : ℝ),
    (∀ i j, 0 < M.P i j ↔ 0 < M'.P i j) →
    (∀ i j, 0 < M.P i j → M.r i j = M'.r i j ∧ M.d i j = M'.d i j ∧ 0 < M.r i j) →
    (∀ i j, 0 < M.P i j → rdist (M.P i j) (M'.P i j) ≤ η) →
    (η : ℝ) ≤ ((4 * Fintype.card St : ℕ) : ℝ)⁻¹ →
    (∀ i j, 0 < M.P i j → M.r i j / M.d i j ≤ C) →
      ∀ s, |M'.expectedMPR s - M.expectedMPR s| ≤ 4 * (Fintype.card St : ℝ) * η * C

end Statements

end FMS

end
