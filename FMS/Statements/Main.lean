module

public import FMS.Defs.Solution
public import FMS.Statements.Sec6
public import FMS.Statements.Sec4.OnePlayer
public import FMS.Statements.Sec4.Irredundant
public import FMS.Statements.Sec4.Complete
public import FMS.Statements.Sec4.CompleteSize
public import FMS.Statements.Sec4.SimpleOnePlayer
public import FMS.Statements.Sec4.PaddedOnePlayer
public import FMS.Statements.Sec4.SimpleIrredundant
public import FMS.Statements.Sec7.ApproxSearch

/-!
# Section 3: the main results

This module is the entry point for Section 3 of the paper. It states Theorem 3.2 and imports
the files that state Definition 3.1, Theorems 3.3 to 3.5 and Corollary 3.6, so that importing
`FMS.Statements.Main` brings every Section 3 result into scope. Each section below quotes the
published statement and lists its Lean statements (`def …_stmt : Prop` in the namespace
`FMS.Statements`) and their proofs. A proof listed with hypotheses takes the named structures of
`FMS.Hypotheses` as explicit arguments; the docstrings of the statements explain how each
statement renders the published one.

## Definition 3.1

```tex
Consider some $k$-player game
with objectives $(\?O_j)_{j\le k}$ and a set $\adstrat$
of admissible strategy profiles.
Let $\eps\ge 0$.
An $\epsilon$-Nash equilibrium
\emph{with respect to} $\adstrat$
is a strategy profile $(\sigma[j])_{j\le k} \in \adstrat$
so that
any unilateral deviation by a player $j$
that yields another profile in $\adstrat$
can at most increase their expected payoff by $\eps$.
That is, for any profile $\sigma'\in \adstrat$ where $\strategy'[i]=\strategy[i]$ for all $i\neq j$,
it holds that
$\ExpOf{\strategy'}{}{\obj_j} \le \ExpOf{\strategy}{}{\obj_j}+\eps$.

In the two-player zero-sum case, a player~$1$ strategy $\sigma$
\emph{$\epsilon$-achieves} $\theta\in\R$ with respect to $\adstrat$
if $(\sigma,\pi)\in\adstrat$ for some $\pi$ and it guarantees an
expected payoff of at least $\theta-\eps$ against all admissible
opponent strategies, that is,
\[
  \inf_{\pi\,\mid\,(\sigma,\pi)\in\adstrat}
  \ExpOf{\sigma,\pi}{}{\obj_1} \ge \theta-\eps.
\]
```

Lean: `FMS.Game.IsEpsNashWrt` and `FMS.Game.EpsAchievesWrt` in `FMS/Defs/Solution.lean`, with
`FMS.Game.IsEpsNashBounded` for the admissible set $\mathcal{B}(\vec b)$
(`FMS.boundedProfiles`, `FMS/Defs/Strategy.lean`). A definition has no proof.

## Theorem 3.2

```tex
For every fixed $k\ge 1$ the following is in \PSPACE.
\begin{enumerate}
    \item Given a $k$-player game, bounds $\vec{b}\in\mathbb Z_+^k$ and $\eps\ge 0$,
        check whether an $\eps$-Nash equilibrium
        exists with respect to $\BSB{\vec{b}}$.
    \item Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, a rational $\theta$ and $\eps\ge 0$, check whether there exists a player~$1$ strategy that $\eps$-achieves value $\theta$
        with respect to $\BSB{\vec{b}}$.
\end{enumerate}
```

Statements (in this file): `theorem_3_2_nash_stmt` (item 1) and `theorem_3_2_achieve_stmt`
(item 2). Proofs: `FMS.Sec6.theorem_3_2_nash` and `FMS.Sec6.theorem_3_2_achieve`.

## Theorem 3.3

```tex
For every fixed $k\ge 1$ the following are in \FNPNP.
\begin{enumerate}
    \item
        Given a $k$-player game, bounds $\vec{b}\in\mathbb Z_+^k$ and $\eps>0$,
        find an $\epsilon$-Nash equilibrium with respect to $\BSB{\vec{b}}$
        (if for some $\eps'\in [0,\eps/3)$,
        an $\eps'$-Nash equilibrium with respect to $\BSB{\vec{b}}$ exists);
    \item
        Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, $\eps>0$ and a rational $\theta$,
        find a strategy that $\eps$-achieves $\theta$ with respect to $\BSB{\vec{b}}$
        (if for some $\eps'\in [0,\eps/3)$,
        some strategy $\epsilon'$-achieves $\theta$ with respect to $\BSB{\vec{b}}$).
\end{enumerate}
```

Statements (`FMS/Statements/Sec7/ApproxSearch.lean`): `theorem_3_3_nash_stmt` (item 1) and
`theorem_3_3_achieve_stmt` (item 2). Proofs: `FMS.Sec7.theorem_3_3_nash` and
`FMS.Sec7.theorem_3_3_achieve`, each with the hypotheses
`FMS.Hypotheses.QuantifierEliminationBound` and `FMS.Hypotheses.SamplePointBound`.

## Theorem 3.4

The theorem refers to simple games, defined just before it:

```tex
Let us call a game \emph{simple} if it is a turn-based reachability game,
with one player or two players and zero-sum objectives, such that
the underlying transition graph is acyclic except for self-loops at absorbing states;
there is a set $U\subseteq\states$ of size a power of two such that, for every action vector,
the next state from the initial state $\state_0$ is chosen uniformly from $U$,
and the rewards and signals are determined by that state; and
for all action vectors $\vec a$ and states $\state\neq \state_0$
the distributions $\trans(\state,\vec a)$ are Dirac.
```

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a one-player simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

*Simple* is `ReachabilityGame.IsSimpleArena` and, for the reward-bearing game,
`Game.IsSimpleArena` (`FMS/Defs/SimpleReachability.lean`). Statements:
`theorem_3_4_padded_simple_stmt` (`FMS/Statements/Sec4/PaddedOnePlayer.lean`: the reduction
with the clause count padded to a power of two) and `theorem_3_4_dyadic_simple_stmt`
(`FMS/Statements/Sec4/SimpleOnePlayer.lean`: `G_φ` is simple when the clause count is a power
of two). Proofs: `FMS.Sec4.theorem_3_4_padded_simple` and `FMS.Sec4.theorem_3_4_dyadic_simple`.
The unpadded construction supplies the threshold, promise, satisfiability and memoryless-value
lemmas in `FMS/Statements/Sec4/OnePlayer.lean`. Hardness is formalised as the correctness of
the Section 4.1 reduction.


## Theorem 3.5

```tex
The following two promise decision problems are $\NP^{\NP}$-hard. Given
$0\le\theta_l<\theta_u\le 1$ in binary encoding and a simple two-player game $G$:
\begin{enumerate}
\item deciding whether the unrestricted game value is at least $\theta_u$,
given that this value is not in $(\theta_l,\theta_u)$;
\item deciding whether the lower value with respect to randomised
memoryless strategies ($\BSB{\vec{1}}$) is at least $\theta_u$,
given that this lower value is not in $(\theta_l,\theta_u)$.
\end{enumerate}
Consequently, approximating either value within a binary-encoded error
is $\NP^{\NP}$-hard.
```

Statements (`FMS/Statements/Sec4/SimpleIrredundant.lean`): `theorem_3_5_simple_stmt` (both
items and the approximation consequence, for the padded instance; behavioural minimax for the
unrestricted value is a premise, `FMS.Hypotheses.BehaviouralMinimax`),
`theorem_3_5_simple_encoded_stmt` (both items on encoded inputs, with the size of the
reduction) and `simple_irredundant_after_g_stmt` (Section 4.2: `⊤` is reached after `g` with
probability `p` under every profile). Proofs: `FMS.SimpleIrredundant.theorem_3_5_simple`,
`FMS.SimpleIrredundant.theorem_3_5_simple_encoded` and `FMS.SimpleIrredundant.after_g`.
The proofs average over the initial draw to transfer value bounds from the auxiliary
game `irGame`. Hardness is formalised as correctness and size of the Section 4.2 reduction.


## Corollary 3.6

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

Statements: `corollary_3_6_simple_stmt` (`FMS/Statements/Sec4/SimpleIrredundant.lean`:
hardness by `theorem_3_5_simple_encoded_stmt`, membership restricted to simple two-player
games); (`FMS/Statements/Sec4/Complete.lean`) `corollary_3_6_search_stmt` and
`corollary_3_6_stmt` (membership for every game acyclic except for absorbing self-loops, which includes the simple games); (`FMS/Statements/Sec4/CompleteSize.lean`)
`corollary_3_6_size_stmt` (the instance size of the membership search). Proofs:
`FMS.Sec4.corollary_3_6_search`, `FMS.Sec4.corollary_3_6_size`, and
`FMS.Sec4.corollary_3_6` and `FMS.SimpleIrredundant.corollary_3_6_simple` with the hypotheses
`FMS.Hypotheses.QuantifierEliminationBound` and `FMS.Hypotheses.SamplePointBound` (through
Theorem 3.3(2)).

## Reductions for Theorem 3.2

The decision problems of Theorem 3.2 reduce to the truth of closed, denominator-cleared real
sentences, built below.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR FMS.FOR.ExFOR

/-- Reduction for item (1). The shared constant block receives a fixed zero threshold. -/
def main1NashSentence {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (ε : InputNumber) : Sentence :=
  (G.nashSentence b (.binary 0) ε).clearDenominators

/-- Reduction for item (2), with both input numbers in the shared constant block. -/
def main1AchieveSentence {states actions signals rewards entries : ℕ}
    (G : GameInput 2 states actions signals rewards entries) (b : Fin 2 → ℕ)
    (θ ε : InputNumber) : Sentence :=
  (G.thresholdSentence b θ ε).clearDenominators

/-- **Theorem 3.2**, item (1). Published statement:

```tex
For every fixed $k\ge 1$ the following is in \PSPACE.
\begin{enumerate}
    \item Given a $k$-player game, bounds $\vec{b}\in\mathbb Z_+^k$ and $\eps\ge 0$,
        check whether an $\eps$-Nash equilibrium
        exists with respect to $\BSB{\vec{b}}$.
    \item Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, a rational $\theta$ and $\eps\ge 0$, check whether there exists a player~$1$ strategy that $\eps$-achieves value $\theta$
        with respect to $\BSB{\vec{b}}$.
\end{enumerate}
```

The formal claim gives correctness of `main1NashSentence`, an explicit polynomial size
bound, and `altDepth ≤ 2` in the sense of at most two nonempty quantifier runs. The constants
`C e` depend only on the fixed `k ≥ 1`. The encoded input size charges the game table,
unary memory bounds and the binary data for `ε`. The Lemma 6.4 constructor also
takes a threshold, so this reduction supplies `.binary 0` in that slot. Its encoding adds
three bits to the size used by `lemma_6_4_size_stmt`, which a constant factor absorbs.
`ε` is a binary or scaled rational `InputNumber` with `0 ≤ ε.value`, cast to `ℝ` for the
payoff comparison. Correctness uses `G.Valid` (the positive-row-sum input class containing
the paper's ANR tables) and `G.Represents game`. The game may have any payoffs. The paper
takes positive bounds $\vec b \in \mathbb{Z}_+^k$; the statement also admits zero bounds, in
which case the reduction gives a false sentence and no bounded profile exists.

The cleared form supplies the integer coefficients required by the real decision procedure.
`Sentence.realize_clearDenominators` preserves truth and `Formula.altDepth_clearDenominators`
preserves depth. The `matrixBounds` conjunct retains Lemma 6.4's bounds on comparison count,
degree and bit lengths of collected integer coefficients. As specified in `Hypotheses.lean`,
Mathlib lacks a PSPACE model and the machine-model consequence is documented here. The
paper's effective construction and serialization give bounded-block integer sign tests of
polynomial length. Applying Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*,
2nd ed. (2006), Remark 13.10, gives the paper's PSPACE conclusion. -/
def theorem_3_2_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (ε : InputNumber),
      let p := main1NashSentence G b ε
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                game.IsEpsNashBounded b (ε.value : ℝ) σ))

/-- **Theorem 3.2**, item (2). Published statement:

```tex
For every fixed $k\ge 1$ the following is in \PSPACE.
\begin{enumerate}
    \item Given a $k$-player game, bounds $\vec{b}\in\mathbb Z_+^k$ and $\eps\ge 0$,
        check whether an $\eps$-Nash equilibrium
        exists with respect to $\BSB{\vec{b}}$.
    \item Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, a rational $\theta$ and $\eps\ge 0$, check whether there exists a player~$1$ strategy that $\eps$-achieves value $\theta$
        with respect to $\BSB{\vec{b}}$.
\end{enumerate}
```

This item fixes `k = 2`, with absolute constants `C e`. The formal claim gives correctness
of `main1AchieveSentence`, an explicit polynomial size bound, and `altDepth ≤ 2` in the
sense of at most two nonempty quantifier runs. The encoded input size charges the game table,
unary memory bounds and the binary data for `θ, ε` through `decisionNumbers`. Both numbers
are binary or scaled rational `InputNumber`s with `0 ≤ ε.value`, cast to `ℝ` for the payoff
comparison. Correctness uses `G.Valid` (the positive-row-sum input class containing the
paper's ANR tables) and `G.Represents game`. The premise `game.IsZeroSum` expresses the
paper's zero-sum restriction by requiring opposite rewards on positive-probability outcomes.
Player `1` is `0 : Fin 2`. The predicate `EpsAchievesWrt` requires an admissible opponent.
The paper takes positive bounds; if either bound is zero, there is no admissible profile and
the reduction gives a false sentence. When only the opponent's bound is zero, the universal
test in Step 3 of the construction of Lemma 6.4 would hold vacuously; Lemma 6.4 makes the
sentence false in that case, and this statement follows it.

The cleared form supplies the integer coefficients required by the real decision procedure.
`Sentence.realize_clearDenominators` preserves truth and `Formula.altDepth_clearDenominators`
preserves depth. The `matrixBounds` conjunct retains Lemma 6.4's bounds on comparison count,
degree and bit lengths of collected integer coefficients. As specified in `Hypotheses.lean`,
Mathlib lacks a PSPACE model and the machine-model consequence is documented here. The
paper's effective construction and serialization give bounded-block integer sign tests of
polynomial length. Applying Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*,
2nd ed. (2006), Remark 13.10, gives the paper's PSPACE conclusion. -/
def theorem_3_2_achieve_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := main1AchieveSentence G b θ ε
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → game.IsZeroSum → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                game.EpsAchievesWrt (boundedProfiles b) (ε.value : ℝ) (θ.value : ℝ) τ))

end FMS.Statements

end
