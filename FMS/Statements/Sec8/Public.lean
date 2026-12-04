module

public import FMS.Hypotheses

/-!
# Public-memory applications: semantic statements (Lemma 8.1, Corollaries 8.3 and 8.5, Theorem 8.4)

Section 8.2 on multi-player concurrent games: Lemma 8.1, Corollary 8.2, Corollary 8.3,
Theorem 8.4 and Corollary 8.5.

This file states the semantic (non-complexity) claims of these results. The search and
decision claims of Corollaries 8.2, 8.3 (second sentence), 8.5 and Theorem 8.4 are stated
in `FMS/Statements/Sec8/PublicComplexity.lean`, on encoded public-memory inputs.

Conventions shared by the statements below.

* A perfect-information concurrent game is a finite fully observed `ObservedGame k X A L`
  (`FMS/Defs/Applications/Observed.lean`): the state `X` is the whole public observation,
  the stage label `L` (the reward vector for `Game.asObserved`) is observed with the joint
  action, and policies read the full public history. A game `G : Game k S A Sig` with
  `G.IsPerfectInformation` is the instance `G.asObserved`, whose state is the current game
  state and signal vector. The statements quantify over every finite `ObservedGame`, which
  contains these instances. Action sets may depend on the player.
* `PBSB(b)` is the public-mode expansion `G.withPublicModes b initial` with stationary rows
  `p : PublicRows X A b`: an action row and an own-action-dependent update row, both
  reading the current public state and the public-mode vector at the start of the stage.
  The profile is `p.paired`. Player `i` has exactly the modes `Fin (b i)`.
* An *ordinary* `ε`-Nash equilibrium allows every behavioural deviation in the expanded
  game (`fun _ => Set.univ`): arbitrary additional private memory, the same public-mode
  sets and observation rules (the paragraph before Lemma 8.1). Deviations within `PBSB(b)` are
  `publicDeviations b`. In both cases `ObservedGame.IsPublicEpsNash` lets the deviator
  choose its own initial mode, while the other players' initial modes and rows are fixed.
* Lean player `i : Fin k` is the paper's player `i + 1`.
* The external results cited by the paper are explicit premises from `FMS.Hypotheses`.
-/

@[expose] public section

namespace FMS.Statements

open FMS.ObservedGame

/-- Deviations of player `i` within `PBSB(b)`: a public finite-memory strategy with action
and update rows on the current public state and mode vector, as in the definition of
`PBSB(b)` before Lemma 8.1. The deviator's initial mode is quantified in
`ObservedGame.IsPublicEpsNash`. -/
def publicDeviations {k : ℕ} {X L : Type*} {A : Fin k → Type*} [Fintype X]
    [∀ i, Fintype (A i)] (b : Fin k → ℕ) (i : Fin k) :
    Set (Policy (X × Modes b) (fun j => A j × Fin (b j)) L i) :=
  {q | ∃ p : PublicRows X A b, q = fun _ => p.paired i}

/-- Project a trace of the public-mode expansion to the original game: keep the state, the
original joint action and the label, and forget the public modes. -/
def forgetModes {k : ℕ} {X L : Type*} {A : Fin k → Type*} {b : Fin k → ℕ}
    (ω : Trace (X × Modes b) (fun j => A j × Fin (b j)) L) : Trace X A L :=
  fun t => ((ω t).1.1, (ω t).2.map fun al => (fun j => (al.1 j).1, al.2))

/-- **Lemma 8.1**. Published text, with the class it uses (defined just before the lemma):

```tex
Formally, for a $k$-player game and vector $\vec{b}\in \mathbb Z_+^k$, let $\PBSB{\vec{b}}$
denote the set of all strategy profiles wherein each player~$i$ uses a
public finite-memory strategy with at most $\vec{b}[i]$ modes. Each player
observes the vector of public memory modes, but only its owner updates
a player's mode, and strategies in this class use no additional private
memory. A profile fixes the initial public modes, and a deviating player
may also change its own initial mode.
As in Section 2, action selection uses the
current signal and memory modes, and memory update additionally
uses the player's own selected action.
Both functions use the public-mode vector from the start of
the stage, and the updated public modes are revealed before the
next stage's action selection. Unrestricted
deviations may use arbitrary additional private memory, but retain
the same public-mode sets and observation rules.

\begin{lemma}
In a perfect-information concurrent mean-payoff game, a profile
$\sigma\in\PBSB{\vec b}$ is an ordinary $\eps$-Nash
equilibrium if and only if it is an $\eps$-Nash equilibrium
with respect to $\PBSB{\vec b}$.
\end{lemma}
```

Reading choices.
* The game is a finite `ObservedGame` (module docstring); player `i`'s mean payoff is
  `meanObjective (reward i)`, the pathwise liminf of the average of `reward i` applied to
  the stage labels, so the expected payoff is `𝔼[liminf_N (1/N) ∑_{t<N} c_t[i]]` as in
  Section 2.
* The profile `σ ∈ PBSB(b)` is `p.paired` with initial modes `initial`. The left side
  allows all behavioural deviations, the right side deviations in `publicDeviations b`.
* `ε` ranges over all reals. The paper's `ε ≥ 0` is a special case, and the equivalence
  compares the same suprema of deviation payoffs for every `ε`.
* If some `b i = 0` there is no `initial`, so the statement is vacuous, as `PBSB(b)` is
  empty (the paper takes `b ∈ ℤ₊^k`). Empty action sets likewise leave no rows.
* The proof cites Puterman [Put1994] for a deterministic memoryless optimal response in the
  fully observed response MDP; this is the premise `Hypotheses.FiniteAverageMDP`. Relating
  its expected-average criterion to the pathwise liminf is a proof obligation, discharged in
  the proof of this statement. -/
def lemma_8_1_stmt : Prop :=
  Hypotheses.FiniteAverageMDP →
    ∀ {k : ℕ} {X L : Type} {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
      (G : ObservedGame k X A L) (reward : Fin k → L → ℝ) (b : Fin k → ℕ)
      (initial : Modes b) (p : PublicRows X A b) (ε : ℝ),
      G.IsPublicEpsNash b initial (fun _ => Set.univ)
          (fun i => meanObjective (reward i)) ε p.paired ↔
        G.IsPublicEpsNash b initial (publicDeviations b)
          (fun i => meanObjective (reward i)) ε p.paired

/-- **Corollary 8.3**, existence part. Published text, with the setting from the start of
its subsection:

```tex
These are multi-player concurrent games where each player has a separate
safety objective, that is, wants the play to remain in a given subset of
the states.
...
\begin{corollary}
For every fixed $k\geq 1$, every $k$-player stay-in-a-set game has an
ordinary Nash equilibrium in $\PBSB{(2^k,\ldots,2^k)}$.
Given such a game and a positive rational $\eps$ encoded in binary,
an ordinary $\eps$-Nash equilibrium in this class can be computed in \FNPNP.
\end{corollary}
```

This statement formalises the first sentence. The second sentence (the `FNP^NP` search) is
stated in `FMS/Statements/Sec8/PublicComplexity.lean`.

Reading choices.
* A `k`-player stay-in-a-set game is a finite `ObservedGame k X A L` with safe sets
  `safe : Fin k → Set X`; player `i`'s payoff is the indicator that every visited state,
  including the initial one, lies in `safe i` (`safetyObjective`, read on the original
  state component of the expanded game).
* Action sets are nonempty (`[∀ i, Nonempty (A i)]`): in the paper's games every player
  selects an action at every stage (Section 2). Labels are arbitrary
  and play no role in the objective.
* A Nash equilibrium is an ordinary `0`-Nash equilibrium. The class has exactly `2 ^ k`
  modes per player, which contains every strategy with at most `2 ^ k` modes up to
  renaming; an equilibrium is produced in it.
* The proof cites [SS2002, Remark 3.2] for a stationary equilibrium of the survival-bit
  augmentation; this is the premise `Hypotheses.PersistentSafetyEquilibrium`, applied to
  `G.withSurvival safe`. -/
def corollary_8_3_exists_stmt : Prop :=
  Hypotheses.PersistentSafetyEquilibrium →
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {X L : Type} {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
        [∀ i, Nonempty (A i)] (G : ObservedGame k X A L) (safe : Fin k → Set X),
        ∃ (initial : Modes (fun _ : Fin k => 2 ^ k))
          (p : PublicRows X A (fun _ : Fin k => 2 ^ k)),
          G.IsPublicEpsNash (fun _ => 2 ^ k) initial (fun _ => Set.univ)
            (fun i => safetyObjective {y | y.1 ∈ safe i}) 0 p.paired

/-- **Theorem 8.4**, bound-preserving deviations. This is the claim proved in the first
paragraph of the proof, which the search part of the theorem uses. Published text of the
theorem and of that paragraph:

```tex
\begin{theorem}[Bound-preserving approximation]
For every fixed $k\geq 1$, given as input a $k$-player stay-in-a-set game
$G$, a positive rational $\eps$ encoded in binary, and unary-encoded
public-memory bounds $\vec{b}\in\mathbb Z_+^k$, if $G$ has an ordinary
$\eps'$-Nash equilibrium in $\PBSB{\vec b}$ for some
$\eps'\in[0,\eps/3)$, then an ordinary $\eps$-Nash equilibrium
in $\PBSB{\vec b}$ can be found in \FNPNP.
\end{theorem}
\begin{proof}
We first show that deviations within $\PBSB{\vec b}$ suffice, as in
Lemma 8.1. Fix player $i$ and the opponents'
public-memory strategies. Player~$i$'s response problem is a fully
observed MDP on $(v,\vec s,\vec m)$, as in that proof, now with the
objective of staying in its safe set. Making every state whose game state
lies outside this set absorbing with reward $0$, and giving all other
states reward $1$, turns it into a mean-payoff MDP with the same optimal
value, as player~$i$'s payoff is fixed once it has left the set. A
deterministic memoryless optimal policy exists \cite{Put1994} and lies in
$\PBSB{\vec b}$. Hence a profile in $\PBSB{\vec b}$ is an ordinary
$\eps$-Nash equilibrium if and only if it is one with respect to
$\PBSB{\vec b}$.
...
\end{proof}
```

The `FNP^NP` search of the theorem itself is stated in
`FMS/Statements/Sec8/PublicComplexity.lean`.

Reading choices.
* Game, safety objective and the two deviation classes as in `lemma_8_1_stmt`
  and `corollary_8_3_exists_stmt`. `ε` ranges over all reals, as there.
* The premise is Puterman [Put1994] (`Hypotheses.FiniteAverageMDP`); the stopped MDP with
  the 0/1 state reward is `ObservedGame.stopOutside` in the proof. -/
def theorem_8_4_deviations_stmt : Prop :=
  Hypotheses.FiniteAverageMDP →
    ∀ {k : ℕ} {X L : Type} {A : Fin k → Type} [Fintype X] [Fintype L] [∀ i, Fintype (A i)]
      (G : ObservedGame k X A L) (safe : Fin k → Set X) (b : Fin k → ℕ)
      (initial : Modes b) (p : PublicRows X A b) (ε : ℝ),
      G.IsPublicEpsNash b initial (fun _ => Set.univ)
          (fun i => safetyObjective {y | y.1 ∈ safe i}) ε p.paired ↔
        G.IsPublicEpsNash b initial (publicDeviations b)
          (fun i => safetyObjective {y | y.1 ∈ safe i}) ε p.paired

/-- **Corollary 8.5**, the bounded public-memory witness. This is the claim of the proof that
the premise of Corollary 8.2(2) holds with a polynomial bound `B`. Published text of the
corollary and of that claim:

```tex
In a quitting game \cite{SV2001,SV2003}, each player chooses Continue
or Stop at the sole non-absorbing state. The first non-empty set $S$ of
players choosing Stop determines the absorbing payoff vector $r_S$.
Continuing forever has payoff zero.
...
\begin{corollary}
For every fixed $k\geq1$, given a $k$-player quitting game with
$r_{\{i\}}^i=1$ and $r_S^i\leq1$ if $i\in S$, and $\eps>0$,
an ordinary $\eps$-Nash equilibrium in $\PBSB{(B,\ldots,B)}$
can be computed in \FNPNP, for some bound $B$ polynomial in the input length.
Rewards and $\eps$ are rational, with numerators and positive
denominators encoded in unary and signs given separately.
\end{corollary}
...
This gives an equilibrium using at most $B$ deterministically advancing
public modes per player and with regret
\[
 h^{1/6}\leq\min\{\eps,1\}/6<\eps/3.
\]
Minimality of $L$ gives $h>2^{-40}\min\{A^{-120},(\min\{\eps,1\}/6)^6\}$,
so $1/\eta$ and, for fixed $k$, $B$ are polynomial in $r_{\max}$ and
$\max\{1,1/\eps\}$. Unary input bounds the latter two quantities
by its length, so $B$ has a polynomial-length unary encoding.
We can now apply Corollary 8.2 with unary bound $B$.
```

The `FNP^NP` search of the corollary itself is `corollary_8_5_stmt` in
`FMS/Statements/Sec8/PublicComplexity.lean`.

Reading choices.
* The quitting game is `QuitRewards.game`: state `∅` is the non-absorbing state and a
  nonempty state is the first stop set; action `true` is Stop. Player `i`'s payoff is
  `QuitRewards.objective`, the payoff of the first nonempty stop set and `0` if nobody ever
  stops, read on the original component of the expanded trace (`forgetModes`).
* The rewards and `ε` are rationals `r`, `ε`; the input length is
  `QuitRewards.unaryInputSize r ε` (unary numerators and denominators, one sign bit each).
  The normalisation `r_{{i}}^i = 1`, `r_S^i ≤ 1` for `i ∈ S` is `QuitRewards.IsNormalized`.
* "Polynomial in the input length" for fixed `k`: `C e` are quantified after `k`, and
  `B ≤ C * (size + 1) ^ e`, as in the Section 7 statements. The proof's
  `B = (1 + ⌈4ρk/η²⌉)^k` is `QuitRewards.gridModeBound` at the least admissible `L`.
* The witness is in `PBSB(B,…,B)` with Dirac update rows ("deterministically advancing")
  and is an ordinary `ε'`-equilibrium for some `ε' ∈ [0, ε/3)`, exactly the premise of
  Corollary 8.2(2).
* The premises are [SV2001, Props. 2.2–2.3] (`Hypotheses.QuittingContinuationCycle`) and
  [SV2001, Prop. 2.4] (`Hypotheses.QuittingStageToEquilibrium`), as cited by the proof. -/
def corollary_8_5_witness_stmt : Prop :=
  Hypotheses.QuittingContinuationCycle → Hypotheses.QuittingStageToEquilibrium →
    ∀ (k : ℕ), 1 ≤ k → ∃ C e : ℕ,
      ∀ (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ), 0 < ε →
        QuitRewards.IsNormalized (fun s i => (r s i : ℝ)) →
        ∃ B : ℕ, B ≤ C * (QuitRewards.unaryInputSize r ε + 1) ^ e ∧
          ∃ (initial : Modes (fun _ : Fin k => B))
            (p : PublicRows (Finset (Fin k)) (fun _ : Fin k => Bool) (fun _ : Fin k => B))
            (ε' : ℝ),
            0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧ (∀ i x m a, (p.up i x m a).IsDirac) ∧
            (QuitRewards.game (k := k)).IsPublicEpsNash (fun _ => B) initial
              (fun _ => Set.univ)
              (fun i ω => QuitRewards.objective (fun s j => (r s j : ℝ)) i (forgetModes ω))
              ε' p.paired

end FMS.Statements

end
