module

public import FMS.Defs.ReachabilityMeanPayoff
public import FMS.Defs.PlayMeasure
public import FMS.Statements.Sec4.Irredundant
public import FMS.Statements.Sec7.ApproxSearch

/-!
# Corollary 3.6, and reachability as mean payoff

Sources in the paper:

* Corollary 3.6 (Section 3), proved at the end of Section 4.2;
* Theorem 3.5, whose promise problem (2) the corollary is about, frozen as
  `theorem_3_5_*_stmt` (`FMS/Statements/Sec4/Irredundant.lean`);
* Theorem 3.3, whose search (2) the proof runs, frozen as `theorem_3_3_achieve_stmt`
  (`FMS/Statements/Sec7/ApproxSearch.lean`);
* the bounded-horizon reachability semantics and the translation
  `ReachabilityGame.toZeroSumMeanPayoff` (absorb the target, then reward `+1`/`-1` for the
  two players on entering and staying in the target): `FMS/Defs/ReachabilitySolution.lean`,
  `FMS/Defs/ReachabilityMeanPayoff.lean`.

**Corollary 3.6**.

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

Its proof (Section 4.2):

```tex
Hardness is Theorem 3.5, since the games $G_\phi$ meet the
input convention of Section 3.
For membership, let $G$ and $0\le\theta_l<\theta_u\le1$ be an input of
Theorem 3.5(2). Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value. We run the search of Theorem 3.3(2) with
$\vec b=\vec1$, threshold $\theta=\theta_u$ and $\eps=(\theta_u-\theta_l)/2$.
If the lower value with respect to $\BSB{\vec1}$ is at least $\theta_u$, then
some memoryless player~$1$ strategy $(\eps/4)$-achieves $\theta_u$ with
respect to $\BSB{\vec1}$, so the promise holds and the search has an
accepting computation.
If the lower value is at most $\theta_l$, then no memoryless strategy
guarantees more than $\theta_l<\theta_u-\eps$ against all memoryless opponents.
Every output of the search $\eps$-achieves $\theta_u$
(Lemma 7.15, whose first item does not rely on the
promise), so the search has no accepting computation.
Hence deciding whether an accepting computation exists solves the
problem, and this is in $\NP^{\NP}$.
For the second claim, an $\FNP$ machine with the same guarantees would
decide the problem in the same way in $\NP$.
```

## How the corollary is formalised

Mathlib has no NP^NP, FNP or machine model. As for Theorem 3.2 (`FMS/Statements/Main.lean`)
and Theorem 3.3, the complexity claim is formalised as correctness of the reduction of the
proof plus explicit bounds, and the machine-model step is documented, not claimed.

* **Hardness** is Theorem 3.5(2), `theorem_3_5_2_stmt` (correctness of
  the many-one reduction from IRREDUNDANT). It is not restated. "The games `G_φ` meet the
  input convention" needs an input encoding of `ReachabilityGame` (see "Not stated" below).
* **Membership** (`corollary_3_6_stmt`): for every input `(G, T, θ_l, θ_u)` of
  Theorem 3.5(2) and every valid ANR encoding `R` of the translated mean-payoff game
  `G.toZeroSumMeanPayoff T`, the search of Theorem 3.3(2) on `R` with `𝐛 = 1⃗`,
  `θ = θ_u`, `ε = (θ_u-θ_l)/2` (precisions, scaling and evaluators exactly as in
  `theorem_3_3_achieve_stmt`) has an accepting guess iff the memoryless lower value is at
  least `θ_u`, under the promise. The guess and certificate budgets of Theorem 3.3 are
  restated, so the statement contains the NP oracle and the FNP^NP search of the membership
  proof.
* **"In particular"** (`corollary_3_6_search_stmt`): the decision
  argument uses only the two guarantees of Theorem 3.3(2) (outputs `ε`-achieve `θ_u`, without
  the promise; under the promise an accepting output exists). So it is stated for an
  arbitrary acceptance predicate with these two guarantees, which covers "an FNP machine with
  the same guarantees". Concluding `NP = NP^NP` from it is the machine-model step (an FNP
  machine with these guarantees gives an NP algorithm for an NP^NP-complete problem), which
  is documented, not claimed.
* **Bridge** (`toZeroSumMeanPayoff_playPayoff_eq_reachProb_stmt`,
  `toZeroSumMeanPayoff_payoff_eq_reachProb_stmt`, `toZeroSumMeanPayoff_epsAchieves_iff_stmt`):
  "turns the reachability objective into a mean-payoff objective without changing any value".
  The pathwise identity `toZeroSumMeanPayoff_MPR_eq_hit` is in `Defs`; these statements lift
  it to expectations (play measure and induced chain) and to the one-mode classes used by the
  corollary.

## Conventions

* Player 1 (maximiser, reaches the target) is `0 : Fin 2`; player 2 is `1 : Fin 2`.
* "A two-player zero-sum partial-information reachability game whose transition graph is
  acyclic except for self-loops at absorbing states" is `G : ReachabilityGame 2 S A Sig` with
  target `T : Finset S` and `IsAcyclicExceptAbsorbing G` (defined with the Theorem 3.5
  statements). Its reachability probability is evaluated at any horizon `N` with
  `G.IsAbsorbedWithin N` (`FMS/Defs/ReachabilitySolution.lean`: statements must carry it);
  every statement quantifies over all such `N`, as the Theorem 3.5 statements do. For a
  finite acyclic-except-absorbing game such an `N` exists (`N = card S`); this general fact is
  not restated.
* "The lower value with respect to randomised memoryless strategies (`𝔅(1⃗)`)" is
  `G.lowerValue T N HistoryStrategy.memoryless HistoryStrategy.memoryless`, as in
  `theorem_3_5_2_stmt`. In the translated mean-payoff game, `𝔅(1⃗)` is
  `boundedProfiles ![1, 1]` (one-mode implementations), as in Theorem 3.3 with `𝐛 = 1⃗`.
* The thresholds `θ_l, θ_u` are given in binary: the variables `l u : ℚ`, encoded as
  `InputNumber.binary`. `ε = (u-l)/2 : ℚ` is binary too.
* The translation pays on entry to the target as well as on its self-loops; this adds at most
  one step to a finite prefix and does not change the mean payoff (module docstring of
  `FMS/Defs/ReachabilityMeanPayoff.lean`). It also makes the target absorbing first
  (`absorbTarget`), which is the proof's "Making the target states absorbing". The paper's
  proof also lets the absorbing self-loops emit a unique dummy signal; the play-level
  identities below hold for the translation as defined, for every profile.

## Not stated

The instance-size half of membership and the input-convention half of hardness need an input
encoding of reachability games, which this formalisation does not define. They would need,
in `FMS/Defs/`:

1. an encoded reachability game (e.g. `ReachabilityInput k states actions signals entries`,
   the reward-free analogue of `GameInput`: precision, initial state and signals, entries with
   source, action vector, signal vector, target and an ANR coefficient), with `Valid`,
   `HasANR`, `Represents : ReachabilityGame k (Fin states) (Fin actions) (Fin signals) → Prop`
   and `inputSize` (charging the binary thresholds `θ_l, θ_u`);
2. the encoded translation `ReachabilityInput 2 … → Finset (Fin states) →
   GameInput 2 states actions signals 3 entries'` (absorb the target with Dirac rows emitting
   the initial signals, reward literals `-1, 0, 1` in binary), preserving `Valid` and `HasANR`
   and representing `G.toZeroSumMeanPayoff T`; its size is then a statement
   (`entries' ≤ entries + |T|·actions²`, `gameSize` linear in the input size);
3. a relabelling of `IRState n m k`, `IRSig n m` to `Fin` and an encoded `G_φ` (exact uniform
   ANRs, Section 4.2) with a polynomial size bound in `n, m`, and the `O(m + log m)` binary
   sizes of `θ_l = p - η`, `θ_u = p`.

With these, the size statements (membership: the composed input length of the search is
polynomial in the reachability input length; hardness: `G_φ` is a valid encoded input of
polynomial size) could be added to this file. The membership statement below is correct for
**every** valid ANR encoding `R` of the translated game, so it composes with item 2.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR.ExFOR
open FMS.Statements.IrredundantLB (IsAcyclicExceptAbsorbing)

universe u v w

/-- **Reachability as mean payoff, play level**. Section 4.2, proof of Corollary 3.6
(unnumbered):

```tex
Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value.
```

Formalisation. "Without changing any value" is stated payoff-wise for **every** behavioural
profile `ρ` (so every class-relative value, being a sup/inf of these payoffs, is unchanged):
in the translated game `G.toZeroSumMeanPayoff T`, player 1's expected mean payoff under the
play measure (`Game.playPayoff`, the liminf of average rewards) is the probability of
reaching `T`, and player 2's is its negative (the zero-sum form; the paper's player 2
minimises the reachability probability). The reachability probability is that of the
**original** game `G` at any horizon `n` with `G.IsAbsorbedWithin n`. -/
def toZeroSumMeanPayoff_playPayoff_eq_reachProb_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] (G : ReachabilityGame 2 S A Sig) (T : Finset S) (n : ℕ),
    G.IsAbsorbedWithin n → ∀ ρ : HistoryProfile 2 A Sig,
      (G.toZeroSumMeanPayoff T).playPayoff ρ 0 = G.reachProb T n ρ ∧
      (G.toZeroSumMeanPayoff T).playPayoff ρ 1 = -G.reachProb T n ρ

/-- **Reachability as mean payoff, induced-chain level**. Section 4.2, proof of
Corollary 3.6 (unnumbered):

```tex
Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value.
```

Formalisation. The same identity for the payoff `Game.payoff` of a finite-memory profile
(the induced-chain semantics that the Theorem 3.3 search evaluates): player 1's payoff in
`G.toZeroSumMeanPayoff T` under `σ` is the probability of reaching `T` in `G` under the
canonical behavioural representative `σ.toHistoryProfile`, player 2's is its negative. -/
def toZeroSumMeanPayoff_payoff_eq_reachProb_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] [DecidableEq Sig] (G : ReachabilityGame 2 S A Sig) (T : Finset S) (n : ℕ),
    G.IsAbsorbedWithin n → ∀ σ : FMProfile 2 A Sig,
      (G.toZeroSumMeanPayoff T).payoff σ 0 = G.reachProb T n σ.toHistoryProfile ∧
      (G.toZeroSumMeanPayoff T).payoff σ 1 = -G.reachProb T n σ.toHistoryProfile

/-- **Reachability as mean payoff, one-mode `ε`-achieving**. Section 4.2, proof of
Corollary 3.6 (unnumbered):

```tex
Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value.
```

It is used in the proof as follows:

```tex
If the lower value with respect to $\BSB{\vec1}$ is at least $\theta_u$, then
some memoryless player~$1$ strategy $(\eps/4)$-achieves $\theta_u$ with
respect to $\BSB{\vec1}$, so the promise holds and the search has an
accepting computation.
If the lower value is at most $\theta_l$, then no memoryless strategy
guarantees more than $\theta_l<\theta_u-\eps$ against all memoryless opponents.
```

Formalisation. For a one-mode implementation `σ` of player 1 (`σ ∈ boundedStrategies 1`),
`σ` `ε`-achieves `θ` with respect to `𝔅(1⃗)` (`boundedProfiles ![1, 1]`) in the translated
mean-payoff game iff its behavioural strategy `ε`-achieves `θ` in the reachability game with
respect to memoryless profiles (`historyProfiles` of `HistoryStrategy.memoryless` for both
players, `ReachabilityGame.EpsAchievesWrt`). Both sides include the existence of an admissible
opponent (Definition 3.1). `ε, θ` are arbitrary reals. -/
def toZeroSumMeanPayoff_epsAchieves_iff_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] [DecidableEq Sig] (G : ReachabilityGame 2 S A Sig) (T : Finset S) (n : ℕ),
    G.IsAbsorbedWithin n → ∀ (ε θ : ℝ) (σ : FMStrategy A Sig), σ ∈ boundedStrategies 1 →
      ((G.toZeroSumMeanPayoff T).EpsAchievesWrt (boundedProfiles ![1, 1]) ε θ σ ↔
        G.EpsAchievesWrt T n
          (historyProfiles ![HistoryStrategy.memoryless, HistoryStrategy.memoryless])
          ε θ σ.toHistoryStrategy)

/-- **Corollary 3.6**, the decision argument for any search with the guarantees of
Theorem 3.3(2).

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

Proof steps formalised here (the full proof is quoted in the module docstring):

```tex
We run the search of Theorem 3.3(2) with
$\vec b=\vec1$, threshold $\theta=\theta_u$ and $\eps=(\theta_u-\theta_l)/2$.
If the lower value with respect to $\BSB{\vec1}$ is at least $\theta_u$, then
some memoryless player~$1$ strategy $(\eps/4)$-achieves $\theta_u$ with
respect to $\BSB{\vec1}$, so the promise holds and the search has an
accepting computation.
If the lower value is at most $\theta_l$, then no memoryless strategy
guarantees more than $\theta_l<\theta_u-\eps$ against all memoryless opponents.
Every output of the search $\eps$-achieves $\theta_u$
(Lemma 7.15, whose first item does not rely on the
promise), so the search has no accepting computation.
Hence deciding whether an accepting computation exists solves the
problem, and this is in $\NP^{\NP}$.
For the second claim, an $\FNP$ machine with the same guarantees would
decide the problem in the same way in $\NP$.
```

Formalisation (see also the module docstring).

* **Input of Theorem 3.5(2)**: `G : ReachabilityGame 2 S A Sig`, target `T`,
  `IsAcyclicExceptAbsorbing G`, binary thresholds `θ_l, θ_u` (the variables `l u : ℚ`) with
  `0 ≤ l < u ≤ 1`, and the promise `¬ (l < V ∧ V < u)` for `V` the memoryless lower value at a horizon `N` with
  `G.IsAbsorbedWithin N`.
* **"The same guarantees"** as Theorem 3.3(2) on the translated game
  `G.toZeroSumMeanPayoff T` with `𝐛 = 1⃗`, `θ = u` and `ε = (u-l)/2`: a predicate `Acc` on
  player 1 implementations ("is an output of an accepting computation") such that every
  accepted `σ` `ε`-achieves `u` with respect to `𝔅(1⃗)` **without** assuming the promise (as
  the proof requires, and as `theorem_3_3_achieve_stmt` provides), and such that
  `Acc` holds for some `σ` whenever some strategy `ε'`-achieves `u` for a real
  `ε' ∈ [0, ε/3)` (the promise of Theorem 3.3(2)).
* **Conclusion**: an accepting computation exists iff `V ≥ u`. The search of Theorem 3.3(2)
  is one such `Acc` (`corollary_3_6_stmt`); an FNP machine with the same
  guarantees is another. "Then NP = NP^NP" is the machine-model consequence (an NP algorithm
  for an NP^NP-hard problem), documented, not claimed.
* `0 ≤ l` and `u ≤ 1` are the theorem's hypotheses; the argument uses only `l < u`. -/
def corollary_3_6_search_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] [DecidableEq Sig] (G : ReachabilityGame 2 S A Sig) (T : Finset S)
    (l u : ℚ),
    IsAcyclicExceptAbsorbing G → 0 ≤ l → l < u → u ≤ 1 →
    ∀ N : ℕ, G.IsAbsorbedWithin N →
      let V := G.lowerValue T N HistoryStrategy.memoryless HistoryStrategy.memoryless
      let ε : ℚ := (u - l) / 2
      ¬ ((l : ℝ) < V ∧ V < (u : ℝ)) →
      ∀ Acc : FMStrategy A Sig → Prop,
        (∀ σ, Acc σ → (G.toZeroSumMeanPayoff T).EpsAchievesWrt (boundedProfiles ![1, 1])
          (ε : ℝ) (u : ℝ) σ) →
        ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
            ∃ σ, (G.toZeroSumMeanPayoff T).EpsAchievesWrt (boundedProfiles ![1, 1])
              ε' (u : ℝ) σ) → ∃ σ, Acc σ) →
        ((∃ σ, Acc σ) ↔ (u : ℝ) ≤ V)

/-- **Corollary 3.6**, membership.

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

Membership part of the proof (the full proof is quoted in the module docstring):

```tex
For membership, let $G$ and $0\le\theta_l<\theta_u\le1$ be an input of
Theorem 3.5(2). Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value. We run the search of Theorem 3.3(2) with
$\vec b=\vec1$, threshold $\theta=\theta_u$ and $\eps=(\theta_u-\theta_l)/2$.
[...]
Hence deciding whether an accepting computation exists solves the
problem, and this is in $\NP^{\NP}$.
```

Formalisation (see also the module docstring). "In NP^NP" is formalised, as for Theorems 3.2
and 3.3, as correctness of the fixed search plus the explicit bounds on its guesses and
oracle certificates; the machine-model step is documented.

* **Input**: `G : ReachabilityGame 2 (Fin states) (Fin actions) (Fin signals)` with target
  `T`, `IsAcyclicExceptAbsorbing G`, binary `l u : ℚ` with `0 ≤ l < u ≤ 1`, a horizon `N`
  with `G.IsAbsorbedWithin N`, and the promise on `V`, the memoryless lower value.
* **The translated input**: any `R : GameInput 2 states actions signals rewards entries` with
  `R.Valid`, `R.HasANR`, binary reward literals and `R.Represents (G.toZeroSumMeanPayoff T)`
  (the input convention of Theorem 3.3). The statement holds for every such encoding; that
  one of polynomial size exists and is computable is not stated (module docstring,
  "Not stated").
* **The search** is that of `theorem_3_3_achieve_stmt` with `𝐛 = ![1, 1]`, `θ = u`,
  `ε = (u-l)/2`: input length `L = R.inputSize 𝐛 (decisionNumbers (.binary u) (.binary ε))`,
  precisions `bits = c * (L+1)^e`, `bits' = c * (L+bits+1)^e`, scale `s = main2Scale ε`
  (`ε ≤ 1/2`, and `s = 2` only for `l = 0, u = 1`), scaled input `Rs = main2ScaledInput R s`,
  tolerance `δ = ε/(3s)`, threshold `u/s`, and every evaluator implementing the construction
  on `(Rs, gs)` (one exists). "An accepting computation exists" is
  `ApproxSearch.AchieveSucceeds eval 𝐛 (u/s) δ bits bits'`.
* **Correctness**: it holds iff `V ≥ u`. **Bounds**: the guess and certificate budgets of
  Theorem 3.3(2) at these parameters, polynomial in `L` with absolute constants `c e`; with
  them the oracle language is in NP and the search decides the promise problem in NP^NP
  (machine-model step, documented in `theorem_3_3_achieve_stmt`). -/
def corollary_3_6_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : ReachabilityGame 2 (Fin states) (Fin actions) (Fin signals))
      (T : Finset (Fin states))
      (R : GameInput 2 states actions signals rewards entries) (l u : ℚ),
      let b : Fin 2 → ℕ := ![1, 1]
      let ε : ℚ := (u - l) / 2
      let L := R.inputSize b (decisionNumbers (InputNumber.binary u) (InputNumber.binary ε))
      let bits := c * (L + 1) ^ e
      let bits' := c * (L + bits + 1) ^ e
      let s := main2Scale ε
      let Rs := main2ScaledInput R s
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented bits (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits bits ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) bits) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented bits' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits bits' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) bits') ∧
      ApproxSearch.strategyBits actions signals (b 0) bits ≤ c * (L + bits' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) bits' ≤ c * (L + bits' + 1) ^ e ∧
      (IsAcyclicExceptAbsorbing G → 0 ≤ l → l < u → u ≤ 1 →
        R.Valid → R.HasANR → R.Represents (G.toZeroSumMeanPayoff T) →
        (∀ r, ∃ q, R.reward r = InputNumber.binary q) →
        ∀ N : ℕ, G.IsAbsorbedWithin N →
          let V := G.lowerValue T N HistoryStrategy.memoryless HistoryStrategy.memoryless
          ¬ ((l : ℝ) < V ∧ V < (u : ℝ)) →
          ∃ gs : Game 2 (Fin states) (Fin actions) (Fin signals), Rs.Represents gs ∧
            (∃ eval, ApproxSearch.Implements Rs gs b bits bits' δ eval) ∧
            ∀ eval, ApproxSearch.Implements Rs gs b bits bits' δ eval →
              (ApproxSearch.AchieveSucceeds eval b (u / s) δ bits bits' ↔ (u : ℝ) ≤ V))

end FMS.Statements

end
