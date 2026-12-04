module

public import FMS.Hypotheses
public import FMS.Defs.FORClear
public import FMS.Defs.PlayMeasure
public import FMS.Defs.Applications.DiscountInput
public import FMS.Defs.Applications.ValueSentence
public import FMS.Defs.Applications.OneSidedSearch

/-!
# Section 8.3: Corollaries 8.6 and 8.7, complexity statements

Corollary 8.6 (approximating zero-sum values) and Corollary 8.7 (memoryless `ε`-optimal
strategies) for two-player zero-sum concurrent games. The encodings are those of
`FMS/Defs/Applications/DiscountInput.lean`, `ValueSentence.lean`, `OneSidedSearch.lean` and
`RewardInput.lean`, whose module docstrings document the design and the deviations from the
paper's encoding. Corollary 8.8 is in `TailComplexity.lean`.

Conventions shared by the statements of this file.

* **Pattern.** As in `FMS/Statements/Sec8/PublicComplexity.lean` (Theorems 3.2 and 3.3): a
  decision claim is the truth of a concrete sentence with explicit bounds; a search claim is a
  concrete acceptance relation read through evaluators implementing the fixed §7.4
  construction, with soundness and completeness for every implementing evaluator and the
  existence of one. PSPACE, exponential time and FNP^NP are documented, not claimed.
* **Game and players.** `game : Game 2 (Fin states) (Fin actions) (Fin signals)` with
  `G.Represents game`, `game.IsPerfectInformation` and `game.IsZeroSum`. Player 1 is
  `0 : Fin 2`, player 2 is `1 : Fin 2`. Both optimisation directions use the scalar payoff of
  player 1.
* **Semantics: the paper's strategies.** Payoffs against arbitrary strategies use the play
  measure: `game.playPayoff ![τ, η] 0` is the expected liminf of player 1's average reward when
  player 1 uses the behavioural strategy `τ` and player 2 uses `η` (`HistoryStrategy`: a
  function of the personal history of own signals and actions, the paper's strategies). A
  finite-memory strategy `σ` plays as `σ.toHistoryStrategy`. A *memoryless* strategy is an
  `FMStrategy` with one mode (`IsMemoryless`), reading the current signal
  `(a_{i-1}, c_{i-1}, s_i)` (Section 2).
* **The value.** `val(G)` is the lower value over behavioural strategies,
  `⨆ τ, ⨅ η, game.playPayoff ![τ, η] 0`. It equals the upper value by Mertens–Neyman
  (`Hypotheses.MeanDiscountLimit`, cited by the paper), so the statements do not depend on
  the choice; the bridge from the hypotheses (stated for `ObservedGame`) to the play measure
  of a perfect-information `Game` is a proof obligation. A memoryless `σ` is `ε`-optimal for
  player 1 if `val(G) - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0` for every `η`, and a
  memoryless `π` is `ε`-optimal for player 2 if
  `game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ val(G) + ε` for every `τ`.
* **Input.** Encoded `G : GameInput 2 …` with binary reward literals, `ε` binary. The input
  length is `L = G.inputSize (fun _ => 1) ![.binary ε]` (memory bound one, the bound used by
  every construction here). "Polynomial" is `c * (L + 1) ^ e` with absolute constants.
* **Nonempty actions.** Where a claim asserts that a search has an accepting guess without a
  promise that supplies a strategy, the premise `0 < actions` is added: every player selects
  an action at every stage (Section 2, and "$m\geq2$ bound the number of actions" in the proof
  of Corollary 8.6); without actions there is no strategy at all.
* **Initial signal (Corollary 8.7).** The memoryless claims in the original
  game assume `game.SignalRevealsPublicObservation`, which lets each player reconstruct the state
  and full signal vector at every stage. `Game.IsPerfectInformation` leaves the initial signal
  free. A collision with a later signal carrying a different state would force the same
  memoryless action distribution at both stages, even when a stationary strategy in the fully
  observed game would distinguish them. The corresponding assumption is also used in
  Corollary 8.8.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-- **Corollary 8.6**. Published statement:

```tex
    The following is in \FNPNP.
    Given a two-player, zero-sum, perfect-information concurrent mean-payoff game and
    $\eps>0$ encoded in binary,
    find the value of the game within an additive error of $\eps$.
```

From the proof (the rate computation and the representation of $H$ elided):

```tex
Let $G$ be the input game and $G_\lambda$ its normalised
$\lambda$-discounted version. Set $\delta=\min\{\eps,1\}/8$.
...
We can therefore compute a polynomially bounded
integer $Q$ such that, for
$d=2^{-2^Q}$ and $\lambda=d/(1+d)$,
\[
 |\valueof{G}-\valueof{G_\lambda}|<\delta,
 \qquad d\le 2^{-u+1},
\]
where $u$ is the input mantissa precision. Increasing $Q$ preserves
the discount bound.
...
We construct an absorbing mean-payoff game $H$ as follows. For each
entry $e$ of an original ANR row, with probability $p_e=a_e/S$, keep
its successor, reward $r_e$ and signals with coefficient $a_e$.
Add an edge with the same signals and coefficient $d a_e$ to a fresh
absorbing state with constant reward $r_e$.
...
We apply Theorem 3.3 with memory bound $1$ and target
$\delta<1/2$. Optimal stationary strategies give a
$0$-equilibrium, so the search promise holds. Let $w$ be the
returned profile's exact payoff.
Stationary optimal deviations imply
$|w-\valueof{G_\lambda}|\leq\delta$.
We evaluate the induced chain as in Section 7.4, obtaining
$\widehat w\in[w,w+\delta)$, and round to a binary rational $z$ within
$\delta$. This takes $O(\log(1/\delta)+\log(1+\max_e|r_e|))$ bits and gives
\[
 |z-\valueof{G}|<\delta+\delta+\delta+\delta
       =4\delta\le\eps/2<\eps.
\]
The search, evaluation, and output conversion are in
$\FNPNP$, as claimed.
```

Reading choices (module docstring for game, value and input).
* **Construction.** `δ = zeroSumDelta ε = min ε 1 / 8`. The discount exponent is the explicit
  polynomial `Q = cQ * (L+1)^eQ` ("a polynomially bounded integer `Q`"; `cQ eQ` absolute). It
  satisfies `G.precision ≤ 2^Q + 1` (the paper's `d ≤ 2^(-u+1)`, needed for
  `hasANR_discountInputFresh`), stated as the first conjunct. The rate condition
  `|val(G) - val(G_λ)| < δ` is a proof obligation from `Hypotheses.GilletteDiscountRate`.
  `H = G.discountInputFresh Q` is the absorbing game, `h` the game it represents.
* **Search.** Theorem 3.3(1) on `H` with memory bound one and target `δ < 1/2`, i.e. the
  Nash search at tolerance `δ/3` (scale one), with precisions `u = c * (L+1)^e`,
  `u' = c * (L+u+1)^e` in the original input length (constants chosen after `cQ eQ`, since
  `H` grows with `Q`). **Completeness is unconditional**: an accepting guess exists (Shapley's
  stationary optimal strategies are a `0`-equilibrium of `H`).
* **Output.** For every accepted profile `σ`, the evaluator's estimate `eval σ 0` of player 1's
  payoff (one-sided error `δ/9 < δ`, the paper's `ŵ ∈ [w, w+δ)`) is rounded down to the
  binary rational `valueOutput δ (eval σ 0)` with `⌈log₂(1/δ)⌉` fractional bits ("round to a
  binary rational `z` within `δ`"), and `|z - val(G)| < ε`. The output has polynomial length:
  `(valueOutput δ (eval σ 0)).bitSize ≤ c * (L+1)^e` (the paper's
  `O(log(1/δ)+log(1+max|r_e|))` bits), and `valueOutputBits δ ≤ c * (L+1)^e` unconditionally.
* **Budgets.** As in `theorem_3_3_nash_stmt` for `H` with memory bound one; `H` has the actions
  of `G` and one additional signal code.
* **The game `H`** (`FMS/Defs/Applications/DiscountInput.lean`): continuation edges retain the
  original reward, as in the paper, which does not affect the mean payoff after almost-sure
  absorption. Transition signals are embedded unchanged; deviating from the paper, a fresh
  signal code identifies the initial observation. A history strategy in the original game knows the stage and its fixed
  initial observation, so the recoding preserves the information in its live histories. The
  payoff of `h` is the normalised `λ`-discounted payoff of `game` under the corresponding
  strategies (proof obligation).
* Premises: `Hypotheses.ShapleyDiscounted` (S1953), `Hypotheses.MeanDiscountLimit` (MN1981,
  value existence), `Hypotheses.GilletteDiscountRate` (HKMT2012, Prop. 22), `G.Valid`,
  `G.HasANR`, `G.Represents game`, perfect information, zero sum, binary reward literals,
  `0 < actions` and `0 < ε`.
* Not restated: the evaluation cost and the machine model (as in Theorem 3.3). -/
def corollary_8_6_stmt : Prop :=
  ∃ cQ eQ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (ε : ℚ),
      let one : Fin 2 → ℕ := fun _ => 1
      let L := G.inputSize one ![InputNumber.binary ε]
      let δ := zeroSumDelta ε
      let Q := cQ * (L + 1) ^ eQ
      let H := G.discountInputFresh Q
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let value : ℝ := ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
        ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playPayoff ![τ, η] 0
      G.precision ≤ 2 ^ Q + 1 ∧
      (∀ σ : FMProfile 2 (Fin actions) (Fin (signals + 1)), FMProfile.IsUBitRepresented σ u one →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions (signals + 1) one u) ∧
      (∀ (i : Fin 2) (τ : FMStrategy (Fin actions) (Fin (signals + 1))),
        τ.IsUBitRepresented u' (one i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + (2 : ℕ).size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions (signals + 1) one u') ∧
      ApproxSearch.profileBits actions (signals + 1) one u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions (signals + 1) one u' ≤ c * (L + u' + 1) ^ e ∧
      valueOutputBits δ ≤ c * (L + 1) ^ e ∧
      (Hypotheses.ShapleyDiscounted → Hypotheses.MeanDiscountLimit →
        Hypotheses.GilletteDiscountRate →
        G.Valid → G.HasANR → G.Represents game → game.IsPerfectInformation →
        game.IsZeroSum →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < actions → 0 < ε →
        ∃ h : Game 2 (Fin (states + entries)) (Fin actions) (Fin (signals + 1)), H.Represents h ∧
          (∃ eval, ApproxSearch.Implements H h one u u' (δ / 3) eval) ∧
          ∀ eval, ApproxSearch.Implements H h one u u' (δ / 3) eval →
            ApproxSearch.NashSucceeds eval one (δ / 3) u u' ∧
            ∀ σ, ApproxSearch.NashAccepts eval one (δ / 3) u u' σ →
              (valueOutput δ (eval σ 0)).bitSize ≤ c * (L + 1) ^ e ∧
              |((valueOutput δ (eval σ 0)).value : ℝ) - value| < (ε : ℝ))

/-- **Corollary 8.7(1)**, decision part. Published statement (Memoryless $\eps$-optimal
strategies):

```tex
Given a two-player, zero-sum, perfect-information concurrent mean-payoff game and a
non-negative rational $\eps$ encoded in binary, the following hold:
\begin{enumerate}
    \item Whether both players have
    $\eps$-optimal memoryless strategies can be decided in \PSPACE.
    Moreover, an exponential-time algorithm decides this question and,
    if the answer is yes, outputs such strategies.
    \item If $\eps>0$ and a player has an
    $\eps'$-optimal memoryless strategy for some $\eps'\in[0,\eps/2)$, then an
    $\eps$-optimal memoryless strategy for that player can be found in \FNPNP.
\end{enumerate}
```

From the proof (footnote omitted):

```tex
If we fix a memoryless strategy, the opponent faces a fully observed
mean-payoff MDP, recording the state and current public signal.
It has a memoryless optimal response \cite{Put1994},
so guarantees against memoryless opponents also hold against arbitrary strategies.

Let $G$ be the input game. For item 1,
for each discount rate $\lambda\in(0,1)$, the discounted-game
optimality equations have a unique solution $v_\lambda$, the discounted
value. This value is unchanged by the public signals: optimal
state-based discounted strategies work against all history-dependent
strategies. The normalised values converge to $\valueof{G}$ as
$\lambda\to0$ \cite{HKMT2011}. Expressing this limit gives a
polynomial-size, fixed-block $\FOR$ formula defining $\valueof{G}$.
We encode input constants as in Section 6 and conjoin
\begin{align*}
 \forall\pi'\in\BSP{2}{\vec 1}:\;&
 \ExpOf{\sigma,\pi'}{}{\?O_1}\ge \valueof{G}-\eps,\\
 \forall\sigma'\in\BSP{1}{\vec 1}:\;&
 \ExpOf{\sigma',\pi}{}{\?O_1}\le \valueof{G}+\eps,
\end{align*}
for existential memoryless strategies $\sigma,\pi$, using the payoff
relation of Section 6. The resulting five-block sentence can be decided in
\PSPACE\ as in Theorem 3.2. Quantifier elimination
\cite[Theorem~14.16]{BPR2006} followed by sampling
\cite[Theorem~13.11 and Algorithm~13.2]{BPR2006} also decides it and outputs
the strategy probabilities as real algebraic numbers in univariate
representation, in exponential time, including for $\eps=0$. As shown above,
their guarantees against memoryless opponents also hold against
arbitrary ones.
```

This statement formalises "whether both players have `ε`-optimal memoryless strategies"
through a concrete sentence; the output of the exponential-time algorithm is
`corollary_8_7_exact_sample_stmt`, item 2 is `corollary_8_7_approx_stmt`.

Reading choices (module docstring for game, value and memoryless strategies).
* The sentence is `G.memorylessOptimalSentence (.binary ε)` (Shapley equations at weight `λ`,
  the limit `λ → 0⁺` defining `val(G)`, and the two memoryless test conjuncts with the payoff
  relation of §6 at memory bound one), denominator-cleared. Claims: size `≤ C * (L+1)^e`,
  integer coefficients, `matrixBounds` with degree `6` (the `2k+2` of §6 for `k = 2`; the
  Shapley terms have degree 4), and **at most five quantifier blocks**
  (`prefixBlocks.length ≤ 5`, the prefix `∃∀∃∀∃`), matching the paper's "five-block
  sentence". The documented PSPACE consequence is Basu–Pollack–Roy for a fixed number of
  blocks.
* Right-hand side: there are memoryless `σ, π` that are `ε`-optimal for player 1 and
  player 2 respectively, against **all** strategies of the opponent ("the MDP observation
  ... also hold against arbitrary ones").
* `0 ≤ ε` (nonnegative, "including for `ε = 0`"). Premises: `Hypotheses.ShapleyDiscounted`
  (the discounted equations), `Hypotheses.MeanDiscountLimit` (convergence of the normalised
  discounted values to `val(G)`, the HKMT2011/MN1981 characterisation) and
  `Hypotheses.FiniteAverageMDP` (Puterman: memoryless opponents suffice), `G.Valid`,
  `G.Represents game`, perfect information, the initial-signal premise (module docstring;
  it makes "memoryless opponents suffice" true) and zero sum. No ANR premise (exact sentence). -/
def corollary_8_7_exact_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries) (ε : ℚ),
      let p := (G.memorylessOptimalSentence (InputNumber.binary ε)).clearDenominators
      let B := C * (G.inputSize (fun _ : Fin 2 => 1) ![InputNumber.binary ε] + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧
        p.prefixBlocks.length ≤ 5 ∧
        (Hypotheses.ShapleyDiscounted → Hypotheses.MeanDiscountLimit →
          Hypotheses.FiniteAverageMDP →
          ∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
            G.Valid → G.Represents game → game.IsPerfectInformation →
              game.SignalRevealsPublicObservation → game.IsZeroSum →
              0 ≤ ε →
              let value : ℝ := ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
                ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playPayoff ![τ, η] 0
              (Sentence.realize p ↔
                ∃ σ π : FMStrategy (Fin actions) (Fin signals),
                  σ.IsMemoryless ∧ π.IsMemoryless ∧
                  (∀ η : HistoryStrategy (Fin actions) (Fin signals),
                    value - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) ∧
                  (∀ τ : HistoryStrategy (Fin actions) (Fin signals),
                    game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value + ε)))

/-- **Corollary 8.7(1)**, output part. The statement is quoted at `corollary_8_7_exact_stmt`;
the claim here is its sentence "Moreover, an exponential-time algorithm decides this question
and, if the answer is yes, outputs such strategies", with the proof's argument:

```tex
Quantifier elimination
\cite[Theorem~14.16]{BPR2006} followed by sampling
\cite[Theorem~13.11 and Algorithm~13.2]{BPR2006} also decides it and outputs
the strategy probabilities as real algebraic numbers in univariate
representation, in exponential time, including for $\eps=0$.
```

Reading choices.
* The formula sampled is the companion `φ = G.memorylessOptimalCompanion (.binary ε)` (the
  sentence without its first existential block); its free variables are the constants, the
  two memoryless strategies and the value.
* **Sampling.** If the sentence is true, a real univariate representation `w` with
  `w.bitSize ≤ 2 ^ (C * (L+1)^e)` decodes to a valuation satisfying `φ`
  (`Hypotheses.AlgebraicFormulaSampling`, BPR, as cited).
* **Decoding.** Every valuation `v` satisfying `φ` decodes to one-mode strategies `σ, π`
  whose action probabilities are the coordinates `valueStrat₀Coord`, `valueStrat₁Coord`
  (at `actionIndex x 0 a`), that are `ε`-optimal for player 1 and player 2; the value
  coordinate is `val(G)`. Premises of the decoding as in `corollary_8_7_exact_stmt`. -/
def corollary_8_7_exact_sample_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries) (ε : ℚ),
      let εn := InputNumber.binary ε
      let φ := G.memorylessOptimalCompanion εn
      let L := G.inputSize (fun _ : Fin 2 => 1) ![εn]
      let coord := G.valueCompanionCoord εn
      (Hypotheses.AlgebraicFormulaSampling →
        Sentence.realize (G.memorylessOptimalSentence εn) →
          ∃ (w : RealUnivariateWitness (0 + G.valueExWidth εn))
            (v : Fin (0 + G.valueExWidth εn) → ℝ),
            w.Decodes v ∧ φ.realize v ∧ w.bitSize ≤ 2 ^ (C * (L + 1) ^ e)) ∧
      (Hypotheses.ShapleyDiscounted → Hypotheses.MeanDiscountLimit →
        Hypotheses.FiniteAverageMDP →
        ∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → game.IsPerfectInformation →
            game.SignalRevealsPublicObservation → game.IsZeroSum → 0 ≤ ε →
            let value : ℝ := ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
              ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playPayoff ![τ, η] 0
            ∀ v, φ.realize v →
              ∃ σ π : FMStrategy (Fin actions) (Fin signals),
                σ ∈ boundedStrategies 1 ∧ π ∈ boundedStrategies 1 ∧
                (∀ x a, σ.act σ.m₀ x a = v (coord (G.valueStrat₀Coord εn (actionIndex x 0 a)))) ∧
                (∀ x a, π.act π.m₀ x a = v (coord (G.valueStrat₁Coord εn (actionIndex x 0 a)))) ∧
                v (coord (G.valueCoord εn)) = value ∧
                (∀ η : HistoryStrategy (Fin actions) (Fin signals),
                  value - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) ∧
                (∀ τ : HistoryStrategy (Fin actions) (Fin signals),
                  game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value + ε))

/-- **Corollary 8.7(2)**. The statement is quoted at `corollary_8_7_exact_stmt`. The proof of
item 2:

```tex
For item 2, let $G'$ be obtained from $G$ by
dividing rewards by $4\max\{1,\eps\}$. The target and witness
tolerance become
\[
 E=\frac{\eps}{4\max\{1,\eps\}}\in(0,1/2),
 \qquad E'<E/2.
\]
We set $\delta=E/16$ and use
Corollary 8.6 to obtain a binary rational $z$ with
$|z-\valueof{G'}|<\delta$. We compose this $\FNPNP$ search with
the candidate and oracle steps of Theorem 3.3, as follows.

We run only the search for the requested player, say the maximiser
(for the minimiser, exchange the players and negate the rewards; the bounds
are given in parentheses). Its accepting
branch needs only that player's promise, so assume that its witness exists. This witness guarantees at least $z-E/2-\delta$
(respectively at most $z+E/2+\delta$). We apply Lemma 7.2 to
this binary-threshold condition and round as in Lemma 7.5,
at the precision $u$ given by the threshold $u_*$ there with $\delta$ in
place of $\eps$, with payoff loss below $\delta$. This gives a $u$-bit
represented memoryless candidate $\sigma$ (respectively $\pi$) with
\[
 \inf_{\pi'}\ExpOf{\sigma,\pi'}{}{\?O_1}
 \ge z-E/2-2\delta
 \qquad\Bigl(\text{respectively }
 \sup_{\sigma'}\ExpOf{\sigma',\pi}{}{\?O_1}
 \le z+E/2+2\delta\Bigr).
\]
Here opponents may be restricted to memoryless strategies.
For each guessed $u$-bit represented candidate, an $\NP$ oracle
guesses a $u'$-bit represented opponent, where $u'$ is the threshold
$u'_*$ of Lemma 7.6 for precision $u$ and error $\delta$;
both precisions are computable in polynomial time. The oracle
evaluates player~$1$'s payoff with one-sided upper error
below $\delta$. Put $T_-=z-E+3\delta$ and $T_+=z+E-3\delta$.
We reject the maximising candidate if the estimate is below $T_-$,
and the minimising candidate if it exceeds $T_++\delta$.
By Lemma 7.6, a payoff below $T_--2\delta$ or above
$T_++2\delta$ yields a $u'$-bit represented response detected by the oracle.
Therefore, accepted candidates guarantee at least
$T_--2\delta=z-E+\delta\ge \valueof{G'}-E$, respectively at most
$T_++2\delta=z+E-\delta\le \valueof{G'}+E$.
The rounded witness has a margin of at least $3\delta$ to its
rejection threshold, so an accepting branch exists. Every output
therefore has the stated ordinary guarantee. We undo the scaling to
obtain $\eps$-optimal memoryless strategies.
The remaining margin covers value approximation, rounding and the
oracle's error tolerances, which is why the weaker promise
$\eps'<\eps/2$ suffices here.
```

Reading choices (module docstring for game, value and memoryless strategies).
* **Scaling.** `G' = G.memorylessInput ε` (rewards divided by `4 max 1 ε`), represented by
  `g'`; `E = memorylessTarget ε`, `δ = memorylessDelta ε = E/16`.
* **Nested value search.** The `z` of the proof is the output of an
  accepted run of the Corollary 8.6 search on `G'` with accuracy `δ`: absorbing game
  `H' = G'.discountInput Q`, represented by `h'`, `δ₆ = zeroSumDelta δ`, Nash search at
  tolerance `δ₆/3` read through an evaluator `evalH`, and
  `z(σH) = (valueOutput δ₆ (evalH σH 0)).value` for an accepted `σH`. The guarantee
  `|z - val(G')| < δ` holds only for accepted runs, so `z` is never an arbitrary rational: an
  output of the composed FNP^NP search is a **pair** `(σH, σ)` with
  `ApproxSearch.NashAccepts evalH (fun _ => 1) (δ₆/3) u u' σH` and the threshold acceptance
  of `σ` at threshold `T₋ = memorylessLower (z σH) ε` (maximiser, `ApproxSearch.MaxAccepts`) or
  `T₊ + δ = memorylessUpper (z σH) ε` (minimiser, `ApproxSearch.MinAccepts`).
* **The threshold oracle** evaluates player 1's payoff through an evaluator `eval`
  implementing the §7.4 construction on `(G', g')` at tolerance `3δ`, i.e. with one-sided
  error in `[w, w + δ)` ("one-sided upper error below `δ`"), and rejects if some `u'`-bit
  represented memoryless opponent pushes the estimate past the threshold.
* **Soundness.** For every pair `(σH, σ)` accepted for the maximiser, `σ` is memoryless and
  `ε`-optimal for player 1 in the **original** game (scaling undone) against all strategies;
  symmetrically for the minimiser.
* **Completeness.** If player 1 has a memoryless `ε'`-optimal strategy for some real
  `ε' ∈ [0, ε/2)`, then the 8.6 search has an accepted run, and **for every** accepted run
  `σH` some `σ` passes the threshold test ("the rounded witness has a margin of at least `3δ`
  to its rejection threshold"); symmetrically for player 2. Only the requested player's
  promise is used.
* **Precisions.** `Q = cQ * (L+1)^eQ` as in Corollary 8.6 (for the input `G'` and accuracy
  `δ`, both of length polynomial in `L`), and one pair `u = c * (L+1)^e`,
  `u' = c * (L+u+1)^e` for both the nested and the threshold searches ("as in Theorem 3.3,
  with `δ` in place of `ε`"; every larger precision is admissible). Guesses `(σH, σ)` and
  certificates (a Nash deviation for `H'`, or an opponent for the threshold test) have
  encodings within the §7.4 budgets, which are at most `c * (L+u'+1)^e`. The conjunct
  `G.precision ≤ 2^Q + 1` is the discount condition of Corollary 8.6 (`G'` has the precision
  of `G`).
* Premises: those of Corollary 8.6 (`ShapleyDiscounted`, `MeanDiscountLimit`,
  `GilletteDiscountRate`) and `Hypotheses.FiniteAverageMDP` (Puterman: memoryless opponents
  suffice), `G.Valid`, `G.HasANR`, `G.Represents game`, perfect information, the
  initial-signal premise (module docstring), zero sum, binary reward literals, `0 < ε`. The promise
  supplies a strategy, so `0 < actions` is not needed. -/
def corollary_8_7_approx_stmt : Prop :=
  ∃ cQ eQ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (ε : ℚ),
      let one : Fin 2 → ℕ := fun _ => 1
      let L := G.inputSize one ![InputNumber.binary ε]
      let G' := G.memorylessInput ε
      let δ := memorylessDelta ε
      let δ₆ := zeroSumDelta δ
      let Q := cQ * (L + 1) ^ eQ
      let H' := G'.discountInput Q
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let value : ℝ := ⨆ τ : HistoryStrategy (Fin actions) (Fin signals),
        ⨅ η : HistoryStrategy (Fin actions) (Fin signals), game.playPayoff ![τ, η] 0
      G.precision ≤ 2 ^ Q + 1 ∧
      (∀ σH : FMProfile 2 (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σH u one →
        ∃ enc : ∀ i, EncodedStrategy (σH i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals one u) ∧
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u 1 →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals 1 u) ∧
      (∀ (i : Fin 2) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (one i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + (2 : ℕ).size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals one u') ∧
      (∀ π : FMStrategy (Fin actions) (Fin signals), π.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy π, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals 1 u') ∧
      ApproxSearch.profileBits actions signals one u + ApproxSearch.strategyBits actions signals 1 u ≤
        c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals one u' ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals 1 u' ≤ c * (L + u' + 1) ^ e ∧
      (Hypotheses.ShapleyDiscounted → Hypotheses.MeanDiscountLimit →
        Hypotheses.GilletteDiscountRate → Hypotheses.FiniteAverageMDP →
        G.Valid → G.HasANR → G.Represents game → game.IsPerfectInformation →
          game.SignalRevealsPublicObservation → game.IsZeroSum →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
        ∃ (g' : Game 2 (Fin states) (Fin actions) (Fin signals))
          (h' : Game 2 (Fin (states + entries)) (Fin actions) (Fin signals)),
          G'.Represents g' ∧ H'.Represents h' ∧
          (∃ evalH, ApproxSearch.Implements H' h' one u u' (δ₆ / 3) evalH) ∧
          (∃ eval, ApproxSearch.Implements G' g' one u u' (3 * δ) eval) ∧
          ∀ evalH eval, ApproxSearch.Implements H' h' one u u' (δ₆ / 3) evalH →
            ApproxSearch.Implements G' g' one u u' (3 * δ) eval →
            let z := fun σH => (valueOutput δ₆ (evalH σH 0)).value
            let runs := fun σH => ApproxSearch.NashAccepts evalH one (δ₆ / 3) u u' σH
            -- maximiser (player 1)
            ((∀ σH σ, runs σH → ApproxSearch.MaxAccepts eval one (memorylessLower (z σH) ε) u u' σ →
                σ.IsMemoryless ∧ ∀ η : HistoryStrategy (Fin actions) (Fin signals),
                  value - ε ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) ∧
              ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 2 ∧
                  ∃ σ : FMStrategy (Fin actions) (Fin signals), σ.IsMemoryless ∧
                    ∀ η : HistoryStrategy (Fin actions) (Fin signals),
                      value - ε' ≤ game.playPayoff ![σ.toHistoryStrategy, η] 0) →
                (∃ σH, runs σH) ∧ ∀ σH, runs σH →
                  ∃ σ, ApproxSearch.MaxAccepts eval one (memorylessLower (z σH) ε) u u' σ)) ∧
            -- minimiser (player 2)
            ((∀ σH π, runs σH → ApproxSearch.MinAccepts eval one (memorylessUpper (z σH) ε) u u' π →
                π.IsMemoryless ∧ ∀ τ : HistoryStrategy (Fin actions) (Fin signals),
                  game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value + ε) ∧
              ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 2 ∧
                  ∃ π : FMStrategy (Fin actions) (Fin signals), π.IsMemoryless ∧
                    ∀ τ : HistoryStrategy (Fin actions) (Fin signals),
                      game.playPayoff ![τ, π.toHistoryStrategy] 0 ≤ value + ε') →
                (∃ σH, runs σH) ∧ ∀ σH, runs σH →
                  ∃ π, ApproxSearch.MinAccepts eval one (memorylessUpper (z σH) ε) u u' π)))

end FMS.Statements

end
