module

public import FMS.Defs.ApproxSearch
public import FMS.Defs.ExFOR

/-!
# Section 7.4: induced-chain evaluation, Lemma 7.15 and Theorem 3.3

The composed induced-chain evaluator (the unnumbered paragraph "Evaluating an induced chain"
of Section 7.4), Lemma 7.15 (correctness of the two searches) and Theorem 3.3. The
definitions are those of `FMS/Defs/ApproxSearch.lean`.

Conventions shared by the statements of this file, following the other Section 7 statements
(`FMS/Statements/Sec7/Stationary.lean`, `FMS/Statements/Sec7/ApproxMC.lean`) and Theorem 3.2
(`FMS/Statements/Main.lean`):

* **Encoded input.** The game is `G : GameInput k states actions signals rewards entries` with
  `G.Valid`, representing the semantic game `game` (`G.Represents game`). Reward literals and
  the numbers `ε, θ` are ordinary binary rationals (`InputNumber.binary`), as in the paper's
  input convention ("The inputs `ε`, `θ` and rewards are given in binary and the bounds `𝐛` in
  unary encoding", Section 3) and in the statements of Lemmas 7.5, 7.6 and 7.14. In Lean `ε, θ : ℚ` and their encodings are `.binary ε`, `.binary θ`.
  The input length is `G.inputSize b ![.binary ε]` (Nash) or
  `G.inputSize b (decisionNumbers (.binary θ) (.binary ε))` (threshold), as in Lemma 7.5.
* **ANR rows: `G.HasANR`.** The paper's games have transition rows given by ANRs
  (Section 3). Every statement of this file assumes `G.Valid` and
  `G.HasANR` (every row sum is `(G.precision, |outcomes|)`-close to one), which together say
  that the transition rows are ANRs. This is the paper's Section 7 input class and the premise of
  Lemma 7.14 (`lemma_7_14_stmt`), so the evaluator, Lemma 7.15 and Theorem 3.3 can be proved
  from the statement of Lemma 7.14 as it stands.
* **The evaluator.** The paper's evaluation procedure is the fixed construction
  `ApproxSearch.UpperPayoff`: encode each strategy row as an ANR whose precision and exponent
  width fit the larger search precision, build the represented chain with
  `InducedApprox.Builds` at `τ = ε/12` (Lemma 7.14), run `ApproxInput.Approximates` with error
  `ε/6` (Lemma 7.13) and add `ε/12`. The searches read the values of an evaluator
  `eval : ApproxSearch.Evaluator` with `ApproxSearch.Implements G game b u u' ε eval`: on every
  profile whose strategies are `u`- or `u'`-bit represented, `eval σ j` is a value of that
  construction. Different encodings of the same strategy can give different rounded values. So
  Lemma 7.15 and Theorem 3.3 claim correctness for **every** implementing evaluator, and also
  claim that one exists, so they are not vacuous in the evaluator.
* **The searches.** The oracle languages are `ApproxSearch.NashRejects` (some player `i` and
  `u'`-bit represented `τ ∈ 𝓑ᵢ(𝐛)` with `ŵ₂ⁱ - ŵ₁ⁱ > 7ε/3`, deviation `Function.update σ i τ`)
  and `ApproxSearch.AchieveRejects` (some `u'`-bit represented `π ∈ 𝓑₂(𝐛)` with
  `θ - ŵ > 7ε/3`, profile `![σ, π]`, player 1's payoff `eval ![σ, π] 0`). An output is a guess
  that is `u`-bit represented and on which the oracle answers "no": `ApproxSearch.NashAccepts`,
  `ApproxSearch.AchieveAccepts`. "There is an accepting branch" is `ApproxSearch.NashSucceeds`,
  `ApproxSearch.AchieveSucceeds`.
* **Zero opponent bound.** `AchieveAccepts` also requires a bounded opponent,
  `∃ τ ∈ boundedStrategies (b 1)`. The paper's Claim 2 algorithm has no such check. If
  `𝐛[2] = 0` its oracle language is empty, so it outputs every guess, but no strategy
  `3ε`-achieves `θ` because Definition 3.1 requires an admissible `π`. The paper fixes
  `𝐛 ∈ ℤ₊^k` (Section 3 and Theorem 3.3), so on the paper's inputs the case does
  not arise. With positive bounds and at least one action, a one-mode opponent exists, so the
  check always succeeds and the Lean search agrees with the paper's. The statements here do not
  assume positive bounds; with the check they also hold for zero bounds.
* **Players.** Player `1` is `0 : Fin 2`, player `2` is `1 : Fin 2`. `ε`-NE and `ε`-achieving
  with respect to `𝓑(𝐛)` are `Game.IsEpsNashBounded` and `Game.EpsAchievesWrt (boundedProfiles b)`,
  `ε`-achieving for a two-player zero-sum game (`Game.IsZeroSum`), as in Lemma 7.5.
* **Polynomial bounds and machine model.** "Polynomial" is `c * (x + 1) ^ e`
  with `c e` depending only on the fixed `k`. Mathlib has no machine model, NP oracle or
  FNP^NP. The complexity claims are formalised as correctness of the fixed construction plus
  explicit bounds; the machine-model step is documented, not claimed, as for Theorem 3.2.
  In particular, no hypothesis in `FMS/Hypotheses.lean` provides an NP oracle: the NP-oracle
  consequence of the bounds is outside the formalisation.

Notes on the proofs (not part of any statement).

* **Reward scaling.** The Theorem 3.3 proofs need a reward-scaling lemma for
  `Gs = main2ScaledInput G s` with `s > 0`: if `G.Represents game` and `Gs.Represents gs`, then
  `gs.payoff σ j = game.payoff σ j / s` for every profile and player, and `gs` is zero-sum when
  `game` is. They also need `Gs.Valid` (from injectivity of `q ↦ q / s` on the reward values)
  and `Gs.HasANR` (equal to `G.HasANR`, as `rowMass` ignores rewards).
* **Per-evaluation cost.** The polynomial cost of one evaluation is documented, not stated:
  `ApproxSearch.UpperPayoff` quantifies its intermediate objects (the encodings, the chain of
  Lemma 7.14 and the output of Lemma 7.13) existentially, so their sizes cannot be bounded in
  these statements without a new definition. The bounds are those of Lemmas 7.13
  and 7.14, composed with the guess and certificate budgets of Theorem 3.3
  (`theorem_3_3_nash_stmt`, "Not restated: evaluation cost").
-/

@[expose] public section

namespace FMS

namespace Statements

open FMS.FOR.ExFOR

/-- **Induced-chain evaluator, existence**. Section 7.4, the paragraph "Evaluating an induced
chain" (unnumbered).

```tex
A profile represented by ANRs does not in general give dyadic
transition probabilities or binary-encoded conditional edge
rewards.  Whenever the algorithms below request an upper
approximation with error $\eps/3$ for its induced chain $M$,
first use Lemma 7.14 with
$\tau=\eps/12$ to construct a represented chain $M_\tau$.
Apply Lemma 7.13 to $M_\tau$ with error $\eps/6$
and add $\tau$ to its output.  If $w$ and $w_\tau$ are the
respective exact values, then $|w-w_\tau|<\tau$, so the
result lies in
\[
 [w_\tau,w_\tau+\eps/6)+\tau
 \subseteq [w,w+\eps/6+2\tau)
 \subseteq [w,w+\eps/3).
\]
All three computations have polynomial input and output length.
The one-sided estimates used below therefore apply to the
exact induced-chain values.
```

This statement says that the procedure produces a value; `approx_evaluator_sound_stmt` says
that every value lies in `[w, w+ε/3)`.

Formalisation (see also the module docstring).

* "The algorithms below request" evaluations for the profiles of the two searches: guessed
  `u`-bit represented candidates with at most one strategy replaced by a `u'`-bit represented
  deviation. The statement covers every profile whose strategies are each `u`- or `u'`-bit
  represented, the domain of `ApproxSearch.Implements`. The procedure is
  `ApproxSearch.UpperPayoff G game ε (max u u') σ j`: an encoding of each strategy fitting
  `max u u'` (`EncodedStrategy.Fits`), the chain of Lemma 7.14 at `τ = ε/12` (with the
  selectors `InducedApprox.treeBound`, `outputPrecision`, `intervalPrecision`), Lemma 7.13 at
  error `ε/6`, and the value `w = a.value + ε/12`. "Produces a value" is `∃ w`.
* `ε` is a rational with `0 < ε < 1/2`, the standing assumption of Section 7.4 ("We may
  assume that `ε<1/2`"); it makes `τ = ε/12` and `ε/6` lie in `(0,1)`, as
  Lemmas 7.13 and 7.14 require. Theorem 3.3 runs the searches at `ε/3 < 1/6` or `1/12`.
* "All three computations have polynomial input and output length" is not restated here. The
  bounds of Lemmas 7.13 and 7.14 apply to the intermediate objects, and Theorem 3.3
  bounds the encodings the evaluator reads (see `theorem_3_3_nash_stmt`). -/
def approx_evaluator_exists_stmt : Prop :=
  ∀ (k states actions signals rewards entries : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (b : Fin k → ℕ) (u u' : ℕ) (ε : ℚ)
    (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k),
    G.Valid → G.HasANR → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
    0 < ε → ε < 1/2 →
    (∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) →
      ∃ w : ℚ, ApproxSearch.UpperPayoff G game ε (max u u') σ j w

/-- **Induced-chain evaluator, one-sided error**. Section 7.4, the paragraph "Evaluating an
induced chain" (unnumbered), quoted at `approx_evaluator_exists_stmt`; the claim here is

```tex
If $w$ and $w_\tau$ are the
respective exact values, then $|w-w_\tau|<\tau$, so the
result lies in
\[
 [w_\tau,w_\tau+\eps/6)+\tau
 \subseteq [w,w+\eps/6+2\tau)
 \subseteq [w,w+\eps/3).
\]
```

Formalisation (see also the module docstring).

* "The result" is every `w` with `ApproxSearch.UpperPayoff G game ε bits σ j w`, for every
  profile `σ`, player `j` and encoding bound `bits`. No representation premise on `σ` is
  needed: `UpperPayoff` contains the encodings, and Lemmas 7.13 and 7.14 apply to every
  encoded profile. So the statement is stronger than the instance `bits = max u u'` used by
  `Implements`.
* "The exact value" `w` of the induced chain is `game.payoff σ j`. The claim is
  `game.payoff σ j ≤ w < game.payoff σ j + ε/3`, with `w` cast to `ℝ`.
* `0 < ε < 1/2` as in `approx_evaluator_exists_stmt`. -/
def approx_evaluator_sound_stmt : Prop :=
  ∀ (k states actions signals rewards entries : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (ε : ℚ) (bits : ℕ) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) (w : ℚ),
    G.Valid → G.HasANR → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
    0 < ε → ε < 1/2 →
    ApproxSearch.UpperPayoff G game ε bits σ j w →
      game.payoff σ j ≤ (w : ℝ) ∧ (w : ℝ) < game.payoff σ j + (ε : ℝ) / 3

/-- **Lemma 7.15** (Correctness), part for the Nash search (Claim 1).

```tex
For each of the two searches:
\begin{enumerate}
\item Every output is respectively a $3\eps$-Nash equilibrium
or a strategy that $3\eps$-achieves $\theta$ with respect to
$\BSB{\vec b}$.
\item If the corresponding $\eps$-witness exists, there is
an accepting branch producing such an output.
\end{enumerate}
```

The search, from Section 7.4:

```tex
\paragraph{Claim 1: finding a $3\eps$-Nash equilibrium with respect to $\BSB{\vec b}$}
We use as oracle the language of all $(G,\vec b,\eps,\sigma)$, where
$\sigma$ is a $u$-bit represented profile, for which some player $i$ has a
$u'$-bit represented strategy $\tau$ in $\BSP{i}{\vec b}$ such that
$\widehat w_2^i-\widehat w_1^i>\frac73\eps$. Here $\widehat w_1^i$ and $\widehat w_2^i$ are the upper
approximations, with error $\eps/3$, of player $i$'s payoff in the
induced Markov chains $MC_1^i$ for $\sigma$ and $MC_2^i$ for
$\sigma[i\mapsto\tau]$, obtained by the induced-chain evaluation procedure
above. This language is in \NP, with certificate $(i,\tau)$, as the
two evaluations take polynomial time.

The \FNPNP{} algorithm (for (1)) that uses the oracle is then as follows: Given a game $G$, bounds $\vec b$ and $\epsilon>0$, guess a $u$-bit represented strategy profile $\sigma$ and query the oracle on $(G,\vec b,\eps,\sigma)$. If the answer is yes, reject, and otherwise output $\sigma$.
```

The precisions, from Section 7.4:

```tex
Set $u=u_*$ from Lemma 7.5. For $u'$, take the
maximum of the thresholds from Lemma 7.6 over the
players and thresholds used in the proof of Lemma 7.15,
with precision $u$ and error $\eps/3$. Both precisions are computable
in polynomial time.
```

Formalisation (see also the module docstring).

* Item 1 is `∀ σ, NashAccepts eval b ε u u' σ → game.IsEpsNashBounded b (3ε) σ`. Item 2 is
  `(∃ σ, game.IsEpsNashBounded b ε σ) → NashSucceeds eval b ε u u'`. Together with item 1,
  the accepting branch produces a `3ε`-NE ("such an output").
* Both items hold for every evaluator `eval` with `Implements G game b u u' ε eval`, and such
  an evaluator exists, so the lemma is not vacuous in the evaluator.
* The tests are strict: the oracle answers "yes" iff the difference is `> 7ε/3`.
* **Precisions.** `u_*` of Lemma 7.5 and the thresholds of Lemma 7.6 are polynomials in the
  input length `L`, `u` and `log(1/(ε/3))`; the binary offsets used in the proof (`3ε` for the
  Nash deviation threshold `t = 𝔼^σ[𝒪ᵢ] + 3ε`) have encoding length at most linear in `L`.
  The lemma is stated for all `u ≥ c * (L+1)^e` and `u' ≥ c * (L+u+1)^e`, with `c e`
  depending only on the fixed `k`. This contains the paper's choice and every larger
  precision, as both lemmas allow ("for every `u ≥ u_*`", "for every `u' ≥ u'_*`").
  "Computable in polynomial time" is met by the explicit polynomial (module docstring of
  `Stationary.lean`).
* `0 < ε < 1/2`: the standing assumption "We may assume that `ε<1/2`", made before the lemma.
  The search tolerance `ε` is binary; Theorem 3.3 uses the lemma at `ε/3` or `1/12`.
* The memory bounds may be zero (module docstring); then no profile is bounded and both items
  hold trivially.
* The NP and FNP^NP claims of the surrounding text are not part of the lemma; their bounds are
  in `theorem_3_3_nash_stmt`. -/
def lemma_7_15_nash_stmt : Prop :=
  ∀ k : ℕ, ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ) (u u' : ℕ),
      let L := G.inputSize b ![InputNumber.binary ε]
      G.Valid → G.HasANR → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      0 < ε → ε < 1/2 →
      c * (L + 1) ^ e ≤ u → c * (L + u + 1) ^ e ≤ u' →
        (∃ eval, ApproxSearch.Implements G game b u u' ε eval) ∧
        ∀ eval, ApproxSearch.Implements G game b u u' ε eval →
          (∀ σ, ApproxSearch.NashAccepts eval b ε u u' σ →
            game.IsEpsNashBounded b (3 * (ε : ℝ)) σ) ∧
          ((∃ σ, game.IsEpsNashBounded b (ε : ℝ) σ) →
            ApproxSearch.NashSucceeds eval b ε u u')

/-- **Lemma 7.15** (Correctness), part for the threshold search (Claim 2). The lemma is
quoted at `lemma_7_15_nash_stmt`. The search, from Section 7.4:

```tex
\paragraph{Claim 2: finding a strategy that $3\eps$-achieves $\theta$ with respect to $\BSB{\vec b}$}
We use as oracle the language of all $(G,\vec b,\theta,\eps,\sigma)$, where
$\sigma$ is a $u$-bit represented strategy for player~$1$, for which some
$u'$-bit represented strategy $\pi$ for player~$2$ in
$\BSP{2}{\vec b}$ satisfies $\theta-\widehat w>\frac73\eps$. Here $\widehat w$ is the upper
approximation, with error $\eps/3$, of player~$1$'s payoff in the Markov
chain induced by $(\sigma,\pi)$, obtained by the induced-chain
evaluation procedure above. This language is in \NP, with certificate
$\pi$, as the evaluation takes polynomial time.

The \FNPNP{} algorithm (for (2)) that uses the oracle is then as follows: Given a game $G$, bounds $\vec b$, a value $\theta$ and $\epsilon>0$, guess a $u$-bit represented strategy $\sigma$ and query the oracle on $(G,\vec b,\theta,\eps,\sigma)$. If the answer is yes, reject, and otherwise output $\sigma$.
```

Formalisation (see also the module docstring and `lemma_7_15_nash_stmt`).

* Two-player zero-sum games (`k = 2`, `game.IsZeroSum`); `ε`-achieving is defined for player 1
  of such games (Definition 3.1). `θ` is a binary rational. The constants `c e` are absolute.
* Item 1 is `∀ σ, AchieveAccepts eval b θ ε u u' σ →
  game.EpsAchievesWrt (boundedProfiles b) (3ε) θ σ`. Item 2 is
  `(∃ σ, game.EpsAchievesWrt (boundedProfiles b) ε θ σ) → AchieveSucceeds eval b θ ε u u'`.
* **Repaired acceptance test.** `AchieveAccepts` additionally requires an
  opponent strategy in `𝓑₂(𝐛)`. Without it, item 1 is false when `𝐛[2] = 0`: the oracle
  language is empty, so every guess is output, but Definition 3.1 requires some admissible
  `π`. With positive bounds, as the paper assumes, the extra check always succeeds (module
  docstring). In item 2 the `ε`-achieving strategy supplies the admissible opponent.
* **Precisions.** As for the Nash search. The binary threshold used with Lemma 7.6 is
  `θ - 3ε`, whose encoding length is at most linear in `L`. -/
def lemma_7_15_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ) (u u' : ℕ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      G.Valid → G.HasANR → G.Represents game → game.IsZeroSum →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      0 < ε → ε < 1/2 →
      c * (L + 1) ^ e ≤ u → c * (L + u + 1) ^ e ≤ u' →
        (∃ eval, ApproxSearch.Implements G game b u u' ε eval) ∧
        ∀ eval, ApproxSearch.Implements G game b u u' ε eval →
          (∀ σ, ApproxSearch.AchieveAccepts eval b θ ε u u' σ →
            game.EpsAchievesWrt (boundedProfiles b) (3 * (ε : ℝ)) (θ : ℝ) σ) ∧
          ((∃ σ, game.EpsAchievesWrt (boundedProfiles b) (ε : ℝ) (θ : ℝ) σ) →
            ApproxSearch.AchieveSucceeds eval b θ ε u u')

/-- Reward scale of the Theorem 3.3 search (Section 7.4): `1` when `ε < 1/2`, otherwise
`4ε`. -/
def main2Scale (ε : ℚ) : ℚ := if ε < 1/2 then 1 else 4 * ε

/-- The encoded game with every reward literal divided by `s`, as an ordinary binary
rational. Probabilities, states, signals and the initial data are unchanged. -/
def main2ScaledInput {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (s : ℚ) :
    GameInput k states actions signals rewards entries :=
  { G with reward := fun r => InputNumber.binary ((G.reward r).value / s) }

/-- **Theorem 3.3**, item (1).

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

The proof, from Section 7.4 ("Running time and correctness of the algorithms"):

```tex
Theorem 3.3 follows by running these searches with $\eps/3$ in
place of $\eps$: by Lemma 7.15 below, every output is then
an $\eps$-witness, and an accepting branch exists whenever an
$\eps/3$-witness exists.
We may assume that $\eps<1/2$. Otherwise, we divide all rewards and
$\theta$ by $4\eps$ and use target $1/4$. The promise then becomes
$\eps'/(4\eps)<1/12$, and undoing the scaling, which has polynomial
encoding length, gives the requested tolerance.
```

and

```tex
The preprocessing in Lemma 7.14 and the
algorithm of Lemma 7.13 run in polynomial time,
so the deviation oracle is in \NP\ and the search is in
\FNPNP.  A rejected non-deterministic guess is not an output, and
under the respective promise, at least one accepting guess exists.
```

Formalisation (see also the module docstring). Following Theorem 3.2 (`theorem_3_2_nash_stmt`),
"in FNP^NP" is formalised as correctness of the fixed search plus explicit polynomial bounds
on its precisions, guesses and oracle certificates; the machine-model step is documented below.

* **Fixed `k ≥ 1`**: `∀ k, 1 ≤ k → ∃ c e`, so `c e` depend only on `k`. `ε : ℚ` is binary with
  `0 < ε`; the input length is `L = G.inputSize b ![.binary ε]`.
* **The search.** With `s = main2Scale ε` (`1` if `ε < 1/2`, else `4ε`), the search runs on the
  encoded game `Gs = main2ScaledInput G s` (all rewards divided by `s`) at tolerance
  `δ = ε/(3s)`, which is `ε/3` if `ε < 1/2` and `(1/4)/3 = 1/12` otherwise. Its semantic game
  is a `gs` with `Gs.Represents gs`; `Represents` determines all four fields of `gs`, so the
  existential picks nothing, and it makes visible that such a game exists. For `ε < 1/2`,
  `Gs` equals `G` on binary rewards and `gs = game`. The precisions are the explicit
  polynomials `u = c * (L+1)^e` and `u' = c * (L+u+1)^e`, computable from `L`.
* **Output and promise.** "Find an `ε`-NE": every output of the search
  (`ApproxSearch.NashAccepts eval b δ u u' σ`) is an `ε`-NE of the **original** game
  (undoing the scaling). "If for some `ε' ∈ [0,ε/3)` an `ε'`-NE exists": then the search has an
  accepting guess (`ApproxSearch.NashSucceeds`). `ε'` is real. Both hold for every evaluator
  implementing the construction on `(Gs, gs)` at `δ`, and one exists.
* **Bounds on guesses and certificates.** A guess is a `u`-bit represented profile, written
  as the unary precision and one `EncodedStrategy` per player (numbered memory, initial mode,
  each action and update row with its own unary precision field and coefficient payloads,
  `EncodedStrategy.bitSize`). Every guess has such an encoding fitting `u` of size
  `1 + u + ∑ᵢ bitSize ≤ ApproxSearch.profileBits actions signals b u`. An oracle certificate
  is `(i, τ)` with `τ` `u'`-bit represented; it has an encoding fitting `u'` of size
  `2 + k.size + u' + bitSize ≤ ApproxSearch.deviationBits actions signals b u'`. Both budgets
  are at most `c * (L+u'+1)^e`, a polynomial in `L`.
* **Not restated: evaluation cost.** The deviation oracle evaluates two profiles whose
  encodings are within these budgets. Lemma 7.14 bounds the tree bound, the
  interval precision and the size of the represented chain by a polynomial in
  `G.gameSize + ∑ bitSize + ⌈log₂(12/δ)⌉`, and Lemma 7.13 bounds the working
  precision and the output by a polynomial in the chain size and the encoding of `δ/6`. Their
  composition gives the polynomial evaluation size. It is not restated here because
  `UpperPayoff` quantifies the intermediate objects existentially.
* **Machine model (documented, not claimed).** From these bounds: the deviation language is
  in NP (guess `(i, τ)` within `deviationBits`, check the ANR rows with succinct exponents,
  evaluate the two upper approximations with succinct binary-exponent arithmetic, compare
  with the rational threshold `7δ/3`), and the search guesses a candidate within
  `profileBits` and keeps it on a "no" answer. This gives FNP^NP. Mathlib has no such model, and no hypothesis in
  `FMS/Hypotheses.lean` stands in for it: the step is documented, not formalised.
* **Input class.** `G.Valid` and `G.HasANR`: the transition rows are ANRs, as in the paper
  and in Lemma 7.14 (module docstring). `main2ScaledInput` changes only the reward
  literals, and `GameInput.rowMass` does not read them, so `Gs.HasANR` is `G.HasANR`.
* **Not assumed.** Positive memory bounds `𝐛 ∈ ℤ₊^k` (module docstring); with a zero bound no
  profile is bounded, so no guess is accepted and the promise fails. The remark after the
  theorem (any constant `c > 1` in place of `3`) is not formalised. -/
def theorem_3_3_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s := main2Scale ε
      let Gs := main2ScaledInput G s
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
        ∃ gs : Game k (Fin states) (Fin actions) (Fin signals), Gs.Represents gs ∧
          (∃ eval, ApproxSearch.Implements Gs gs b u u' δ eval) ∧
          ∀ eval, ApproxSearch.Implements Gs gs b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              game.IsEpsNashBounded b (ε : ℝ) σ) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, game.IsEpsNashBounded b ε' σ) →
              ApproxSearch.NashSucceeds eval b δ u u'))

/-- **Theorem 3.3**, item (2). The theorem and the scaling step of its proof are quoted at
`theorem_3_3_nash_stmt`.

Formalisation (see also the module docstring and `theorem_3_3_nash_stmt`).

* Two-player zero-sum games: `k = 2` (absolute constants `c e`) and `game.IsZeroSum`. Player 1
  is `0 : Fin 2`. `θ, ε : ℚ` are binary with `0 < ε`; the input length is
  `L = G.inputSize b (decisionNumbers (.binary θ) (.binary ε))`.
* **The search.** As for item (1), with `s = main2Scale ε`, `Gs = main2ScaledInput G s`,
  `δ = ε/(3s)`, and threshold `θ/s` ("divide all rewards and `θ` by `4ε`"). Every output
  (`ApproxSearch.AchieveAccepts eval b (θ/s) δ u u' σ`) `ε`-achieves `θ` with respect to
  `𝓑(𝐛)` in the **original** game. If some strategy `ε'`-achieves `θ` for some real
  `ε' ∈ [0,ε/3)`, the search has an accepting guess (`ApproxSearch.AchieveSucceeds`).
* **Repaired acceptance test.** `AchieveAccepts` requires an opponent strategy in
  `𝓑₂(𝐛)` in addition to the paper's test. The theorem assumes `𝐛 ∈ ℤ₊^2`, under which the
  check always succeeds; the statement does not assume positive bounds, and for `𝐛[2] = 0`
  the check makes item 1 true (no guess is accepted, and the promise fails because
  Definition 3.1 requires an admissible opponent).
* **Bounds.** A guess is one `u`-bit represented player-1 strategy, encoded within
  `ApproxSearch.strategyBits actions signals (b 0) u`; a certificate is one `u'`-bit
  represented player-2 strategy, encoded within `strategyBits actions signals (b 1) u'`. Both
  budgets are at most `c * (L+u'+1)^e`. Evaluation cost and machine model as for item (1). -/
def theorem_3_3_achieve_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε))
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s := main2Scale ε
      let Gs := main2ScaledInput G s
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game → game.IsZeroSum →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
        ∃ gs : Game 2 (Fin states) (Fin actions) (Fin signals), Gs.Represents gs ∧
          (∃ eval, ApproxSearch.Implements Gs gs b u u' δ eval) ∧
          ∀ eval, ApproxSearch.Implements Gs gs b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              game.EpsAchievesWrt (boundedProfiles b) (ε : ℝ) (θ : ℝ) σ) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, game.EpsAchievesWrt (boundedProfiles b) ε' (θ : ℝ) σ) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u'))

end Statements

end FMS

end
