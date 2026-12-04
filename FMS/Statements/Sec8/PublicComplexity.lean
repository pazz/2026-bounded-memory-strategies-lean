module

public import FMS.Hypotheses
public import FMS.Defs.FORClear
public import FMS.Defs.Applications.PublicSentence
public import FMS.Defs.Applications.QuitInput

/-!
# Section 8.2: complexity of Corollaries 8.2, 8.3, 8.5 and Theorem 8.4

Corollary 8.2, Corollary 8.3, Theorem 8.4 and Corollary 8.5 of Section 8.2 (multi-player
concurrent games with bounded public memory). The semantic parts of these results (Lemma 8.1,
the existence half of Corollary 8.3, the deviation half of Theorem 8.4 and the quitting witness
of Corollary 8.5) are stated in `FMS/Statements/Sec8/Public.lean`. This file states the decision
and search claims, on the encodings of `FMS/Defs/Applications/PublicInput.lean`,
`PublicSentence.lean` and `QuitInput.lean`, whose module docstrings document the design and
the deviations from the paper's encoding.

Conventions shared by the statements of this file.

* **Pattern.** The statements follow Theorem 3.2 (`FMS/Statements/Main.lean`) and Theorem 3.3
  (`FMS/Statements/Sec7/ApproxSearch.lean`). A decision claim is the truth of a *concrete*
  sentence built from the encoded input, with an explicit polynomial size bound, integer
  coefficients, degree and coefficient-length bounds and two quantifier blocks. A search claim
  is a *concrete* acceptance relation on encoded guesses, read through an evaluator `eval` that
  implements the fixed §7.4 construction (`PublicSearch.Implements`); the statement claims
  soundness and completeness for **every** implementing evaluator **and** the existence of one,
  so it is not vacuous in the evaluator. PSPACE, exponential time and FNP^NP are documented
  consequences, not formal claims, exactly as for Theorems 3.2 and 3.3: Mathlib has no machine
  model, NP oracle or FNP^NP.
* **The public-memory problem as a private-memory problem.** `G.publicInput b m` is the encoded
  public-mode expansion of `G` started at initial public modes `m`: its states and signals are
  the public observations `(v, 𝐬, 𝐦)` and its actions the pairs `(a, m')` of an action and a
  requested next own mode. Memory bound one in the expansion is `PBSB(𝐛)` in `G`. A one-mode
  profile `σ` of the expansion decodes to joint public rows
  `publicStationary b σ` of the public-mode model of `game.asObserved`.
* **Semantics.** The game is `game : Game k (Fin states) (Fin actions) (Fin signals)` with
  `G.Represents game` and `game.IsPerfectInformation`. Its public-observation model is
  `game.asObserved` (state = game state and signal vector, label = reward vector), as in the
  frozen Lemma 8.1. An *ordinary* `ε`-Nash equilibrium in `PBSB(𝐛)` with initial modes `m` is
  `game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ) obj ε p` (every behavioural
  deviation; the deviator chooses its own initial mode, as in the paper). The mean-payoff
  objective of player `i` is `meanObjective` of the label component `i`; the safety objective
  is `safetyObjective` on the original state, as in the frozen §8 statements. A profile in
  `PBSB(𝐛)` is `q.paired` for `q : PublicRows X A b`.
* **Own signal versus public observation.** The paper's rows read the player's own current
  signal and the public modes; the rows above and the expansion read the public observation
  `(v, 𝐬, 𝐦)`. The statements on `game.asObserved` therefore assume
  `game.SignalRevealsPublicObservation`, under which each player's own
  current signal determines every reachable public observation, including the initial one, so
  both readings induce the same plays. `Game.IsPerfectInformation` alone constrains only
  stages `i > 0`; see `corollary_8_2_exact_stmt` for why the premise is needed.
* **Input length.** As in Theorem 3.3: `L = G.inputSize b ![.binary ε]` (game table, unary
  bounds, binary `ε`). "Polynomial" is `c * (x + 1) ^ e` with `c e` depending only on the fixed
  `k`.
* **Search.** As in Theorem 3.3: `s = if ε < 1/2 then 1 else 4ε` (inlined `main2Scale`, since
  this file imports only `Defs`, `Hypotheses` and Mathlib), the search runs on the expansions
  with every reward divided by `s` (`GameInput.mapRewards (· / s)`, definitionally
  `main2ScaledInput`) at tolerance `δ = ε/(3s)`, with precisions `u = c * (L+1)^e` and
  `u' = c * (L+u+1)^e`. A guess is an initial mode vector `m` and a `u`-bit represented one-mode
  profile of the expansion, and the oracle certificate is a player, its initial mode and a
  `u'`-bit represented one-mode deviation (`PublicSearch.NashAccepts`, `NashRejects`). The
  budget conjuncts copy those of `theorem_3_3_nash_stmt`, with the initial modes charged
  `∑ᵢ (1 + (b i).size)` bits (`PublicSearch.profileBits`, `PublicSearch.deviationBits`).
* **Lean player `i : Fin k` is the paper's player `i + 1`.** External results enter as the
  premises from `FMS.Hypotheses` that the paper cites.
-/

@[expose] public section

namespace FMS.Statements

open FMS.ObservedGame FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput

/-- **Corollary 8.2(1)**, decision part. Published statement:

```tex
For every fixed $k\geq 1$, given as input a $k$-player perfect-information
concurrent mean-payoff game, public-memory bounds $\vec{b}\in\mathbb Z_+^k$ encoded in unary,
and a positive rational $\eps$ encoded in binary, the following hold:
\begin{enumerate}
    \item Whether an ordinary $\eps$-Nash equilibrium in
    $\PBSB{\vec{b}}$ exists can be decided in \PSPACE;
    if one exists, one can be found in exponential time.
    \item If an ordinary $\eps'$-Nash equilibrium in
    $\PBSB{\vec{b}}$ exists
    for some $\eps'\in[0,\eps/3)$,
    then an ordinary
    $\eps$-Nash equilibrium
    in $\PBSB{\vec{b}}$
    can be found in \FNPNP.
\end{enumerate}
```

From the proof:

```tex
We apply the constructions of Theorems 3.2 and 3.3,
indexing action distributions by the current signal and
public-mode vector, and update distributions additionally
by the player's own selected action.
For fixed $k$ and unary $\vec b$, there are polynomially many
rows and at most $|\states|\,|\signals|^k\prod_j\vec b[j]$ induced-chain
states. The formula, rounding and payoff checks therefore have the same
complexity bounds. The assumed witnesses give equilibria with respect to
$\PBSB{\vec b}$; Lemma 8.1 gives the ordinary guarantees.
For the first claim, the fixed-block sentence of Theorem 3.2
decides existence in \PSPACE.
```

This statement formalises "whether … exists can be decided in PSPACE"; the exponential-time
witness is `corollary_8_2_exact_sample_stmt`, item 2 is `corollary_8_2_approx_stmt`.

Reading choices.
* As in `theorem_3_2_nash_stmt`: the claim is correctness of the cleared concrete sentence
  `(G.publicNashSentence b (.binary ε)).clearDenominators`, its size bound
  `C * (L+1)^e` for `L = G.inputSize b ![.binary ε]`, integer coefficients, the
  `matrixBounds` (comparison count, degree `max 3 (2k+2)`, coefficient length) and
  `altDepth ≤ 2`. `C e` depend only on the fixed `k ≥ 1`. PSPACE then follows from
  Basu–Pollack–Roy, Remark 13.10, as for Theorem 3.2 (documented, not claimed).
* "The fixed-block sentence of Theorem 3.2" with public rows is `GameInput.publicNashSentence`:
  the §6 Nash sentence of the public expansion with memory bound one, with existential
  selectors for the profile's initial mode vector and, for each deviator, a conjunct per
  deviator initial mode (initial modes are a parameter of the expansion,
  `FMS/Defs/Applications/PublicInput.lean`). The sentence's number
  block is `(0, ε)`, as in `main1NashSentence`; the extra literal costs a constant.
* The right-hand side is the semantic claim: some initial modes `m` and public rows
  `q ∈ PBSB(𝐛)` form an ordinary `ε`-NE of `game.asObserved` with the mean-payoff
  objectives. "Ordinary" is reached from the sentence's bounded deviations by Lemma 8.1,
  whose premise `Hypotheses.FiniteAverageMDP` (Puterman) is therefore a premise here.
* **Added premise `game.SignalRevealsPublicObservation`**: the initial signal also reveals the
  initial state and signal vector. A row of `PBSB(𝐛)` reads the player's own current signal
  and the public modes (Section 8.2: "action selection uses the current signal and memory
  modes"), whereas `q : PublicRows X …` and the expansion read the public
  observation `(v, 𝐬, 𝐦)`. Under perfect information and this premise every reachable public
  observation is decoded from each player's own current signal, so the two row classes induce
  the same plays. Without it the initial signal may coincide with a later signal carrying
  another state, and Lemma 8.1 fails for own-signal rows: in a one-player game where stage 0 and
  stage 1 share a signal but need different actions, with `𝐛 = (1)`, the best bounded
  response is not an ordinary `ε`-best response. The sentence's equivalence then fails too.
  Under perfect information the premise constrains only the initial signal.
* Premises as in the corollary: `G.Valid`, `G.Represents game`, perfect information and
  `0 < ε`. Unlike Theorem 3.3, no ANR premise is needed for the exact sentence (as in
  Theorem 3.2). The paper takes `𝐛 ∈ ℤ₊^k`; the statement also admits zero bounds: if some
  `b i = 0`, `PBSB(𝐛)` is empty, the sentence is `falsity` and the right-hand side is false.
* Not stated: the induced-chain count `|S||𝕊|^k∏𝐛[j]` (the encoded expansion's chain has
  `N^(k+1)` states for `N` public observations, since every player observes the whole public
  observation); it enters only the
  size bound, which is stated. -/
def corollary_8_2_exact_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (ε : ℚ),
      let p := (G.publicNashSentence b (InputNumber.binary ε)).clearDenominators
      let B := C * (G.inputSize b ![InputNumber.binary ε] + 1) ^ e
      let X := Fin states × (Fin k → Fin signals)
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (Hypotheses.FiniteAverageMDP →
          ∀ game : Game k (Fin states) (Fin actions) (Fin signals),
            G.Valid → G.Represents game → game.IsPerfectInformation →
              game.SignalRevealsPublicObservation → 0 < ε →
              (Sentence.realize p ↔
                ∃ (m : Modes b) (q : PublicRows X (fun _ : Fin k => Fin actions) b),
                  game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                    (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
                    (ε : ℝ) q.paired))

/-- **Corollary 8.2(1)**, witness part. The statement is quoted at
`corollary_8_2_exact_stmt`; the claim here is its clause "if one exists, one can be found in
exponential time", with the proof's argument:

```tex
Applying quantifier elimination
\cite[Theorem~14.16]{BPR2006} to it, followed by
sampling \cite[Theorem~13.11 and Algorithm~13.2]{BPR2006}, finds a witness in
exponential time, with the strategy probabilities given as real algebraic
numbers in univariate representation.
```

Reading choices.
* The formula sampled is the companion `φ = G.publicNashCompanion b hb (.binary ε)`, the
  public Nash sentence without its existential block (`publicNashSentence_eq`). Its free
  variables are the existential coordinates: constants, the profile of the expansion, the
  payoff slots and the initial-mode selectors.
* **Sampling.** If the sentence is true, there are a real univariate representation `w`
  (`RealUnivariateWitness`, root polynomial, Thom encoding, coordinate polynomials) and a
  valuation `v` it decodes to, with `φ.realize v` and `w.bitSize ≤ 2 ^ (C * (L+1)^e)`
  (exponential output, hence the exponential-time claim, documented). The premise is
  `Hypotheses.AlgebraicFormulaSampling` (BPR Theorems 14.16, 13.11, Algorithm 13.2, the
  citation of the proof).
* **Decoding.** Every valuation `v` with `φ.realize v` decodes to an output: initial modes
  `m` with selector `v (z_m) = 1` and a one-mode profile `σ` of the expansion whose action
  probabilities are the profile coordinates of `v` (`actionIndex x 0 c` for public
  observation `x` and expanded action `c = (a, m')`). Its decoded rows
  `publicStationary b σ` lie in `PBSB(𝐛)` (they are `q.paired` for some public rows `q`) and
  form an ordinary `ε`-NE with initial modes `m`. With the sampling part, the output of the
  exponential-time algorithm is the decoded algebraic profile.
* Positive bounds `hb : ∀ i, 0 < b i` are needed to form the companion (otherwise the
  sentence is `falsity`, `PBSB(𝐛)` is empty and there is nothing to find). Premises of the
  decoding as in `corollary_8_2_exact_stmt`, including the added premise
  `game.SignalRevealsPublicObservation`. The decoded joint rows factor into the paper's
  action and update rows. -/
def corollary_8_2_exact_sample_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
      (hb : ∀ i, 0 < b i) (ε : ℚ),
      let εn := InputNumber.binary ε
      let φ := G.publicNashCompanion b hb εn
      let L := G.inputSize b ![εn]
      let coord := G.publicCompanionCoord b hb εn
      let X := Fin states × (Fin k → Fin signals)
      let decode := fun σ : FMProfile k (Fin (publicActions actions b))
          (Fin (publicStates k states signals b)) =>
        publicStationary (states := states) (actions := actions) (signals := signals) b σ
      (Hypotheses.AlgebraicFormulaSampling →
        Sentence.realize (G.publicNashSentence b εn) →
          ∃ (w : RealUnivariateWitness (0 + G.publicNashExWidth b hb εn))
            (v : Fin (0 + G.publicNashExWidth b hb εn) → ℝ),
            w.Decodes v ∧ φ.realize v ∧ w.bitSize ≤ 2 ^ (C * (L + 1) ^ e)) ∧
      (Hypotheses.FiniteAverageMDP →
        ∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → game.IsPerfectInformation →
            game.SignalRevealsPublicObservation → 0 < ε →
            ∀ v, φ.realize v →
              ∃ (m : Modes b) (σ : FMProfile k (Fin (publicActions actions b))
                  (Fin (publicStates k states signals b))),
                σ ∈ boundedProfiles (fun _ => 1) ∧
                v (coord (G.publicSelectorCoord b hb εn m)) = 1 ∧
                (∀ i x c, (σ i).act (σ i).m₀ x c =
                  v (coord (G.publicProfileCoord b hb εn i (actionIndex x 0 c)))) ∧
                (∃ q : PublicRows X (fun _ : Fin k => Fin actions) b, q.paired = decode σ) ∧
                game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                  (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
                  (ε : ℝ) (decode σ))

/-- **Corollary 8.2(2)**. The statement is quoted at `corollary_8_2_exact_stmt`; the claim is
its item 2, with the proof's last sentence:

```tex
For the approximation claim, Theorem 3.3 applies for every $\eps>0$.
```

Reading choices (module docstring for the search conventions).
* Shape of `theorem_3_3_nash_stmt`, on the expansions `inputs m = (G.publicInput b m)` with
  rewards divided by `s`, represented by `games m`, at tolerance `δ = ε/(3s)` and memory bound
  one. `∃ games` picks nothing (`Represents` determines every field) and shows the represented
  games exist.
* **Output.** Every accepted guess `(m, σ)` (`PublicSearch.NashAccepts`) decodes to rows
  `publicStationary b σ` in `PBSB(𝐛)` that form an ordinary `ε`-NE of the **original** game
  with initial modes `m` (the scaling undone).
* **Promise.** If some initial modes and public rows form an ordinary `ε'`-NE for a real
  `ε' ∈ [0, ε/3)`, the search has an accepting guess (`PublicSearch.NashSucceeds`).
* **Budgets.** Guesses and certificates have encodings within `PublicSearch.profileBits` and
  `PublicSearch.deviationBits` (initial modes in binary plus the §7.4 budgets of the expansion
  with memory bound one), and both budgets are at most `c * (L+u'+1)^e`.
* **Input class.** `G.Valid`, `G.HasANR` and binary reward literals, as in Theorem 3.3. They
  transfer to the expansions by the proved `valid_publicInput`, `hasANR_publicInput`,
  `valid_mapRewards`, `hasANR_mapRewards`. Lemma 8.1 needs `Hypotheses.FiniteAverageMDP`.
* **Added premise `game.SignalRevealsPublicObservation`**, as in `corollary_8_2_exact_stmt`:
  it makes the rows on the public observation `(v, 𝐬, 𝐦)` the paper's
  rows on the own current signal and modes, and is needed for Lemma 8.1 with those rows.
* **Deviations from the paper's encoding** (`FMS/Defs/Applications/PublicInput.lean`):
  requested modes `m' ≥ b i` are clamped to mode `0`, every player observes the whole public
  observation, candidates are joint rows of the expansion rather than separately rounded
  action and update rows, and initial modes are a parameter of the expansion. None changes the
  class `PBSB(𝐛)`; these are proof obligations.
* Not restated: the evaluation cost (as in `theorem_3_3_nash_stmt`) and the machine model. -/
def corollary_8_2_approx_stmt : Prop :=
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
      let N := publicStates k states signals b
      let A' := publicActions actions b
      let X := Fin states × (Fin k → Fin signals)
      let inputs : Modes b → GameInput k N A' N rewards (publicEntries k signals entries b) :=
        fun m => (G.publicInput b m).mapRewards (· / s)
      let decode := fun σ : FMProfile k (Fin A') (Fin N) =>
        publicStationary (states := states) (actions := actions) (signals := signals) b σ
      (∀ σ : FMProfile k (Fin A') (Fin N), FMProfile.IsUBitRepresented σ u (PublicSearch.one k) →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          (∑ i, (1 + (b i).size)) + (1 + u + ∑ i, (enc i).bitSize) ≤
            PublicSearch.profileBits b A' N u) ∧
      (∀ τ : FMStrategy (Fin A') (Fin N), τ.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          (∑ i, (1 + (b i).size)) + (2 + k.size + u' + enc.bitSize) ≤
            PublicSearch.deviationBits b A' N u') ∧
      PublicSearch.profileBits b A' N u ≤ c * (L + u' + 1) ^ e ∧
      PublicSearch.deviationBits b A' N u' ≤ c * (L + u' + 1) ^ e ∧
      (Hypotheses.FiniteAverageMDP → G.Valid → G.HasANR → G.Represents game →
        game.IsPerfectInformation → game.SignalRevealsPublicObservation →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
        ∃ games : Modes b → Game k (Fin N) (Fin A') (Fin N),
          (∀ m, (inputs m).Represents (games m)) ∧
          (∃ eval, PublicSearch.Implements inputs games u u' δ eval) ∧
          ∀ eval, PublicSearch.Implements inputs games u u' δ eval →
            (∀ m σ, PublicSearch.NashAccepts eval δ u u' m σ →
              (∃ q : PublicRows X (fun _ : Fin k => Fin actions) b, q.paired = decode σ) ∧
              game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
                (ε : ℝ) (decode σ)) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ (m : Modes b) (q : PublicRows X (fun _ : Fin k => Fin actions) b),
                  game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                    (fun i => meanObjective fun r : Fin k → game.rewards => ((r i : ℚ) : ℝ))
                    ε' q.paired) →
              PublicSearch.NashSucceeds eval δ u u'))

/-- **Theorem 8.4** (Bound-preserving approximation), search part. The setting of
Section 8.2, stay-in-a-set games:

```tex
These are multi-player concurrent games where each player has a separate
safety objective, that is, wants the play to remain in a given subset of
the states.
```

Published statement:

```tex
For every fixed $k\geq 1$, given as input a $k$-player stay-in-a-set game
$G$, a positive rational $\eps$ encoded in binary, and unary-encoded
public-memory bounds $\vec{b}\in\mathbb Z_+^k$, if $G$ has an ordinary
$\eps'$-Nash equilibrium in $\PBSB{\vec b}$ for some
$\eps'\in[0,\eps/3)$, then an ordinary $\eps$-Nash equilibrium
in $\PBSB{\vec b}$ can be found in \FNPNP.
```

From the proof (the search paragraphs):

```tex
We now use the search of Corollary 8.2, keeping the survival
vector $F\in\{0,1\}^k$ in the evaluation rather than in the strategies.
Unlike in Corollary 8.3, $F$ is not revealed to the strategies.
Candidate and deviation rows depend only
on the original current signal and public modes, whose bounds remain
$\vec b$. The induced chains additionally record $F$, with reward $F[j]$
for player~$j$; on every play, the mean payoff of $F[j]$ is player $j$'s
safety indicator.
...
We guess a $u$-bit represented candidate and let an $\NP$ oracle guess a
deterministic deviation in $\PBSB{\vec b}$ that is memoryless in
$(v,\vec s,\vec m)$. We use Lemmas 7.14 and 7.13 to
evaluate both payoffs with one-sided error below $\eps/9$, rejecting if the
difference of upper estimates exceeds $7\eps/9$. The rounded witness
is accepted. Conversely, regret greater than $\eps$ yields a
difference greater than $8\eps/9$ for such a deviation and is rejected.
Therefore, the search is in $\FNPNP$ and every output has the stated
ordinary guarantee within $\vec b$.
```

The first paragraph of the proof (bounded deviations suffice) is the frozen
`theorem_8_4_deviations_stmt`.

Reading choices (module docstring for the search conventions).
* The stay-in-a-set game is the encoded `G` with safe sets `safe : Fin k → Fin states → Bool`
  (player `i`'s safe set is `{v | safe i v}`); rewards of `G` play no role. Player `i`'s
  objective is `safetyObjective` of the original state component, including the initial state,
  as in the frozen statements. The safe sets cost `k · states ≤ k · L` bits, so `L` need not
  charge them separately.
* **The evaluation keeps `F` in the chain.** The search runs on
  `(G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)` with rewards divided by `s`: the
  survival vector and the last original entry are in the *state*, signals are unchanged, so
  candidate and deviation rows read only the public observation `(v, 𝐬, 𝐦)`, and player `j`'s
  reward is `F[j]`. Guesses and decoding are those of Corollary 8.2(2).
* **Tolerances.** For `ε < 1/2` the search tolerance is `δ = ε/3`: the evaluator's one-sided
  error is `δ/3 = ε/9` and the rejection threshold `7δ/3 = 7ε/9`, exactly the paper's. For
  `ε ≥ 1/2` the statement scales as Theorem 3.3 does (the paper does not discuss this case;
  the §7.4 evaluator needs tolerance below `1/2`).
* **Precisions.** `u = c * (L+1)^e`, `u' = c * (L+u+1)^e` in the original input length. The
  survival expansion has reward literals up to `rewards + 1` (the precisions must account for
  the survival game's `maxReward`, which is at most `L + 1`); `c e` are
  chosen after `k`, so this is a proof obligation, not a premise.
* **Output** (`PublicSearch.NashAccepts`): decoded rows in `PBSB(𝐛)` that form an ordinary
  `ε`-NE for the safety objectives. **Promise**: an ordinary `ε'`-NE in `PBSB(𝐛)` with the same
  `𝐛`, for some real `ε' ∈ [0, ε/3)`.
* Premises: `Hypotheses.FiniteAverageMDP` (first paragraph, Puterman), `G.Valid`, `G.HasANR`,
  `G.Represents game`, perfect information, `game.SignalRevealsPublicObservation` (added, as in
  `corollary_8_2_exact_stmt`), `0 < ε`. Binary reward literals are not needed: the survival
  game has its own literals. The input class transfers by the proved `valid_survivalInput` and
  `hasANR_survivalInput`.
* The paper's precision formula `u = max(u₀+4, ⌈log₂(1728kN' max(1,1/ε))⌉)` is one admissible
  choice below the stated polynomial; not restated. -/
def theorem_8_4_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (safe : Fin k → Fin states → Bool) (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      let N := publicStates k states signals b
      let A' := publicActions actions b
      let E' := publicEntries k signals entries b
      let X := Fin states × (Fin k → Fin signals)
      let inputs : Modes b →
          GameInput k (survivalStates k N E') A' N (rewards + 2) (survivalEntries k E') :=
        fun m => ((G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)).mapRewards (· / s)
      let decode := fun σ : FMProfile k (Fin A') (Fin N) =>
        publicStationary (states := states) (actions := actions) (signals := signals) b σ
      (∀ σ : FMProfile k (Fin A') (Fin N), FMProfile.IsUBitRepresented σ u (PublicSearch.one k) →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          (∑ i, (1 + (b i).size)) + (1 + u + ∑ i, (enc i).bitSize) ≤
            PublicSearch.profileBits b A' N u) ∧
      (∀ τ : FMStrategy (Fin A') (Fin N), τ.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          (∑ i, (1 + (b i).size)) + (2 + k.size + u' + enc.bitSize) ≤
            PublicSearch.deviationBits b A' N u') ∧
      PublicSearch.profileBits b A' N u ≤ c * (L + u' + 1) ^ e ∧
      PublicSearch.deviationBits b A' N u' ≤ c * (L + u' + 1) ^ e ∧
      (Hypotheses.FiniteAverageMDP → G.Valid → G.HasANR → G.Represents game →
        game.IsPerfectInformation → game.SignalRevealsPublicObservation → 0 < ε →
        ∃ games : Modes b → Game k (Fin (survivalStates k N E')) (Fin A') (Fin N),
          (∀ m, (inputs m).Represents (games m)) ∧
          (∃ eval, PublicSearch.Implements inputs games u u' δ eval) ∧
          ∀ eval, PublicSearch.Implements inputs games u u' δ eval →
            (∀ m σ, PublicSearch.NashAccepts eval δ u u' m σ →
              (∃ q : PublicRows X (fun _ : Fin k => Fin actions) b, q.paired = decode σ) ∧
              game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                (fun i => safetyObjective {y | safe i y.1.1 = true}) (ε : ℝ) (decode σ)) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ (m : Modes b) (q : PublicRows X (fun _ : Fin k => Fin actions) b),
                  game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                    (fun i => safetyObjective {y | safe i y.1.1 = true}) ε' q.paired) →
              PublicSearch.NashSucceeds eval δ u u'))

/-- **Corollary 8.3**, search part. Published statement:

```tex
For every fixed $k\geq 1$, every $k$-player stay-in-a-set game has an
ordinary Nash equilibrium in $\PBSB{(2^k,\ldots,2^k)}$.
Given such a game and a positive rational $\eps$ encoded in binary,
an ordinary $\eps$-Nash equilibrium in this class can be computed in \FNPNP.
```

From the proof:

```tex
The augmented equilibrium also satisfies
the existence premise of Corollary 8.2 with $\eps'=0$,
memory bound $1$ and error $\eps$. The returned ordinary
$\eps$-Nash equilibrium translates back in the same way and, since payoffs and
deviations are preserved, has the claimed guarantee.
```

This statement formalises the second sentence; the first is the frozen
`corollary_8_3_exists_stmt`.

Reading choices.
* **Route.** The paper runs the search of
  Corollary 8.2 on the flag-augmented game with memory bound one and translates back. The
  statement uses the same output class `PBSB(2^k,…,2^k)` reached more directly: it is the search
  of `theorem_8_4_stmt` with `𝐛 = (2^k,…,2^k)`, whose promise holds with
  `ε' = 0` by the existence part. Every output is therefore an ordinary `ε`-NE in
  `PBSB(2^k,…,2^k)`, and an accepting guess always exists (no promise: the claim is
  unconditional).
* Everything else as in `theorem_8_4_stmt`. The input length charges the bounds
  `2^k` in unary, a constant for fixed `k`.
* Premises: `Hypotheses.PersistentSafetyEquilibrium` (SS2002, Remark 3.2, for the existence)
  and `Hypotheses.FiniteAverageMDP` (for the deviation part of Theorem 8.4), `G.Valid`,
  `G.HasANR`, `G.Represents game`, perfect information,
  `game.SignalRevealsPublicObservation` (added, as in `corollary_8_2_exact_stmt`),
  `0 < ε`, and `0 < actions`: every player selects an action at every stage (Section 2), as
  the frozen
  existence part assumes (`[∀ i, Nonempty (A i)]`); without actions there is no profile and
  the completeness claim would be false. -/
def corollary_8_3_search_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (safe : Fin k → Fin states → Bool) (ε : ℚ),
      let b : Fin k → ℕ := fun _ => 2 ^ k
      let L := G.inputSize b ![InputNumber.binary ε]
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      let N := publicStates k states signals b
      let A' := publicActions actions b
      let E' := publicEntries k signals entries b
      let X := Fin states × (Fin k → Fin signals)
      let inputs : Modes b →
          GameInput k (survivalStates k N E') A' N (rewards + 2) (survivalEntries k E') :=
        fun m => ((G.publicInput b m).survivalInput (publicSafe (signals := signals) b safe)).mapRewards (· / s)
      let decode := fun σ : FMProfile k (Fin A') (Fin N) =>
        publicStationary (states := states) (actions := actions) (signals := signals) b σ
      (∀ σ : FMProfile k (Fin A') (Fin N), FMProfile.IsUBitRepresented σ u (PublicSearch.one k) →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          (∑ i, (1 + (b i).size)) + (1 + u + ∑ i, (enc i).bitSize) ≤
            PublicSearch.profileBits b A' N u) ∧
      (∀ τ : FMStrategy (Fin A') (Fin N), τ.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          (∑ i, (1 + (b i).size)) + (2 + k.size + u' + enc.bitSize) ≤
            PublicSearch.deviationBits b A' N u') ∧
      PublicSearch.profileBits b A' N u ≤ c * (L + u' + 1) ^ e ∧
      PublicSearch.deviationBits b A' N u' ≤ c * (L + u' + 1) ^ e ∧
      (Hypotheses.PersistentSafetyEquilibrium → Hypotheses.FiniteAverageMDP →
        G.Valid → G.HasANR → G.Represents game → game.IsPerfectInformation →
        game.SignalRevealsPublicObservation → 0 < actions → 0 < ε →
        ∃ games : Modes b → Game k (Fin (survivalStates k N E')) (Fin A') (Fin N),
          (∀ m, (inputs m).Represents (games m)) ∧
          (∃ eval, PublicSearch.Implements inputs games u u' δ eval) ∧
          ∀ eval, PublicSearch.Implements inputs games u u' δ eval →
            (∀ m σ, PublicSearch.NashAccepts eval δ u u' m σ →
              (∃ q : PublicRows X (fun _ : Fin k => Fin actions) b, q.paired = decode σ) ∧
              game.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                (fun i => safetyObjective {y | safe i y.1.1 = true}) (ε : ℝ) (decode σ)) ∧
            PublicSearch.NashSucceeds eval δ u u')

/-- **Corollary 8.5**, search part. The model of Section 8.2, quitting games:

```tex
In a quitting game \cite{SV2001,SV2003}, each player chooses Continue
or Stop at the sole non-absorbing state. The first non-empty set $S$ of
players choosing Stop determines the absorbing payoff vector $r_S$.
Continuing forever has payoff zero. We view this as a mean-payoff game
with one absorbing state for each non-empty stop set $S$, whose self-loop
has reward $r_S$, and reward zero at the non-absorbing state. Its mean
payoff equals the quitting payoff on every play.
```

Published statement:

```tex
For every fixed $k\geq1$, given a $k$-player quitting game with
$r_{\{i\}}^i=1$ and $r_S^i\leq1$ if $i\in S$, and $\eps>0$,
an ordinary $\eps$-Nash equilibrium in $\PBSB{(B,\ldots,B)}$
can be computed in \FNPNP, for some bound $B$ polynomial in the input length.
Rewards and $\eps$ are rational, with numerators and positive
denominators encoded in unary and signs given separately.
```

The last step of the proof:

```tex
Minimality of $L$ gives $h>2^{-40}\min\{A^{-120},(\min\{\eps,1\}/6)^6\}$,
so $1/\eta$ and, for fixed $k$, $B$ are polynomial in $r_{\max}$ and
$\max\{1,1/\eps\}$. Unary input bounds the latter two quantities
by its length, so $B$ has a polynomial-length unary encoding.
We can now apply Corollary 8.2 with unary bound $B$.
Note that the algorithm need not construct the partition.
```

The witness with polynomial `B` is the frozen `corollary_8_5_witness_stmt`.

Reading choices.
* The input is `r` (rational payoffs `r_S^i`) and `ε`, of unary length
  `Lq = QuitRewards.unaryInputSize r ε`, normalised (`QuitRewards.IsNormalized`).
* **The bound.** `B = C * (Lq+1)^e`, a polynomial in the input length with `C e` depending
  only on `k`: "for some bound `B` polynomial in the input length", which the algorithm
  computes. (The proof's `B` is the least admissible grid bound; any larger bound also works,
  since `PBSB(B₀)` lifts to `PBSB(B)` for `B ≥ B₀`, a proof obligation.)
* **The game searched.** "Apply Corollary 8.2" needs an encoded mean-payoff game: it is
  `quitInput r` (states = stop sets, Continue/Stop actions, payoff `r_S` on the absorbing
  self-loops; precision 2, exact one-element rows), and `qgame` is the game it represents.
  The search is that of `corollary_8_2_approx_stmt` on its public expansion with
  `𝐛 = (B,…,B)`, with precisions `u = c * (Lq+1)^d`, `u' = c * (Lq+u+1)^d` (constants chosen
  after those of `B`, since the expansion grows with `B`).
* **Output.** Decoded rows in `PBSB(B,…,B)` forming an ordinary `ε`-NE of `qgame.asObserved`
  for the mean-payoff objectives. The mean payoff of `qgame` is the quitting payoff
  `QuitRewards.objective r` (first nonempty stop set, `0` if nobody stops), and
  `qgame.asObserved` carries the information of `QuitRewards.game`; translating the decoded
  rows to `QuitRewards.game` is not stated, since no definition maps rows on encoded
  observations to rows on stop sets. **Completeness is unconditional**: an accepting guess
  exists (the witness of the proof, with `ε' < ε/3`, satisfies the promise of Corollary
  8.2(2)).
* Premises: `Hypotheses.QuittingContinuationCycle`, `Hypotheses.QuittingStageToEquilibrium`
  (the witness), `Hypotheses.FiniteAverageMDP` (Lemma 8.1), `0 < ε`, normalisation.
  `quitInput r` is valid and ANR (`valid_quitInput`, `hasANR_quitInput`) and its literals are
  binary, so no input-class premise is needed. -/
def corollary_8_5_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e c d : ℕ,
    ∀ (r : {s : Finset (Fin k) // s.Nonempty} → Fin k → ℚ) (ε : ℚ),
      let Lq := QuitRewards.unaryInputSize r ε
      let B := C * (Lq + 1) ^ e
      let b : Fin k → ℕ := fun _ => B
      let u := c * (Lq + 1) ^ d
      let u' := c * (Lq + u + 1) ^ d
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      let N := publicStates k (2 ^ k) (2 ^ k) b
      let A' := publicActions 2 b
      let X := Fin (2 ^ k) × (Fin k → Fin (2 ^ k))
      let inputs : Modes b → GameInput k N A' N (QuitInput.rewardCount r)
          (publicEntries k (2 ^ k) (2 ^ k * 2 ^ k) b) :=
        fun m => ((quitInput r).publicInput b m).mapRewards (· / s)
      let decode := fun σ : FMProfile k (Fin A') (Fin N) =>
        publicStationary (states := 2 ^ k) (actions := 2) (signals := 2 ^ k) b σ
      (∀ σ : FMProfile k (Fin A') (Fin N), FMProfile.IsUBitRepresented σ u (PublicSearch.one k) →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          (∑ i, (1 + (b i).size)) + (1 + u + ∑ i, (enc i).bitSize) ≤
            PublicSearch.profileBits b A' N u) ∧
      (∀ τ : FMStrategy (Fin A') (Fin N), τ.IsUBitRepresented u' 1 →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          (∑ i, (1 + (b i).size)) + (2 + k.size + u' + enc.bitSize) ≤
            PublicSearch.deviationBits b A' N u') ∧
      PublicSearch.profileBits b A' N u ≤ c * (Lq + u' + 1) ^ d ∧
      PublicSearch.deviationBits b A' N u' ≤ c * (Lq + u' + 1) ^ d ∧
      (Hypotheses.QuittingContinuationCycle → Hypotheses.QuittingStageToEquilibrium →
        Hypotheses.FiniteAverageMDP → 0 < ε →
        QuitRewards.IsNormalized (fun S i => (r S i : ℝ)) →
        ∀ qgame : Game k (Fin (2 ^ k)) (Fin 2) (Fin (2 ^ k)), (quitInput r).Represents qgame →
        ∃ games : Modes b → Game k (Fin N) (Fin A') (Fin N),
          (∀ m, (inputs m).Represents (games m)) ∧
          (∃ eval, PublicSearch.Implements inputs games u u' δ eval) ∧
          ∀ eval, PublicSearch.Implements inputs games u u' δ eval →
            (∀ m σ, PublicSearch.NashAccepts eval δ u u' m σ →
              (∃ q : PublicRows X (fun _ : Fin k => Fin 2) b, q.paired = decode σ) ∧
              qgame.asObserved.IsPublicEpsNash b m (fun _ => Set.univ)
                (fun i => meanObjective fun w : Fin k → qgame.rewards => ((w i : ℚ) : ℝ))
                (ε : ℝ) (decode σ)) ∧
            PublicSearch.NashSucceeds eval δ u u')

end FMS.Statements

end
