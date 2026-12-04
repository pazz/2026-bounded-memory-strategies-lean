module

public import FMS.Defs.Applications.ParitySentence
public import FMS.Defs.FORClear
public import FMS.Defs.ExFORWitness

/-!
# Parity, liminf and limsup objectives: exact transfer of Theorem 3.2

Sources: Section 8.1 (parity objectives, unnumbered) and Section 8.3.3 (the extension to
liminf and limsup objectives, unnumbered).

The paper transfers Theorem 3.2 (`theorem_3_2_nash_stmt`, `theorem_3_2_achieve_stmt`,
`FMS/Statements/Main.lean`) to these objectives by exchanging the payoff formula `Φᵢ` of
Lemma 6.3 for a formula that evaluates the tail objective on the induced chain, and keeping
the equilibrium and value encodings of Section 6. The formula is
`GameInput.tailPayoffConstraints kind` (packed as `GameInput.tailBlock kind b`), and the
sentences are the Section 6 sentences with that block (`nashSentenceWith`,
`thresholdSentenceWith`; `FMS/Defs/Applications/{PayoffSentence,ParitySentence}.lean`, whose
module docstrings describe the design). The semantic targets are `Game.parityPayoff`,
`Game.liminfPayoff` and `Game.limsupPayoff` (`FMS/Defs/Applications/Tail.lean`), which the
frozen bridges `parity_payoff_eq_play_stmt`, `liminf_payoff_eq_play_stmt` and
`limsup_payoff_eq_play_stmt` (`FMS/Statements/Sec8/Tail.lean`) identify with the expected
objectives on plays.

Statements:
* `tail_payoff_formula_stmt`: the formula defines the payoff (the Lemma 6.3 analogue);
* `parity_transfer_exact_nash_stmt`, `parity_transfer_exact_achieve_stmt`: Theorem 3.2 for
  parity objectives;
* `liminf_transfer_exact_nash_stmt`, `liminf_transfer_exact_achieve_stmt`,
  `limsup_transfer_exact_nash_stmt`, `limsup_transfer_exact_achieve_stmt`: Theorem 3.2 for
  liminf and limsup objectives.

Conventions shared by all six transfer statements (as in `FMS/Statements/Main.lean`).
* The sentences are cleared (`Formula.clearDenominators`), which gives integer coefficients
  and preserves truth and alternation depth. The Nash sentence receives the threshold
  `.binary 0` in the shared constant block, as `main1NashSentence` does.
* Complexity is stated as bounds: a polynomial size bound in the encoded
  input size `inputSize` alone (constants depending only on the fixed `k`), integer
  coefficients, `matrixBounds` on comparison count, degree and coefficient bit lengths, and
  `altDepth ≤ 2`. The degree ceiling is that of Theorem 3.2, `max 3 (2k+2)` (`6` for `k = 2`).
  Mathlib has no PSPACE model, so the machine-model step is documented, not formalised: each
  sentence is a two-block integer sentence of polynomial size, which Basu–Pollack–Roy,
  *Algorithms in Real Algebraic Geometry*, 2nd ed. (2006), Remark 13.10, decides in polynomial
  space for a fixed number of blocks. The formula is computable from the input in polynomial
  time, including the priorities `⌊value⌋.toNat` of the reward literals.
* Correctness uses `G.Valid`, `G.Represents game` and `0 ≤ ε.value`. Bounds may be zero; then
  the sentence is false and there is no admissible profile.
* Lean player `j : Fin k` is the paper's player `j + 1`; player 1 is `0 : Fin 2`.

Deviations of the formula from the paper's sketch, recorded here because the statements are
about this formula:
1. labelled transitions are kept distinct by the payoff player's reward index, not by whole
   table entries;
2. the flags (reachability, bottom, occurring labels, good/bad) are Boolean connectives of sign
   conditions in the quantifier-free matrix, not auxiliary Booleans with polynomial equations;
3. no zero boundary: every BSCC state, bad ones included, has its component value pinned, so
   the first-step system on the transient states is uniquely solvable;
4. priorities are decided when the formula is built (`GameInput.priority`), with the
   expression `⌊·⌋.toNat` of `Game.parityPayoff`;
5. zero-sum for parity means complementary objectives, so the threshold statements have no
   `Game.IsZeroSum` premise (see `parity_transfer_exact_achieve_stmt`).

Not stated: the small-probability argument of Section 7.2 for this formula (which Section 8.1
says the formula also supports), and a separate size/degree statement for the block itself (its
size enters through the sentence bounds of the transfer statements). The approximate transfer
(Theorem 3.3) is in `FMS/Statements/Sec8/TailComplexity.lean`.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR FMS.FOR.ExFOR

/-- Section 8.1, the tail payoff formula (unnumbered), with its extension in Section 8.3.3.
The analogue of Lemma 6.3 (`lemma_6_3_stmt`). Published text (Section 8.1):

```tex
To extend Theorem 3.2 to parity objectives, we need a
polynomial-size formula relating strategy profiles to their expected
parity payoffs. Here we keep transitions with different priorities
distinct, even when they have the same endpoints. Tests $p_e>0$ on
their induced probabilities determine which transitions are present.
Which BSCCs are good or bad is then a Boolean combination of these
tests, which we express using auxiliary variables. To express the probability
of reaching a good BSCC, we set it to $1$ on good BSCC states and to $0$
on bad ones, and use first-step equations elsewhere. These equations have
a unique solution because a BSCC is reached almost surely.
```

and (Section 8.3.3)

```tex
The arguments of Section 8.1 also extend
Theorems 3.2 and 3.3 to liminf and limsup objectives.
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions. These component values
replace the good and bad BSCC payoffs in the exact encoding.
```

Reading choices.
* **Shape.** Copied from `lemma_6_3_stmt`, with `Φᵢ` replaced by the tail block
  `G.tailBlock kind b` (standalone layout `(x, y, w, c)`: `payoffMatrixWith`,
  `payoffAssignmentWith`) and `Valᵢ` by `G.tailValueFormula kind numbers b hb i`
  (`∃ c w, 𝒞_G(c) ∧ Ψᵢ(x, y, w; c)`). The `∃!` conjunct on `𝒞_G` is not repeated: `𝒞_G` is
  that of Section 6 (`lemma_6_3_stmt`, `exFO_constants_stmt`). The equivalence is stated for every
  solution `c` of `𝒞_G`.
* **One statement for the three objectives**, over `kind : TailKind`; the payoff is
  `kind.payoff game σ i`, i.e. `Game.parityPayoff`, `Game.liminfPayoff` or
  `Game.limsupPayoff` of the decoded profile `σ = decodeProfileAssignment x hx`: the expected
  mean payoff of the auxiliary chain with the component value on internal BSCC transitions.
  For parity this is "the probability of reaching a good BSCC" (component value `1` on good,
  `0` on bad BSCCs); for liminf/limsup the component value is the smallest/largest reward of
  player `i` on the positive-probability labelled transitions of the BSCC.
* **"Expected parity payoffs".** On plays this is the frozen bridge
  `parity_payoff_eq_play_stmt`, which needs `HasNaturalPriorities`. This statement does not
  assume it: the formula and `Game.parityPayoff` both read priorities as `⌊·⌋.toNat`, so they
  agree on every game. Dropping the premise makes the statement stronger, not easier.
* **"Polynomial-size"** is not stated here; it enters through the sentence bounds of the
  transfer statements below.
* The witness layout is that of `FMS/Defs/Applications/ParitySentence.lean`; the deviations
  from the sketch are listed in the module docstring. The premise `hb : ∀ j, 0 < b j` is needed to build the block and is implied by
  `Strat_j(x⃗_j)` for every `j`, as in `lemma_6_3_stmt`. -/
def tail_payoff_formula_stmt : Prop :=
  ∀ (k states actions signals rewards entries extra : ℕ)
    (G : GameInput k states actions signals rewards entries)
    (game : Game k (Fin states) (Fin actions) (Fin signals))
    (numbers : Fin extra → InputNumber) (kind : TailKind),
    G.Valid → G.Represents game →
      ∀ (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (i : Fin k)
        (x : Fin (profileWidth signals actions b) → ℝ)
        (hx : (stratProfile signals actions b).realize x) (y : ℝ),
        (∀ c : Fin (G.constantWidth numbers) → ℝ, (G.constantMatrix numbers).realize c →
          ((∃ w, (G.payoffMatrixWith numbers b (G.tailBlock kind b) hb i).realize
              (G.payoffAssignmentWith numbers b (G.tailBlock kind b) x y w c)) ↔
            y = kind.payoff game (decodeProfileAssignment x hx) i)) ∧
        ((G.tailValueFormula kind numbers b hb i).realize (Fin.append x (fun _ : Fin 1 => y)) ↔
          y = kind.payoff game (decodeProfileAssignment x hx) i)

/-- Section 8.1, the parity transfer of Theorem 3.2, item (1) (unnumbered). Published text:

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
To extend Theorem 3.2 to parity objectives, we need a
polynomial-size formula relating strategy profiles to their expected
parity payoffs. [...]

Using this formula in the equilibrium and value encodings of
Section 6 proves Theorem 3.2 for parity objectives.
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
* **The claim** is `theorem_3_2_nash_stmt` with `main1NashSentence` replaced by
  `(G.parityNashSentence b (.binary 0) ε).clearDenominators` (the Section 6 Nash sentence with the
  tail payoff block, "using this formula in the equilibrium encoding of Section 6") and
  `game.IsEpsNashBounded b ε` replaced by `IsEpsNashWrtPayoff (parityPayoff) (boundedProfiles b)
  ε`, which is `Game.IsEpsNashWrt (boundedProfiles b)` with `game.parityPayoff` in place of
  `game.payoff` ("with the same memory bounds"). `game.parityPayoff σ j` is the probability of
  reaching a BSCC good for player `j`, which is the expected parity objective on plays under
  `HasNaturalPriorities` (frozen `parity_payoff_eq_play_stmt`).
* **Priorities.** "Rewards are non-negative integer priorities" is
  `game.HasNaturalPriorities`. It is there for scope only: the formula and `parityPayoff` agree
  on every game (both read priorities as `⌊·⌋.toNat`), so the statement is weaker than what is
  provable, but stays inside the paper's scope.
* **Bounds.** Size, integer coefficients, `matrixBounds B (max 3 (2k+2)) B` and `altDepth ≤ 2`
  exactly as in `theorem_3_2_nash_stmt`, with `C e` depending only on `k ≥ 1` and the size
  measured by `G.inputSize b (fun _ : Fin 1 => ε)`. PSPACE: see the module docstring
  (Basu–Pollack–Roy, Remark 13.10), documented, not formalised.
* Input class (`G.Valid`, `G.Represents game`), `0 ≤ ε.value`, zero bounds, and the deviations
  of the formula from the sketch: see the module docstring. -/
def parity_transfer_exact_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.parityNashSentence b (.binary 0) ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → game.HasNaturalPriorities → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                IsEpsNashWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) σ))

/-- Section 8.1, the parity transfer of Theorem 3.2, item (2) (unnumbered). Published text
as quoted at `parity_transfer_exact_nash_stmt` (the parity text), with Theorem 3.2 item (2)
as quoted at `theorem_3_2_achieve_stmt`:

```tex
    \item Given a two-player zero-sum game, bounds $\vec{b}\in\mathbb Z_+^2$, a rational $\theta$ and $\eps\ge 0$, check whether there exists a player~$1$ strategy that $\eps$-achieves value $\theta$
        with respect to $\BSB{\vec{b}}$.
```

Reading choices.
* **The claim** is `theorem_3_2_achieve_stmt` with `main1AchieveSentence` replaced by
  `(G.parityThresholdSentence b θ ε).clearDenominators` (the Section 6 threshold sentence with the
  tail payoff block, "using this formula in the value encoding of Section 6") and
  `game.EpsAchievesWrt (boundedProfiles b) ε θ` replaced by `EpsAchievesWrtPayoff (parityPayoff)
  (boundedProfiles b) ε θ`, i.e. with player 1's parity payoff `game.parityPayoff ![σ, π] 0`.
* **Zero sum.** For parity objectives, zero-sum means complementary objectives: player 2
  receives `1 −` player 1's parity payoff. `Game.IsZeroSum` (opposite rewards) does not express
  this, since with non-negative priorities it forces all rewards to be `0`; so there is no
  `IsZeroSum` premise. The sentence only uses player 1's payoff, so the statement holds for
  every two-player game with natural priorities, which covers the zero-sum parity game.
  Section 8.1 reads complementary two-player parity objectives as zero-sum after subtracting
  `1` from player 2's payoff, which does not change either player's preferences; the
  statement covers this reading.
* **Priorities** (`game.HasNaturalPriorities`, scope only) as in
  `parity_transfer_exact_nash_stmt`.
* **Bounds.** As in `theorem_3_2_achieve_stmt`: absolute `C e`, size measured by
  `G.inputSize b (decisionNumbers θ ε)`, `matrixBounds B 6 B` (`6 = max 3 (2·2+2)`),
  `altDepth ≤ 2`. PSPACE: see the module docstring.
* Input class, `0 ≤ ε.value`, zero bounds (no admissible profile, false sentence, as for
  `theorem_3_2_achieve_stmt`) and the deviations of the formula: see the module docstring. -/
def parity_transfer_exact_achieve_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := (G.parityThresholdSentence b θ ε).clearDenominators
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → game.HasNaturalPriorities → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                EpsAchievesWrtPayoff (fun σ j => game.parityPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) (θ.value : ℝ) τ))

/-- Section 8.3.3, the liminf transfer of Theorem 3.2, item (1) (unnumbered). Published text:

```tex
A \emph{liminf} objective for player~$j$ assigns to a play with reward vectors
$(\colour_t)_{t\ge0}$
the value $\liminf_{t\to\infty}\colour_t[j]$.
...
The arguments of Section 8.1 also extend
Theorems 3.2 and 3.3 to liminf and limsup objectives.
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions. These component values
replace the good and bad BSCC payoffs in the exact encoding.
```

with the parity transfer as quoted at `parity_transfer_exact_nash_stmt` and Theorem 3.2 as
quoted at `theorem_3_2_nash_stmt`.

Reading choices.
* **The claim** is `parity_transfer_exact_nash_stmt` with `parityNashSentence` replaced by
  `liminfNashSentence` (component value: the least reward constant `c_ρ` of `𝒞_G` over the
  labels occurring in the BSCC) and `game.parityPayoff` by `game.liminfPayoff`, which is the
  expected liminf objective on plays (frozen `liminf_payoff_eq_play_stmt`).
* **Scope.** The text sits in the subsection on two-player zero-sum concurrent games, but it
  extends Theorem 3.2 itself, so the statement is for every `k`-player partial-information
  game, as Theorem 3.2 is.
* **No `HasNaturalPriorities`**: rewards are arbitrary rationals (binary or scaled literals,
  whose values are the reward constants of `𝒞_G`).
* Bounds, input class, `0 ≤ ε.value`, zero bounds, PSPACE and deviations as in
  `parity_transfer_exact_nash_stmt` and the module docstring. -/
def liminf_transfer_exact_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.liminfNashSentence b (.binary 0) ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                IsEpsNashWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) σ))

/-- Section 8.3.3, the liminf transfer of Theorem 3.2, item (2) (unnumbered). Published text
as quoted at `liminf_transfer_exact_nash_stmt`, with Theorem 3.2 item (2) as quoted at
`parity_transfer_exact_achieve_stmt`, and

```tex
In a two-player zero-sum game we write $r_t$ for player~$1$'s reward
$\colour_t[1]$; player~$2$ receives $-r_t$. Since
$-\liminf_t r_t=\limsup_t(-r_t)$, a liminf objective for player~$1$ is a
limsup objective for player~$2$.
```

Reading choices.
* **The claim** is `parity_transfer_exact_achieve_stmt` with `parityThresholdSentence`
  replaced by `liminfThresholdSentence` and player 1's payoff `game.parityPayoff ![σ, π] 0` by
  `game.liminfPayoff ![σ, π] 0`.
* **Zero sum.** No `Game.IsZeroSum` premise, as for parity, so that the three tail objectives
  have the same shape. The sentence uses only player 1's payoff, so the statement holds for
  every two-player game; the paper's zero-sum case (player 2 receives `-r_t`, a limsup
  objective) is a special case, and dropping the premise only strengthens the statement.
* No `HasNaturalPriorities`. Bounds (`matrixBounds B 6 B`), input class, `0 ≤ ε.value`, zero
  bounds, PSPACE and deviations as in `parity_transfer_exact_achieve_stmt` and the module
  docstring. -/
def liminf_transfer_exact_achieve_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := (G.liminfThresholdSentence b θ ε).clearDenominators
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                EpsAchievesWrtPayoff (fun σ j => game.liminfPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) (θ.value : ℝ) τ))

/-- Section 8.3.3, the limsup transfer of Theorem 3.2, item (1) (unnumbered). Published text:

```tex
Similarly, a \emph{limsup} objective
assigns $\limsup_{t\to\infty}\colour_t[j]$.
...
The arguments of Section 8.1 also extend
Theorems 3.2 and 3.3 to liminf and limsup objectives.
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions. These component values
replace the good and bad BSCC payoffs in the exact encoding.
```

Reading choices as for `liminf_transfer_exact_nash_stmt`, with `limsupNashSentence`
(component value: the largest reward constant over the labels occurring in the BSCC) and
`game.limsupPayoff`, the expected limsup objective on plays (frozen
`limsup_payoff_eq_play_stmt`). No `HasNaturalPriorities`. -/
def limsup_transfer_exact_nash_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (b : Fin k → ℕ) (ε : InputNumber),
      let p := (G.limsupNashSentence b (.binary 0) ε).clearDenominators
      let B := C * (G.inputSize b (fun _ : Fin 1 => ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B (max 3 (2 * k + 2)) B ∧
        p.altDepth ≤ 2 ∧
        (∀ game : Game k (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ σ : FMProfile k (Fin actions) (Fin signals),
                IsEpsNashWrtPayoff (fun σ j => game.limsupPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) σ))

/-- Section 8.3.3, the limsup transfer of Theorem 3.2, item (2) (unnumbered). Published text
as quoted at
`limsup_transfer_exact_nash_stmt` and `liminf_transfer_exact_achieve_stmt`, with Theorem 3.2
item (2) as quoted at `parity_transfer_exact_achieve_stmt`.

Reading choices as for `liminf_transfer_exact_achieve_stmt`, with `limsupThresholdSentence`
and player 1's payoff `game.limsupPayoff ![σ, π] 0`. No `Game.IsZeroSum` premise (the sentence
uses only player 1's payoff; the paper's zero-sum case, in which player 2 receives `-r_t`, is a
special case) and no `HasNaturalPriorities`. -/
def limsup_transfer_exact_achieve_stmt : Prop :=
  ∃ C e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (b : Fin 2 → ℕ) (θ ε : InputNumber),
      let p := (G.limsupThresholdSentence b θ ε).clearDenominators
      let B := C * (G.inputSize b (decisionNumbers θ ε) + 1) ^ e
      p.size ≤ B ∧ p.integerCoefficients ∧ p.matrixBounds B 6 B ∧ p.altDepth ≤ 2 ∧
        (∀ game : Game 2 (Fin states) (Fin actions) (Fin signals),
          G.Valid → G.Represents game → 0 ≤ ε.value →
            (Sentence.realize p ↔
              ∃ τ : FMStrategy (Fin actions) (Fin signals),
                EpsAchievesWrtPayoff (fun σ j => game.limsupPayoff σ j) (boundedProfiles b)
                  (ε.value : ℝ) (θ.value : ℝ) τ))

end FMS.Statements

end
