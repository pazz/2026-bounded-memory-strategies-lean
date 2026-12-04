module

public import FMS.Defs.PlayMeasure
public import FMS.Defs.Applications.Tail

/-!
# Parity, liminf and limsup objectives: semantic bridges (Sections 8.1 and 8.3.3)

Section 8.1 (parity objectives, unnumbered) and Section 8.3.3 (liminf and limsup
objectives, unnumbered) transfer the upper bounds of Theorems 3.2 and 3.3 to these
objectives by replacing the mean-payoff evaluation of each induced chain. This file states
the semantic step that the transfer rests on: for a finite-memory profile, the expected objective on plays equals
the BSCC evaluation of the induced chain on realised labels (`Game.parityPayoff`,
`Game.liminfPayoff`, `Game.limsupPayoff`, `FMS/Defs/Applications/Tail.lean`).

Conventions.
* The paper's expected outcome of a finite-memory profile `σ` is the integral over the play
  measure of its canonical behavioural profile, `G.playExpectedObjective obj
  σ.toHistoryProfile` (`FMS/Defs/PlayMeasure.lean`). `(ω t).reward j` is the
  reward `c_t[j]` of stage `t`.
* Lean player `j : Fin k` is the paper's player `j + 1`.
-/

@[expose] public section

namespace FMS.Statements

open MeasureTheory Filter

universe u v w

/-- Section 8.1, the parity payoff of a finite-memory profile (unnumbered). Published text:

```tex
For parity objectives, rewards $\colour_t[j]$ are non-negative
integer priorities. Player $j$ receives payoff $1$ if
$\limsup_{t\to\infty}\colour_t[j]$, the largest priority occurring
infinitely often, is even, and $0$ otherwise.
...
Fix a finite-memory strategy profile. Almost surely, its induced
chain reaches a bottom strongly connected component (BSCC), and every
transition with positive probability inside that component occurs
infinitely often.
Call a BSCC \emph{good} for player $j$ if its largest supported priority
for that player is even, and \emph{bad} otherwise. The expected parity
payoff is therefore the probability of reaching a good BSCC.
```

Reading choices.
* "Rewards are non-negative integer priorities" is `G.HasNaturalPriorities` (every
  supported reward is a natural number). The priority of a stage is
  `⌊(ω t).reward j⌋.toNat`, which is the reward itself on supported outcomes.
* The parity objective is `parityObjective C`, where `C` is the finite set of priorities
  of the reward alphabet: payoff `1` if the largest priority in `C` occurring infinitely
  often is even, and `0` otherwise.
* "The probability of reaching a good BSCC" is `G.parityPayoff σ j`: the expected mean
  payoff of the auxiliary chain that gives reward `1` to supported edges inside good BSCCs
  and `0` elsewhere, with good/bad determined by the priorities on the positive-probability
  *labelled* transitions (`Game.labelledMass`), so transitions with different priorities
  stay distinct even between the same induced states, as Section 8.1 requires ("Here we keep
  transitions with different priorities distinct, even when they have the same endpoints").
  Its expected mean payoff is the probability of reaching a good BSCC, since every run
  reaches a BSCC almost surely. -/
def parity_payoff_eq_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k),
    G.HasNaturalPriorities →
      G.playExpectedObjective
          (fun ω => parityObjective (G.rewards.image fun q => q.floor.toNat)
            (fun t => (((ω t).reward j : ℚ).floor).toNat))
          σ.toHistoryProfile =
        G.parityPayoff σ j

/-- Section 8.3.3, the liminf payoff of a finite-memory profile (unnumbered). Published
text:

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
For approximation, we assign each internal transition its component's
value and assign reward zero elsewhere.
```

Reading choices.
* The objective is `liminf_t c_t[j]` on plays, with rational rewards cast to `ℝ`.
* `G.liminfPayoff σ j` is the expected mean payoff of the auxiliary chain that assigns to
  each supported internal edge of a BSCC the smallest reward of player `j` on the
  positive-probability labelled transitions inside that BSCC, and `0` elsewhere. -/
def liminf_payoff_eq_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k),
    G.playExpectedObjective
        (fun ω => liminf (fun t => (((ω t).reward j : ℚ) : ℝ)) atTop)
        σ.toHistoryProfile =
      G.liminfPayoff σ j

/-- Section 8.3.3, the limsup payoff of a finite-memory profile (unnumbered). Published
text:

```tex
Similarly, a \emph{limsup} objective
assigns $\limsup_{t\to\infty}\colour_t[j]$.
...
For a fixed finite-memory profile, the payoff in a reached BSCC
is almost surely the smallest or largest reward, respectively,
among its positive-probability labelled transitions.
```

Reading choices as for `liminf_payoff_eq_play_stmt`, with the largest reward on the
positive-probability labelled transitions inside the reached BSCC
(`G.limsupPayoff σ j`). -/
def limsup_payoff_eq_play_stmt : Prop :=
  ∀ {k : ℕ} {S : Type u} {A : Type v} {Sig : Type w}
    [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig] [DecidableEq Sig]
    (G : Game k S A Sig) (σ : FMProfile k A Sig) (j : Fin k),
    G.playExpectedObjective
        (fun ω => limsup (fun t => (((ω t).reward j : ℚ) : ℝ)) atTop)
        σ.toHistoryProfile =
      G.limsupPayoff σ j

end FMS.Statements

end
