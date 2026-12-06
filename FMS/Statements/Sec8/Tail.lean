module

public import FMS.Defs.PlayMeasure
public import FMS.Defs.Applications.Tail

/-!
# Parity, liminf and limsup payoffs on plays (Section 8.1)

For each of these objectives, the expected payoff of a finite-memory profile equals the
evaluation of its labelled bottom strongly connected components. These are instances of
the Section 8.1 argument stated generally in `wel_payoff_eq_play_stmt`. The liminf bridge
also supplies the payoff semantics for Corollary 8.8.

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
\item \emph{Parity}: rewards are non-negative integer priorities, and
  player~$j$ receives payoff $1$ if the largest priority occurring
  infinitely often is even, and $0$ otherwise. The condition is given by the
  single formula $\bigvee_{x\in R_j,\,x\text{ even}}\bigl(x\in\mathrm{Inf}_j(\rho)\land
  \bigwedge_{y\in R_j,\,y>x}y\notin\mathrm{Inf}_j(\rho)\bigr)$.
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
  stay distinct even between the same induced states, as required in Section 8.1.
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

/-- Section 8.1, the liminf payoff of a finite-memory profile (unnumbered). Published text:

```tex
\item \emph{Liminf}: $\liminf_{t\to\infty}\colour_t[j]=\min\mathrm{Inf}_j(\rho)
  =x_1+\sum_{k=2}^{m}(x_k-x_{k-1})\,\psi_k(\rho)$, where
  $\psi_k(\rho)=\bigwedge_{y\in R_j,\,y<x_k}y\notin\mathrm{Inf}_j(\rho)$
  (the constant $x_1$ is the weight of the formula that always holds).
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

/-- Section 8.1, the limsup payoff of a finite-memory profile (unnumbered). Published text:

```tex
\item \emph{Limsup}: $\limsup_{t\to\infty}\colour_t[j]=\max\mathrm{Inf}_j(\rho)
  =x_1+\sum_{k=2}^{m}(x_k-x_{k-1})\,\chi_k(\rho)$, where
  $\chi_k(\rho)=\bigvee_{y\in R_j,\,y\ge x_k}y\in\mathrm{Inf}_j(\rho)$.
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
