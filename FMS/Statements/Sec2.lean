module

public import FMS.Defs.Solution
public import FMS.Hypotheses

/-!
# Section 2, "Objectives": soundness of the mean-payoff outcome

These results are unnumbered in the paper. They make precise the following sentences of the
paragraph "Objectives" in Section 2:

```tex
In a two-player zero-sum mean-payoff game we specify only player~$1$'s rewards
$\colour_i[1]$, and $\obj_2=-\obj_1$.
Under finite-memory strategy profiles the averages converge almost surely,
so $\ExpOf{\sigma}{}{\obj_2}$ is the expected mean payoff for the
rewards $-\colour_i[1]$.
```

They also discharge two points about the definitions: `FMS.MarkovChain.expectedMPR` is a
Bochner integral, which is silently `0` when `MPR` is not integrable, and
`payoff σ 1 = -payoff σ 0` in zero-sum games is not definitional
(`liminf (-x) = -limsup x`).

In the formalisation, the outcome of a finite-memory profile is the expected `MPR` of the
induced finite chain (`FMS.Game.payoff`), so "under finite-memory strategy profiles the
averages converge almost surely" is stated for every finite Markov chain with rewards and
positive durations (`mpr_ae_limit_stmt`; with the unit durations of induced chains the ratio is
exactly the average `(1/N) ∑ c_i`).
-/

@[expose] public section

namespace FMS

namespace Statements

open MeasureTheory Filter

universe u v w

/-- Section 2, "Objectives", **`MPR` is integrable** (unnumbered). A prerequisite of the
published sentence

```tex
Under finite-memory strategy profiles the averages converge almost surely,
so $\ExpOf{\sigma}{}{\obj_2}$ is the expected mean payoff for the
rewards $-\colour_i[1]$.
```

For every finite Markov chain `M` (rewards `r`, durations `d > 0` on edges, as in
`FMS.MarkovChain`) and every start state `s`, the mean-payoff ratio
`MPR(ρ) = liminf_N (∑_{i<N} r(sᵢ,sᵢ₊₁)) / (∑_{i<N} d(sᵢ,sᵢ₊₁))` (Equation (1)) is integrable with respect to the distribution of runs
of `M` from `s`. Hence `expectedMPR s = 𝔼^M_s[MPR]` is a genuine expectation and not the junk
value `0` of the Bochner integral. -/
def mpr_integrable_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MarkovChain S) (s : S),
    Integrable M.MPR (M.runMeasure s)

/-- Section 2, "Objectives", **the liminf in `MPR` is almost surely a limit** (unnumbered).
Published sentence:

```tex
Under finite-memory strategy profiles the averages converge almost surely,
```

For every finite Markov chain `M` and every start state `s`, for almost every run `ω` of `M`
from `s`, the sequence of ratios
`N ↦ (∑_{i<N} r(ωᵢ,ωᵢ₊₁)) / (∑_{i<N} d(ωᵢ,ωᵢ₊₁))`, i.e. exactly the sequence whose `liminf`
defines `M.MPR ω` (Equation (1)), converges to
`M.MPR ω`. The term `N = 0` is `0 / 0 = 0` in Lean, as in the definition of `MPR`; it does
not affect convergence. With unit durations (as in the chains induced by finite-memory
profiles) the ratio is the average `(1/N) ∑_{i<N} r(ωᵢ,ωᵢ₊₁)` of the paper's sentence. -/
def mpr_ae_limit_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MarkovChain S) (s : S),
    ∀ᵐ ω ∂(M.runMeasure s),
      Tendsto (fun N => M.cumReward ω N / M.cumDuration ω N) atTop (nhds (M.MPR ω))

/-- Section 2, "Objectives", **zero-sum payoffs** (unnumbered). Published sentences:

```tex
A two-player game is \emph{zero-sum} if $\obj_2=-\obj_1$.
```

and

```tex
In a two-player zero-sum mean-payoff game we specify only player~$1$'s rewards
$\colour_i[1]$, and $\obj_2=-\obj_1$.
Under finite-memory strategy profiles the averages converge almost surely,
so $\ExpOf{\sigma}{}{\obj_2}$ is the expected mean payoff for the
rewards $-\colour_i[1]$.
```

In a two-player game `G` that is zero-sum in the sense of `FMS.Game.IsZeroSum` (player 2's
reward is the negation of player 1's on every outcome of positive probability), for every
profile `σ` of finite-memory strategies, player 2's outcome is the negation of player 1's.
Players are 0-based in Lean: the paper's player 1 is `0`, player 2 is `1`. -/
def payoff_zero_sum_stmt : Prop :=
  ∀ {S : Type u} {A : Type v} {Sig : Type w} [Fintype S] [DecidableEq S] [Fintype A]
    [Fintype Sig] [DecidableEq Sig] (G : Game 2 S A Sig),
    G.IsZeroSum →
    ∀ σ : FMProfile 2 A Sig, G.payoff σ 1 = -G.payoff σ 0

/-- **Bounds on the expected mean-payoff ratio** (not a paper result). A sanity check of
`FMS.MarkovChain.expectedMPR`, the expectation of the ratio of Equation (1).

For every finite Markov chain `M`, if the reward of every edge (`P(i,j) > 0`) lies between
`a` and `b` times its duration, i.e. `a ≤ r(i,j)/d(i,j) ≤ b` on edges, then
`a ≤ 𝔼^M_s[MPR] ≤ b` for every start state `s`. Bounds are stated with arbitrary `a`, `b`
rather than the min/max over edges, which is equivalent and avoids empty-set conventions. -/
def expectedMPR_mem_Icc_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MarkovChain S) (a b : ℝ),
    (∀ i j, 0 < M.P i j → a * M.d i j ≤ M.r i j ∧ M.r i j ≤ b * M.d i j) →
    ∀ s, M.expectedMPR s ∈ Set.Icc a b

end Statements

end FMS

end
