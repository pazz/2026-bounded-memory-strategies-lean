module

public import FMS.Defs.Summary
public import FMS.Hypotheses

/-!
# Section 5.1: cycle values and Lemma 5.3

Definition 5.2 (cycle values) is formalised in `FMS/Defs/Summary.lean`:

* `XHT{C}` (the least `k ≥ 1` with `s_k ∈ C`, or `∞`) is `MarkovChain.firstPositiveHit C`,
  with values in `WithTop ℕ`;
* `XRS{t} = ∑_{k=1}^{XHT{t}} r(s_{k-1},s_k)` and `XDS{t} = ∑_{k=1}^{XHT{t}} d(s_{k-1},s_k)`
  are `M.cycleReward t` and `M.cycleDuration t`;
* `𝔼_s[XRS{s}]` and `𝔼_s[XDS{s}]` are `M.expectedCycleReward s` and
  `M.expectedCycleDuration s` (Bochner integrals over `M.runMeasure s`).

Deviation from the paper: on a run that never hits `t` at a positive time, the paper's sums
are infinite, while Lean's `cycleReward` and `cycleDuration` are `0`. The statement below
only uses these expectations at recurrent states, where (as the paper's proof shows) the
return time `XHT{s}` is finite almost surely and integrable, so the two readings give the
same (finite) expectations. Lemma 5.3 does not use reachability, so the time-0 convention of
`reachEvent` is irrelevant here.
-/

@[expose] public section

namespace FMS

namespace Statements

open MeasureTheory

universe u

/-- **Lemma 5.3**.

```tex
If $s$ is recurrent then
$\ExpOf{}{s}{\MPR} = \ExpOf{}{s}{\XRS{s}} / \ExpOf{}{s}{\XDS{s}}$.
```

Here the chain is an arbitrary finite Markov chain `M = (S, P, r, d)` with rewards and
positive durations (`FMS.MarkovChain`, Section 5), "recurrent" means "belongs to a BSCC"
(`MarkovChain.IsRecurrent`), `𝔼_s[MPR]` is the expectation over runs from `s` of the
mean-payoff ratio of Equation (1) (`expectedMPR`), and `XRS{s}`, `XDS{s}` are the reward and
duration of the return cycle from `s` (Definition 5.2; `cycleReward`, `cycleDuration`, which
are `0` on runs that never return, a null set from a recurrent `s`). -/
def lemma_5_3_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MarkovChain S) (s : S),
    M.IsRecurrent s →
    M.expectedMPR s = M.expectedCycleReward s / M.expectedCycleDuration s

end Statements

end FMS

end
