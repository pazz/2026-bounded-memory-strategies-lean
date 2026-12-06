module

public import FMS.Defs.Summary
public import FMS.Hypotheses

/-!
# Lemma 5.6: summaries preserve expected mean-payoff ratios

Definition 5.5 (summary) is formalised as `FMS.MarkovChain.IsSummary` in
`FMS/Defs/Summary.lean`.
-/

@[expose] public section

namespace FMS

namespace Statements

universe u v w

/-- **Lemma 5.6**.

```tex
If $M'$ is a summary of $M$ and $s\in\states\cap\states'$, then
$\ExpOf{M}{s}{\MPR} = \ExpOf{M'}{s}{\MPR}$.
```

Formalisation. `M = (States, P, r, d)` and `M' = (States', P', r', d')` are finite Markov
chains with rewards and positive durations (`FMS.MarkovChain`) on finite types `S` and `T`.
As in Definition 5.5, the paper's common state set `States ∩ States'` is
given by embeddings `e : S ↪ A` and `e' : T ↪ A` into a common type `A`: a state
`s ∈ States ∩ States'` is a pair `s : S`, `t : T` with `e s = e' t`. "`M'` is a summary of
`M`" is `M'.IsSummary M e e'` (`FMS.MarkovChain.IsSummary`, Definition 5.5). `𝔼^M_s[MPR]` is
`M.expectedMPR s`, the expectation over runs of `M` from `s` of the mean-payoff ratio of
Equation (1).

Conventions of `IsSummary`, which only enter through the hypothesis: its reach
probabilities count a visit at time `0`, whereas the paper's `Reach{C}` needs a hit at a
time `≥ 1`; for a BSCC `C` the two agree from every start
state. Return-cycle totals are `0` on runs that never return (in the paper the summation
limit is `∞`); clause 3 of `IsSummary` only reads them at recurrent states, where
non-return is null. Clause 3 asks for recurrence in `M`; by clause 1 the matching state is
then recurrent in `M'` as well. -/
def lemma_5_6_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (T : Type v) [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (A : Type w) (M : MarkovChain S) (M' : MarkovChain T) (e : S ↪ A) (e' : T ↪ A),
    M'.IsSummary M e e' →
    ∀ (s : S) (t : T), e s = e' t →
      M.expectedMPR s = M'.expectedMPR t

end Statements

end FMS

end
