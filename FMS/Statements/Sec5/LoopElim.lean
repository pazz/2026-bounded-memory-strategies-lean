module

public import FMS.Defs.Elimination
public import FMS.Defs.MeanPayoff
public import FMS.Hypotheses

/-!
# Lemma 5.13: loop elimination

Definition 5.11 (loop elimination) is formalised as `MarkovChain.eliminateLoop` in
`FMS/Defs/Elimination.lean`. The state type is unchanged; the distinguished state `n` is an arbitrary state
(the paper numbers the states `1,…,n` only to name it). The definition's hypothesis
`0 < P(n,n) < 1` is passed as the two arguments `hloop : 0 < M.P n n` and
`hexit : M.P n n < 1`.

Labels on the edges `(n,j)` with `P(n,j) = 0` and on `(n,n)` in `M'` are left unspecified by
the paper; Lean sets them to `0`. These edges have probability `0` in `M'`, so they do not
affect the run measure of `M'`.

The lemma states only equality of the values `𝔼_s[MPR]`. That `M'` is a summary of `M` is
a step of the paper's proof, not part of the statement, so it is not stated here.
-/

@[expose] public section

namespace FMS

namespace Statements

universe u

/-- **Lemma 5.13**.

```tex
Suppose $M'$ results from $M$ by eliminating loop $n$.
    Then
    $\ExpOf{M}{s}{\MPR}=\ExpOf{M'}{s}{\MPR}$
    for every state $s\le n$.
```

Here `M = (S, P, r, d)` is an arbitrary finite Markov chain with rewards and positive
durations (`FMS.MarkovChain`), `n` is a state with `0 < P(n,n) < 1` (the hypothesis of
Definition 5.11), `M'` is `M.eliminateLoop n hloop hexit`, "every state
`s ≤ n`" is every state of `S = {1,…,n}`, and `𝔼^M_s[MPR]` is `M.expectedMPR s`, the
expectation over runs of `M` from `s` of the mean-payoff ratio (Equation (1)). -/
def lemma_5_13_stmt : Prop :=
  ∀ (S : Type u) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MarkovChain S) (n : S) (hloop : 0 < M.P n n) (hexit : M.P n n < 1) (s : S),
    M.expectedMPR s = (M.eliminateLoop n hloop hexit).expectedMPR s

end Statements

end FMS

end
