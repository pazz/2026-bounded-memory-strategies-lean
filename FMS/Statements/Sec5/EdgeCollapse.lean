module

public import FMS.Defs.Summary
public import FMS.Defs.Elimination

/-!
# Lemma 5.7: edge collapse
-/

@[expose] public section

namespace FMS

namespace Statements

universe u

/-- **Lemma 5.7** (Edge collapse).

```tex
Let $M$ be a Markov chain, let $i,j$ be states with $\probm(i,j)=0$,
and let $S\subseteq\states\setminus\{i,j\}$ be a set of states such that,
for every $x\in S$, $\probm(x,j)=1$ and $\probm(k,x)=0$ for all $k\neq i$.
Let $M'$ be obtained by removing $S$ and replacing the paths
$i\to x\to j$, for $x\in S$, by a direct edge $i\to j$.
All other edges between states outside $S$ are unchanged.
In $M'$, let $\probm'(i,j)=\sum_{x\in S}\probm(i,x)$. If $\probm'(i,j)>0$, let
\begin{align*}
  \rew'(i,j) &= \frac{1}{\probm'(i,j)}\sum_{x\in S}\probm(i,x)\bigl(\rew(i,x)+\rew(x,j)\bigr),\\
  \dur'(i,j) &= \frac{1}{\probm'(i,j)}\sum_{x\in S}\probm(i,x)\bigl(\dur(i,x)+\dur(x,j)\bigr);
\end{align*}
otherwise $(i,j)$ is not an edge of $M'$.
Then $M'$ is a summary of $M$, with state set $\states\setminus S$.
```

Formalisation. The state type of `M` is a finite type `St`; the paper's set `S` is the
finset `removed`; `i` and `j` are `source` and `target`, elements of the retained subtype
`{s // s ∉ removed}`, which encodes `S ⊆ States \ {i,j}` (`i = j` is allowed, as in the
paper). The three hypotheses of the lemma are exactly the arguments `hAbsent` (`P(i,j) = 0`),
`hExit` (`P(x,j) = 1` for `x ∈ S`) and `hEntry` (`P(k,x) = 0` for every state `k ≠ i` of
`M`, including `k ∈ S`, and every `x ∈ S`). `M'` is `FMS.MarkovChain.collapseEdges`, which
builds `P'`, `r'`, `d'` as in the paper; when `P'(i,j) = 0` the edge is absent and its labels
are `0` (`0/0`), and all other edges keep their probabilities and labels (rows other than
`i` have no mass into `S` by `hEntry`).

"`M'` is a summary of `M`, with state set `States \ S`" is `FMS.MarkovChain.IsSummary`
(Definition 5.5) with the shared states identified by the identity embedding of `St` and
the subtype embedding of `{s // s ∉ removed}` into `St`, so that `States ∩ States'` is
`States \ S`.

Conventions of `IsSummary`: its reach probabilities count a visit at time `0`, whereas the
paper's `Reach{C}` needs a hit at a time `≥ 1`; for a BSCC `C` the two agree from every
start state (they coincide from states outside `C`, and both are `1` from states in `C`,
which a BSCC re-enters almost surely). Return-cycle totals are `0` on runs that never
return (the paper: `∞`); clause 3 of `IsSummary` only reads them at recurrent states, where
non-return is null. -/
def lemma_5_7_stmt : Prop :=
  ∀ (St : Type u) [Fintype St] [DecidableEq St] [MeasurableSpace St]
    [MeasurableSingletonClass St]
    (M : MarkovChain St) (removed : Finset St) (source target : {s // s ∉ removed})
    (hAbsent : M.P source target = 0)
    (hExit : ∀ x ∈ removed, M.P x target = 1)
    (hEntry : ∀ k : St, k ≠ source → ∀ x ∈ removed, M.P k x = 0),
    (M.collapseEdges removed source target hAbsent hExit hEntry).IsSummary M
      (Function.Embedding.refl St) (Function.Embedding.subtype (· ∉ removed))

end Statements

end FMS

end
