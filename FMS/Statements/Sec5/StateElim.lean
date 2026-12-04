module

public import FMS.Defs.MeanPayoff
public import FMS.Defs.Elimination

/-!
# Lemma 5.10: state elimination

The construction of Definition 5.8 is `FMS.MarkovChain.eliminateState` in
`FMS/Defs/Elimination.lean`.
-/

@[expose] public section

namespace FMS

namespace Statements

universe u

/-- **Lemma 5.10**.

```tex
Suppose $M'$ results from $M$ by eliminating state $n$.
    Then
    $\ExpOf{M}{s}{\MPR}=\ExpOf{M'}{s}{\MPR}$
    for every state $s\neq n$.
```

Here "$M'$ results from $M$ by eliminating state $n$" refers to Definition 5.8:

```tex
Let $M=(\states,\probm,\rew,\dur)$ be a Markov chain with states $\states=\{1,\dots,n\}$ and transition matrix $\probm$ so that $\probm(n,n)=0$
(state $n$ does not have a self-loop).
The Markov chain $M'=(\states',\probm',\rew',\dur')$ {results from $M$ by eliminating state $n$}
if it has states $\states'=\states \setminus \{n\}$ and,
for every two states $i,j\neq n$, the values of probabilities, rewards, and durations are updated as follows
(see Figure 3).
For each such pair, write $a=\probm(i,j)$ and
$b=\probm(i,n)\probm(n,j)$.
\begin{align*}
        \probm'(i,j) &~\eqdef~ a+b,\\
        \rew'(i,j)   &~\eqdef~
        \dfrac{a\rew(i,j)+b(\rew(i,n)+\rew(n,j))}{\probm'(i,j)},\\
        \dur'(i,j)   &~\eqdef~
        \dfrac{a\dur(i,j)+b(\dur(i,n)+\dur(n,j))}{\probm'(i,j)},
\end{align*}
whenever $a+b>0$; otherwise $(i,j)$ is not an edge of $M'$ and $\probm'(i,j)=0$.
```

Formalisation. The state type of `M` is an arbitrary finite type `St` (the paper's
numbering `{1,…,n}` only singles out the eliminated state, here an arbitrary `n : St`).
The only hypothesis of the definition, `P(n,n) = 0`, is the argument `hn`; the lemma adds
none. `M'` is `M.eliminateState n hn` on the subtype `{i // i ≠ n}`, whose `P'`, `r'`,
`d'` are exactly the formulas above; on non-edges (`a + b = 0`) its labels are `0` (`0/0`),
where the paper leaves them undefined. These labels are irrelevant to `𝔼^{M'}_s[MPR]`,
since almost every run uses only edges of positive probability. "Every state `s ≠ n`" is
an element `s` of the subtype, and `𝔼^M_s[MPR]` is `M.expectedMPR ↑s` (Equation (1),
`FMS/Defs/MeanPayoff.lean`). -/
def lemma_5_10_stmt : Prop :=
  ∀ (St : Type u) [Fintype St] [DecidableEq St] [MeasurableSpace St]
    [MeasurableSingletonClass St]
    (M : MarkovChain St) (n : St) (hn : M.P n n = 0) (s : {i // i ≠ n}),
    M.expectedMPR (s : St) = (M.eliminateState n hn).expectedMPR s

end Statements

end FMS

end
