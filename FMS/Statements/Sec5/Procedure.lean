module

public import FMS.Defs.MeanPayoff
public import FMS.Defs.Procedure
public import FMS.Defs.QChain
public import FMS.Defs.Examples

/-!
# Section 5.3: the elimination procedure

The procedure of Section 5.3 (computing mean-payoff values, unnumbered) and Example 5.1.
The procedure is `FMS.MarkovChain.procedureWithOrder` / `FMS.MarkovChain.procedure` in
`FMS/Defs/Procedure.lean`; its executable rational version is `FMS.valueQ` in
`FMS/Defs/QChain.lean`.
-/

@[expose] public section

namespace FMS

namespace Statements

universe u

/-- **Section 5.3, value of the elimination procedure, every elimination order**
(unnumbered).

```tex
Indeed, suppose we want to determine $\ExpOf{M}{s}{\MPR}$.
By Lemmas 5.10 and 5.13,
any sequence of applicable elimination steps that keeps $s$ preserves
the expected \mpr\ of $s$.
For definiteness we use the following order. While some state $n\neq s$
of the current chain has $\probm(n,n)<1$, eliminate the loop at $n$ if
$\probm(n,n)>0$, and then eliminate $n$. Finally, if $0<\probm(s,s)<1$,
eliminate the loop at $s$. Let $M'$ be the resulting chain.
A state $n\neq s$ remains in $M'$ only if it is absorbing, and $s$ is
either absorbing or has no self-loop, so every BSCC of $M'$ is a single
absorbing state. Each step yields a summary (see the proofs of
Lemmas 5.10 and 5.13), so the BSCCs of $M$ and $M'$
correspond.
Now, if $s$ is absorbing in $M'$, then trivially
$\ExpOf{M'}{s}{\MPR} = \rew'(s,s) / \dur'(s,s)$.
Otherwise all successors of $s$ are absorbing, and
$\ExpOf{M'}{s}{\MPR} =\sum_{i\neq s} \probm'(s,i) \left(\rew'(i,i) / \dur'(i,i)\right)$.
```

Formalisation. The paper's schedule leaves the choice of `n` open ("some state `n ≠ s`")
and says any such sequence preserves the value; this statement quantifies over every
choice rule of the form "the first eligible state in an exhaustive list `order`",
`M.procedureWithOrder s order complete` (`complete` says every state occurs in `order`;
after each state elimination the list is restricted to the survivors, keeping their order).
`(…).value` is the paper's final formula (`MarkovChain.terminalValue`) evaluated in the
resulting chain `M'` at the surviving copy of `s`: `r'(s,s)/d'(s,s)` if `P'(s,s) = 1`,
else `∑_{i ≠ s} P'(s,i) · r'(i,i)/d'(i,i)`. The statement says this number is
`𝔼^M_s[MPR]` (`M.expectedMPR s`, Equation (1)). The paper's intermediate claims (every BSCC
of `M'` is a single absorbing state, at most `2|S| - 1` steps) are carried as fields and
lemmas of `ProcedureResult` in `Defs/Procedure.lean`; the correspondence between BSCCs of
`M` and `M'` is not part of this statement. The state type is an arbitrary finite type
with the measurable structure used by `expectedMPR`; no further hypothesis. -/
def procedureWithOrder_value_stmt : Prop :=
  ∀ (St : Type u) [Fintype St] [DecidableEq St] [MeasurableSpace St]
    [MeasurableSingletonClass St]
    (M : MarkovChain St) (s : St) (order : List St) (complete : ∀ i, i ∈ order),
    (M.procedureWithOrder s order complete).value = M.expectedMPR s

/-- **Section 5.3, value of the elimination procedure** (unnumbered).

Published text: as for `procedureWithOrder_value_stmt`.

Formalisation. The paper fixes the loop-then-state schedule but leaves open which eligible
state `n` ("some state `n ≠ s`") is taken next. `M.procedure s` resolves this choice by
Lean's choice of enumeration of the state type, `Finset.univ.toList` (fixed but
noncomputable), taking the first eligible state in it; i.e. it is `procedureWithOrder` with
that list, a special case of `procedureWithOrder_value_stmt`. -/
def procedure_value_stmt : Prop :=
  ∀ (St : Type u) [Fintype St] [DecidableEq St] [MeasurableSpace St]
    [MeasurableSingletonClass St]
    (M : MarkovChain St) (s : St),
    (M.procedure s).value = M.expectedMPR s

/-- **Correctness of the executable procedure over `ℚ`** (not a paper result).

It certifies that the executable rational implementation `FMS.valueQ` of the schedule of
Section 5.3 (see `procedureWithOrder_value_stmt` for the published text), run with the
states of `Fin n` scanned in ascending order, computes the expected mean-payoff ratio
`𝔼^M_s[MPR]` of the real chain obtained by casting the rational probabilities, rewards and
durations of `M` (`QChain.toReal`). No hypothesis beyond the well-formedness fields of
`QChain`. -/
def valueQ_eq_stmt : Prop :=
  ∀ (n : ℕ) (M : QChain (Fin n)) (s : Fin n),
    ((valueQ M s : ℚ) : ℝ) = M.toReal.expectedMPR s

/-- **Example 5.1**, and **Example 5.14** (unlabelled), which completes it.

Example 5.1:

```tex
Consider the chain $M$ of Figure 2a, with states $1,2,3$, all
durations $1$, and edges $1\to2$ with $(\probm,\rew)=(1,0)$, a self-loop
at $2$ with $(\frac12,4)$, $2\to3$ with $(\frac12,0)$ and $3\to2$ with
$(1,1)$. State $1$ is transient and $\{2,3\}$ is the only BSCC. In the long run, the chain visits
state $3$ half as often as state $2$, since every visit to $3$ comes from $2$
and a step from $2$ goes to $3$ with probability $\frac12$. Thus the
chain spends fractions $\frac23$ and $\frac13$ of its steps in states
$2$ and $3$, respectively. Since each step has duration $1$ and the
expected one-step rewards at $2$ and $3$ are $2$ and $1$, the mean
payoff from state $1$ is
$\ExpOf{M}{1}{\MPR}=\frac23\cdot2+\frac13\cdot1=\frac53$.
```

Example 5.14:

```tex
For the chain of Example 5.1, both elimination orders in
Figure 2 preserve the value, although only the order starting
with state~$3$ follows the schedule above. In both cases state~$2$ is absorbing,
with $\probm'(1,2)=1$. Hence
$\ExpOf{M}{1}{\MPR}=\probm'(1,2)\,\rew'(2,2)/\dur'(2,2)=\frac53$.
```

Formalisation. The chain is the real chain `FMS.Examples.runningExample`
(`FMS/Defs/Examples.lean`), whose entries are literally those of the paper, with paper
states `1,2,3` indexed by `0,1,2 : Fin 3`; so paper state `1` is `0`. (The rational copy
`Examples.runningExampleQ` casts to it, `Examples.runningExampleQ_toReal`.) Only the value
claim is stated; that the procedure computes it is `procedureWithOrder_value_stmt` /
`valueQ_eq_stmt`. -/
def running_example_value_stmt : Prop :=
  Examples.runningExample.expectedMPR 0 = 5 / 3

end Statements

end FMS

end
