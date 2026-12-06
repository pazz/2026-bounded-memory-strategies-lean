module

public import FMS.Defs.ExFOR
public import FMS.Defs.ReachabilityInput
public import FMS.Defs.IrredundantInput
public import FMS.Statements.Sec4.Irredundant

/-!
# Corollary 3.6: input size of the membership search

The input of the reachability-to-mean-payoff translation has size polynomial in
the encoded reachability instance. This bound controls the budgets of the search
from Theorem 3.3 used by the membership proof of Corollary 3.6.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR.ExFOR

/-- **Corollary 3.6**, instance size of the membership search.

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

Membership part of the proof (end of Section 4.2):

```tex
For membership, let $G$ and $0\le\theta_l<\theta_u\le1$ be an input of
Theorem 3.5(2). Making the target states absorbing,
where their self-loops have reward $1$ (and emit a unique dummy signal),
and with reward $0$ elsewhere, turns the
reachability objective into a mean-payoff objective without changing
any value. We run the search of Theorem 3.3(2) with
$\vec b=\vec1$, threshold $\theta=\theta_u$ and $\eps=(\theta_u-\theta_l)/2$.
[...]
Hence deciding whether an accepting computation exists solves the
problem, and this is in $\NP^{\NP}$.
```

Formalisation. `corollary_3_6_stmt` bounds the guesses and oracle
certificates of the search polynomially in its input length
`L = R'.inputSize ![1, 1] (decisionNumbers (.binary u) (.binary ((u-l)/2)))` for any valid
encoding `R'` of the translated mean-payoff game. "This is in NP^NP" for the reachability
problem needs `L` to be polynomial in the length of the reachability input `(G, T, l, u)`
(the variables `l u` are the paper's `θ_l, θ_u`). This
statement says so for the encoded translation `R' = R.toZeroSumMeanPayoffInput T`
(`FMS/Defs/ReachabilityInput.lean`; it is a valid ANR encoding of `G.toZeroSumMeanPayoff T`
with binary rewards whenever `R` is a valid ANR encoding of `G`, by the definitional lemmas
`toZeroSumMeanPayoffInput_valid`, `_hasANR`, `_represents`, `_reward_binary`):

* `R : ReachabilityInput 2 states actions signals entries` with `R.Valid` (the input
  convention of Section 3 for the reachability game), target `T`, thresholds `l u : ℚ` in binary;
* the reachability input length is `R.inputSize T l u` (game table, target list, binary `l` and
  `u`; see the module docstring, "Charging conventions");
* conclusion: `L ≤ c * (R.inputSize T l u + 1)^e` for absolute constants `c e`.

The bound holds for all `l u : ℚ`; the hypotheses `0 ≤ l < u ≤ 1` of Theorem 3.5 are not
needed for the size. Computing `R.toZeroSumMeanPayoffInput T` from `(R, T)` in polynomial time
is the machine-model step. -/
def corollary_3_6_size_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (states actions signals entries : ℕ)
      (R : ReachabilityInput 2 states actions signals entries) (T : Finset (Fin states))
      (l u : ℚ),
      R.Valid →
        (R.toZeroSumMeanPayoffInput T).inputSize ![1, 1]
            (decisionNumbers (InputNumber.binary u) (InputNumber.binary ((u - l) / 2))) ≤
          c * (R.inputSize T l u + 1) ^ e

end FMS.Statements

end
