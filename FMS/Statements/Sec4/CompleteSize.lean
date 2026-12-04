module

public import FMS.Defs.ExFOR
public import FMS.Defs.ReachabilityInput
public import FMS.Defs.IrredundantInput
public import FMS.Statements.Sec4.Irredundant

/-!
# Corollary 3.6 and Theorem 3.5: instance sizes and encoded inputs

Sources in the paper: Corollary 3.6 (Section 3) and its proof (end of Section 4.2);
Theorem 3.5 (Section 3) and its proof (Section 4.2); the reduction game `G_φ` and its input
convention (Section 4.2).

This file completes the two halves that `FMS/Statements/Sec4/Complete.lean` leaves unstated
(its section "Not stated"), using the encodings of `FMS/Defs/ReachabilityInput.lean` and
`FMS/Defs/IrredundantInput.lean`:

* **Membership, instance size** (`corollary_3_6_size_stmt`): the input length
  `L` of the search in `corollary_3_6_stmt`, for the encoded
  translation `R.toZeroSumMeanPayoffInput T` of a reachability input `R`, is polynomial in the
  length of the reachability input `(R, T, l, u)`. Composed with that statement and the
  definitional lemmas `toZeroSumMeanPayoffInput_valid`, `_hasANR`, `_represents`,
  `_reward_binary`, the guess and certificate budgets of the membership search are polynomial
  in the reachability input length.
* **Hardness, "the games `G_φ` meet the input convention of Section 3"**: the encoded reduction
  `(φ, k) ↦ (irInput φ k, irTargetFin n m k, irLower m, irUpper m)` has polynomial size
  (`theorem_3_5_encoded_size_stmt`) and is correct on encoded inputs
  (`theorem_3_5_encoded_stmt`).

## Reading choices

* **Complexity as bounds.** "Polynomial size" is an explicit bound
  `c * (x + 1)^e` with absolute constants `c e`. Polynomial-time *computability* of the
  translation and of the reduction is the machine-model step: documented, not claimed.
* **One fixed numbering.** `irInput φ k` numbers the states and signals of `G_φ` by
  `Fintype.equivFin` (`irStateEquiv`, `irSigEquiv`), which is noncomputable. The size and
  correctness statements below are about this one fixed numbering. The size depends only on the
  cardinalities of the alphabets and on the number of table entries, so any other numbering
  gives the same `inputSize`; producing some numbering in polynomial time is part of the
  machine-model step.
* **Precision `u = 2`.** The paper's reduction takes an arbitrary precision `u` and
  coefficients `(u,1)`-close to `1/r` (Section 4.2). The formal
  reduction is at precision `2` only (`irInput` has `precision = 2`, with the power-of-two
  coefficients `uniformCoeff r`, `IrredundantInput.lean`). This suffices for hardness, since
  the precision is part of the input (`ReachabilityInput.precision`, charged in unary by
  `gameSize`), so hardness at precision `2` is hardness of the problem.
* **Charging conventions.** `ReachabilityInput.inputSize T l u` charges the game table
  (`gameSize`: alphabet sizes and the precision in unary, indices in binary, every coefficient
  by `ANRCoeff.bitSize`), the target as a list of state indices (`targetSize T =
  1 + |T|·(1 + size states)`), and the thresholds by `InputNumber.bitSize (.binary ·)`
  (numerator and denominator in binary), as `GameInput.inputSize` charges its decision numbers.
  The number of players `k = 2` is fixed and is charged only through the per-entry action and
  signal vectors, as in `GameInput.gameSize`.
* **Size of an IRREDUNDANT instance.** The DNF `φ : DNF n m` is a table `Fin n → Fin m →
  Option Bool` and `k ≤ n`, so the instance size is measured by `n + m` (any reasonable
  encoding has length polynomially related to `n·m`, hence polynomially bounded in `n + m`, and
  the bound below is polynomial in `n + m`). The paper's preprocessing (normalising terms,
  deciding trivial instances, `k ↦ min(k, n)`) is outside these statements, as in the
  Theorem 3.5 statements of `FMS/Statements/Sec4/Irredundant.lean`: they assume `n, m ≥ 1` (`NeZero`) and `k ≤ n`.
* **The encoded game is existential** in `theorem_3_5_encoded_stmt`: it asserts a
  game `G` on the numbered alphabets that `irInput φ k` represents (a valid input determines
  the represented game: `Represents` fixes `s₀`, `sig₀` and every transition probability). So
  the statement ties the small encoding to the game whose value is decided, without exposing
  the relabelled game `irGameFin` in the statement.
* Relabelling invariance of the values (transfer from `irGame` to the numbered game) has no TeX
  counterpart and is not stated; it is a proof helper.
-/

@[expose] public section

namespace FMS.Statements

open FMS.FOR.ExFOR
open FMS.Statements.IrredundantLB (DNF Positive IsAcyclicExceptAbsorbing IRState IRSig)
open FMS.IrredundantInput (irInput irTargetFin irLower irUpper)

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

/-- **Theorem 3.5**, "The reduction is polynomial-time, since `G_φ` has polynomial size and
`θ_l` and `θ_u` have binary encodings of `O(m+log m)` bits", on encoded inputs.

Published statement of Theorem 3.5:

```tex
The following two promise decision problems are $\NP^{\NP}$-hard. Given
$0\le\theta_l<\theta_u\le 1$ in binary encoding and a two-player zero-sum
partial-information reachability game $G$ whose transition graph is
acyclic except for self-loops at absorbing states:
\begin{enumerate}
\item deciding whether the unrestricted game value is at least $\theta_u$,
given that this value is not in $(\theta_l,\theta_u)$;
\item deciding whether the lower value with respect to randomised
memoryless strategies ($\BSB{\vec{1}}$) is at least $\theta_u$,
given that this lower value is not in $(\theta_l,\theta_u)$.
\end{enumerate}
Consequently, approximating either value within a binary-encoded error
is $\NP^{\NP}$-hard.
```

Proof steps formalised here, from Section 4.2:

```tex
The construction has polynomial
size because $b\leq k\leq n$.
All its randomised transitions are uniform distributions, over
$\{1,\ldots,m\}$ at the start and over $2m$ successors at $g$. A uniform
distribution over $r$ outcomes has an exact $u$-bit \ANR, given by $r$ equal
coefficients $c\in\+Q(u)$ that are $(u,1)$-close to $1/r$
(Proposition 7.7(1)). Normalisation gives exactly $1/r$, and
$rc$ is $(u,1)$-close to $1$. Hence $G_\phi$ meets the input convention of
Section 3.
```

From the proof of Theorem 3.5:

```tex
The reduction is polynomial-time, since $G_\phi$ has
polynomial size and $\theta_l$ and $\theta_u$ have binary encodings of
$O(m+\log m)$ bits.
```

From the proof of Corollary 3.6:

```tex
Hardness is Theorem 3.5, since the games $G_\phi$ meet the
input convention of Section 3.
```

Formalisation. For an IRREDUNDANT instance `(φ, k)` after preprocessing (`φ : DNF n m`,
`n, m ≥ 1`, `k ≤ n`), the length of the encoded instance of Theorem 3.5, namely the encoded
game `irInput φ k` (precision `2`, exact uniform ANRs, one fixed numbering of the alphabets),
the target `irTargetFin n m k = {⊤}` and the binary thresholds `l = irLower m = p - η`,
`u = irUpper m = p`, is at most `c * (n + m + 1)^e` for absolute constants `c e`. This
includes the `O(m + log m)` bits of `l` and `u`. See the module docstring for the reading
choices (fixed numbering, precision `2`, charging conventions, instance size `n + m`).
Polynomial-time computability of the map is the machine-model step. -/
def theorem_3_5_encoded_size_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
      (irInput φ k).inputSize (irTargetFin n m k) (irLower m) (irUpper m) ≤
        c * (n + m + 1) ^ e

/-- **Theorem 3.5 (2)** on encoded inputs: correctness of the encoded reduction.

Published statement of Theorem 3.5:

```tex
The following two promise decision problems are $\NP^{\NP}$-hard. Given
$0\le\theta_l<\theta_u\le 1$ in binary encoding and a two-player zero-sum
partial-information reachability game $G$ whose transition graph is
acyclic except for self-loops at absorbing states:
\begin{enumerate}
\item deciding whether the unrestricted game value is at least $\theta_u$,
given that this value is not in $(\theta_l,\theta_u)$;
\item deciding whether the lower value with respect to randomised
memoryless strategies ($\BSB{\vec{1}}$) is at least $\theta_u$,
given that this lower value is not in $(\theta_l,\theta_u)$.
\end{enumerate}
Consequently, approximating either value within a binary-encoded error
is $\NP^{\NP}$-hard.
```

Proof steps formalised here, from Section 4.2:

```tex
A uniform
distribution over $r$ outcomes has an exact $u$-bit \ANR, [...]
Hence $G_\phi$ meets the input convention of
Section 3.
```

From the proof of Theorem 3.5:

```tex
Set $\theta_l=p-\eta$ and $\theta_u=p$. Both values in the theorem satisfy their
respective promises: they equal $\theta_u$ on positive instances and are at most
$\theta_l$ on negative instances. Deciding either question therefore decides
\textsc{Irredundant}.
```

From the proof of Corollary 3.6:

```tex
Hardness is Theorem 3.5, since the games $G_\phi$ meet the
input convention of Section 3.
```

Formalisation. This is `theorem_3_5_2_stmt` (with
`theorem_3_5_thresholds_stmt` and `theorem_3_5_acyclic_stmt`) restated
for the encoded image `(irInput φ k, irTargetFin n m k, irLower m, irUpper m)` of `(φ, k)`,
whose size is bounded by `theorem_3_5_encoded_size_stmt`. For every IRREDUNDANT
instance `(φ, k)` after preprocessing (`φ : DNF n m`, `n, m ≥ 1`, `k ≤ n`) there is a
reachability game `G` on the numbered alphabets such that:

* `irInput φ k` meets the input convention and encodes `G`: `Valid`, `HasANR` and
  `Represents G` (a valid input determines the represented game, so `G` is the game of the
  encoded instance, `G_φ` on the fixed numbering);
* the binary thresholds satisfy `0 ≤ l < u ≤ 1` (in `ℚ`);
* `G` is acyclic except for self-loops at absorbing states and absorbed within some finite
  horizon (so the `∀ N` clause is not vacuous);
* for every horizon `N` with `G.IsAbsorbedWithin N`, the lower value `V` of `G` for the target
  `irTargetFin n m k` with both players restricted to `HistoryStrategy.memoryless` (Theorem
  3.5(2), as in `theorem_3_5_2_stmt`) satisfies the promise
  `¬ (l < V < u)`, and `u ≤ V` iff `(φ, k)` is positive.

The numbering of the alphabets is the one fixed (noncomputable) numbering of `irInput`; the
precision is `2` (module docstring, "Reading choices"). Item 1 of Theorem 3.5 (unrestricted
value) is not restated on encoded inputs: the corollary concerns item 2. -/
def theorem_3_5_encoded_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∃ G : ReachabilityGame 2 (Fin (Fintype.card (IRState n m k))) (Fin 2)
        (Fin (Fintype.card (IRSig n m))),
      (irInput φ k).Valid ∧ (irInput φ k).HasANR ∧ (irInput φ k).Represents G ∧
      0 ≤ irLower m ∧ irLower m < irUpper m ∧ irUpper m ≤ 1 ∧
      IsAcyclicExceptAbsorbing G ∧ (∃ N : ℕ, G.IsAbsorbedWithin N) ∧
      ∀ N : ℕ, G.IsAbsorbedWithin N →
        let V := G.lowerValue (irTargetFin n m k) N
          HistoryStrategy.memoryless HistoryStrategy.memoryless
        ¬ (((irLower m : ℚ) : ℝ) < V ∧ V < ((irUpper m : ℚ) : ℝ)) ∧
          (((irUpper m : ℚ) : ℝ) ≤ V ↔ Positive φ k)

end FMS.Statements

end
