module

public import FMS.Defs.ApproxChain
public import FMS.Defs.MeanPayoff

/-!
# Lemmas 7.10 and 7.11: rounded state and loop elimination

Lemma 7.10 (state elimination) and Lemma 7.11 (loop elimination) of Section 7.3. The rounded
eliminations are `ApproxChain.eliminateState` and `ApproxChain.eliminateLoop` in
`FMS/Defs/ApproxChain.lean`, interpreted in the relational arithmetic
`FloatArithmetic.relational u`.

Conventions shared by both statements:

* **The input chain.** "`M` has states `{1,…,n}`, transition distributions represented by
  `u`-bit ANRs, rewards and durations in `ℚ(u)` that are positive on their support" is
  `M : ApproxChain u S` with `hM : M.Valid` on a finite state type `S`, `n = card S`. `Valid`
  says that every row of coefficients is an ANR (`ANR u S`, closeness index `card S`) and that
  reward and duration are positive wherever the coefficient is nonzero. The chain the values
  refer to is the decoded chain `M.toReal hM`, whose probabilities are the coefficients divided
  by their exact row sum. The paper's `P(i,j)` inside the rounded formulas is the stored
  coefficient `M.coeff i j` ("The probability entries used below are the coefficients of their
  row's ANR", Section 7.3); its hypotheses on `P` (no self-loop, `0 < P(n,n) < 1`)
  are stated on the decoded chain, which has the same support.
* **Edge rates.** "`r(i,j)/d(i,j) ≤ C` on those edges" is required on the edges of the decoded
  chain, for an arbitrary real `C` (Lemma 7.13 applies the lemmas with rate bound `2C`).
* **The rounded result.** `⊕, ⊗, ⊘` round down (Section 7.3). The relational
  semantics returns the set of possible results of the computation, `(…).run`. The paper's
  operations are total functions, so "let `M'` result from …" names a definite chain. The
  statements therefore assert that the set of results is nonempty and make their claim for
  every result. Exponents of `UFloat` are unbounded integers, so the paper's "enough exponent
  range to preserve support" holds by construction.
* **Summation order.** The rounded sums `⊕_{ℓ≠n}` and `⊕_{k≠n}` are taken in the order of an
  exhaustive, duplicate-free enumeration `order` of the states, associated to the right with
  zero as the base (`FloatArithmetic.sum`). The paper fixes no order or association; the
  statements hold for every enumeration.
* **The rounded chain is a chain.** `𝔼^{M'}` presupposes that `M'` is a Markov chain whose rows
  are `u`-bit ANRs ("the provisional edge weights are normalised by a rounded row sum to obtain
  an ANR for the new transition distribution", Section 7.3). Decoding `M'`
  needs `M'.Valid`, which the statements assert (`∃ hM' : M'.Valid`) before comparing values.
* **The polynomial.** "There is a polynomial `δ` such that … `≤ δ(n,C) 2^{-u}`" is
  `∃ c e : ℕ` with the bound `c * (n+1)^e * (C+1)^e / 2^u`, as for the polynomial thresholds of
  `FMS/Statements/Sec7/Stationary.lean`. The hypotheses force `C > 0` (every row has an edge,
  whose reward and duration are positive), and for `n, C ≥ 0` every real polynomial in `n, C`
  is at most such a product while each such product is a polynomial. So the two forms are
  equivalent. The proofs give `δ(n,C) = 64 C n² (4n+3)`, which is
  `ApproxPrecision.eliminationError n C`; it is not part of the published statements.
* **Values.** `𝔼^M_s[MPR]` is `MarkovChain.expectedMPR s` (Equation (1)) on the decoded chain,
  with the discrete measurable structure on the finite state type, as in Section 5.
-/

@[expose] public section

namespace FMS

namespace Statements

/-- **Lemma 7.10** (State elimination).

```tex
There is a polynomial $\delta_1$ such that the following holds for
every working precision $u\ge1000n^2$, where $n$ is the number
of states of the chain $M$ below.

Let $M=(\states,\probm,\rew,\dur)$ have states $\states=\{1,\dots,n\}$, transition distributions
represented by $u$-bit \ANR{}s, rewards and durations in $\+Q(u)$
that are positive on their support, and edge rates
$\rew(i,j)/\dur(i,j)\le C$ on those edges.
Let $M'=(\states\setminus\{n\},\probm',\rew',\dur')$ result from eliminating a
state $n\neq1$ with no self-loop as in Definition 5.8, using $u$-bit
floating-point arithmetic with enough exponent range to preserve
support.
That is, for all $i,j\neq n$, writing
\begin{align*}
    x_{ij}&\eqdef\probm(i,n)\otimes\probm(n,j),\\
    q_{ij}&\eqdef\probm(i,j)\oplus x_{ij},\\
    r^*_{ij}&\eqdef
        (\probm(i,j)\otimes\rew(i,j))\oplus
        (x_{ij}\otimes(\rew(i,n)\oplus\rew(n,j))),\\
    d^*_{ij}&\eqdef
        (\probm(i,j)\otimes\dur(i,j))\oplus
        (x_{ij}\otimes(\dur(i,n)\oplus\dur(n,j))),
\intertext{we have}
    \probm'(i,j) &=
        q_{ij}\oslash\oplus_{\ell\neq n}q_{i\ell},\\
    \rew'(i,j)   &=
        r^*_{ij}\oslash q_{ij},\\
    \dur'(i,j)   &=
        d^*_{ij}\oslash q_{ij}
\end{align*}
for $q_{ij}>0$; otherwise $(i,j)$ is not an edge of $M'$.
Then
\[
\abs{\ExpOf{M}{1}{\MPR} - \ExpOf{M'}{1}{\MPR}}
\le \delta_1(n,C)2^{-u}.
\]
```

Formalisation (see also the module docstring). The state type is an arbitrary finite type `S`
with `n = card S`. The paper's numbering only singles out the start `1` and the eliminated
state `n ≠ 1`; here they are arbitrary states `s ≠ z`. "No self-loop" is
`(M.toReal hM).P z z = 0` (equivalently, the stored coefficient `M.coeff z z` is zero). `M'`
ranges over `(M.eliminateState (FloatArithmetic.relational u) z order).run`, on the subtype
`{i // i ≠ z}`; `ApproxChain.eliminateState` computes exactly the displayed `x, q, r*, d*` and
`P', r', d'`, with the row sum `⊕_{ℓ≠z} q_{iℓ}` in the order of `order`. When `q_{ij} = 0`,
`P'(i,j) = 0 ⊘ ⊕_ℓ q_{iℓ}` is zero, so `(i,j)` is not an edge of `M'`, and `eliminateState` sets
both labels to zero. The start state of `M'` is `⟨s, hs⟩`. The conclusion asserts that a
rounded result exists, and that every rounded result is a valid working chain whose value from
the start differs from that of `M` by at most `c * (n+1)^e * (C+1)^e / 2^u`, for constants
`c, e` fixed before the chain.

The printed proof also establishes the concrete bound `64*C*n^2*(4*n+3)*2^(-u)`, entrywise
`(u,2n+2)`- and `(u,8n²)`-closeness of the provisional weights, transitions and labels,
equality of supports, and the intermediate bounds on `η = ξ = Γ_u(8n²)`. These are steps of
the proof, not part of the published statement, and are not included. -/
def lemma_7_10_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (u : ℕ) (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (s z : S) (hs : s ≠ z)
      (order : List S),
      1000 * Fintype.card S ^ 2 ≤ u →
      (∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C) →
      (M.toReal hM).P z z = 0 →
      (∀ i, i ∈ order) → order.Nodup →
        (M.eliminateState (FloatArithmetic.relational u) z order).run.Nonempty ∧
        ∀ M' ∈ (M.eliminateState (FloatArithmetic.relational u) z order).run,
          ∃ hM' : M'.Valid,
            |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR ⟨s, hs⟩| ≤
              (c : ℝ) * ((Fintype.card S : ℝ) + 1) ^ e * (C + 1) ^ e / 2 ^ u

/-- **Lemma 7.11** (Loop elimination).

```tex
There is a polynomial $\delta_2$ such that the following holds for
every working precision $u\ge1000n^2$, where $n$ is the number
of states of the chain $M$ below.

Let $M=(\states,\probm,\rew,\dur)$ have states $\states=\{1,\dots,n\}$, transition distributions
represented by $u$-bit \ANR{}s, rewards and durations in $\+Q(u)$
that are positive on their support, and edge rates
$\rew(i,j)/\dur(i,j)\le C$ on those edges.
Let $M'=(\states,\probm',\rew',\dur')$ result from eliminating a
loop in state $n$ as in Definition 5.11, using $u$-bit
floating-point arithmetic with enough exponent range to preserve
support (so $q_n>0$).
That is,
$\probm'(n,n)=0$;
and for all $i\neq n$ and all $j$ let
    $\probm'(i,j) = \probm(i,j)$,
    $\rew'(i,j) = \rew(i,j)$,
    $\dur'(i,j) = \dur(i,j)$
and
writing
\[
q_n\eqdef \oplus_{k\neq n}\probm(n,k),
\]
for all $j\neq n$ with $\probm(n,j)>0$,
\begin{align*}
    \probm'(n,j) &= \probm(n,j)\oslash q_n\\
    \rew'(n,j)   &= \rew(n,j)\oplus
        ((\probm(n,n)\otimes\rew(n,n))\oslash q_n)\\
    \dur'(n,j)   &= \dur(n,j)\oplus
        ((\probm(n,n)\otimes\dur(n,n))\oslash q_n).
\end{align*}
Then for every state $s$,
\[
\abs{\ExpOf{M}{s}{\MPR} - \ExpOf{M'}{s}{\MPR}}
\le \delta_2(n,C)2^{-u}.
\]
```

Formalisation (see also the module docstring). The state type is an arbitrary finite type `S`
with `n = card S`, and the loop is at an arbitrary state `z`. "Eliminating a loop in state `n`
as in Definition 5.11" carries that definition's hypothesis `0 < P(n,n) < 1`, stated on the
decoded chain. `q_z > 0` then follows: some coefficient `M.coeff z j` with `j ≠ z` is positive,
and rounding down a positive value gives a positive value. `M'` ranges over
`(M.eliminateLoop (FloatArithmetic.relational u) z order).run`; `ApproxChain.eliminateLoop`
keeps the rows `i ≠ z`, sets `P'(z,z) = 0`, computes `q_z` in the order of `order`, and computes
the displayed `P'(z,j), r'(z,j), d'(z,j)`. For `j ≠ z` with `P(z,j) = 0` the paper leaves
`P'(z,j), r'(z,j), d'(z,j)` unspecified; `eliminateLoop` sets all three to zero. The rounded
quotient `0 ⊘ q_z` would also be zero, so `(z,j)` is not an edge of `M'` in either reading, and
labels off the edges do not affect the values. The labels `r'(z,z), d'(z,z)` are also zero.
The conclusion asserts that a rounded result exists, and that every rounded result is a valid
working chain whose value from every state `s` differs from that of `M` by at most
`c * (n+1)^e * (C+1)^e / 2^u`, for constants `c, e` fixed before the chain.

The printed proof also establishes the concrete bound `64*C*n^2*(4*n+3)*2^(-u)`, entrywise
`(u,6n+2)`-closeness of transitions and `(u,3n+3)`-closeness of labels on the support,
equality of supports, and the intermediate bounds on `η = ξ = Γ_u(8n²)`. These are steps of
the proof, not part of the published statement, and are not included. -/
def lemma_7_11_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (u : ℕ) (M : ApproxChain u S) (hM : M.Valid) (C : ℝ) (z : S) (order : List S),
      1000 * Fintype.card S ^ 2 ≤ u →
      (∀ i j, 0 < (M.toReal hM).P i j → (M.toReal hM).r i j / (M.toReal hM).d i j ≤ C) →
      0 < (M.toReal hM).P z z → (M.toReal hM).P z z < 1 →
      (∀ i, i ∈ order) → order.Nodup →
        (M.eliminateLoop (FloatArithmetic.relational u) z order).run.Nonempty ∧
        ∀ M' ∈ (M.eliminateLoop (FloatArithmetic.relational u) z order).run,
          ∃ hM' : M'.Valid, ∀ s : S,
            |(M.toReal hM).expectedMPR s - (M'.toReal hM').expectedMPR s| ≤
              (c : ℝ) * ((Fintype.card S : ℝ) + 1) ^ e * (C + 1) ^ e / 2 ^ u

end Statements

end FMS

end
