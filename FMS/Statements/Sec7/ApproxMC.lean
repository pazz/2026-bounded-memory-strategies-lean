module

public import FMS.Defs.ApproxInduced
public import FMS.Defs.MeanPayoff
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemmas 7.12, 7.13 and 7.14: working-precision lift, approximate chain values and induced-chain input

Lemma 7.12 (working-precision ANR lift), Lemma 7.13 (approximate mean payoff) and Lemma 7.14
(induced-chain input) of Section 7.3. The constructions are those of
`FMS/Defs/ApproxChain.lean`, `FMS/Defs/ApproxValue.lean` and `FMS/Defs/ApproxInduced.lean`,
interpreted in the relational arithmetic `FloatArithmetic.relational`.

Conventions shared by the three statements, following the statements of Lemmas 7.10 and 7.11
(`FMS/Statements/Sec7/ApproxElim.lean`):

* **The constructions.** Each lemma says that "one can construct" (7.12, 7.14) or that
  "there is an algorithm" (7.13). The published statements name no algorithm. Since
  complexity claims are formalised as correctness plus explicit bounds, the algorithm is
  fixed by a definition, namely the construction of the printed proof:
  `FloatArithmetic.liftRow` (7.12), `ApproxInput.Approximates` (7.13), and
  `InducedApprox.Builds` at the precisions `InducedApprox.outputPrecision` and
  `InducedApprox.intervalPrecision` and the tree bound `InducedApprox.treeBound` (7.14), as
  in `ApproxSearch.UpperPayoff`. The statements make their claims about this construction.
* **Relational results.** `⊕, ⊗, ⊘` round down; the upper sums of Lemmas 7.12 and 7.14 and
  the upper interval endpoints of Lemma 7.14 round up (Section 7.3 and the proofs of Lemmas 7.12
  and 7.14). The relational semantics returns the set of possible
  results, `(…).run`, or a relation between input and output. Each statement asserts that a
  result exists and makes its claim for every result. Exponents of `UFloat` are unbounded
  integers, so the paper's "sufficiently large exponent range" holds by construction.
* **Summation order.** Rounded sums follow an exhaustive, duplicate-free enumeration `order`,
  associated to the right with zero as the base. The paper fixes no order; the statements hold
  for every enumeration.
* **Polynomial bounds.** "Polynomial in `x, y`" is `∃ c e : ℕ` with the bound
  `c * (x + y + 1) ^ e`, as for the thresholds in `FMS/Statements/Sec7/Stationary.lean`.
  For natural-number quantities this is equivalent to a polynomial bound. The constants are
  quantified before everything else, and after `k` where the number of players is fixed
  (Lemma 7.14; Section 3: "Throughout, we assume that the number `k` of players
  is fixed").
* **Polynomial time.** Mathlib has no machine model. "In polynomial
  time" is formalised as correctness of the fixed construction together with explicit
  polynomial bounds on the precisions at which its rounded gates work, on the size of the
  arithmetic trees it evaluates (Lemma 7.14) and on the size of its output. The step from
  these bounds to a polynomial-time implementation of the relational operations at those
  precisions, on succinct inputs with binary exponents, is the documented machine-model
  consequence, as for Theorem 3.2 (`theorem_3_2_nash_stmt`, `FMS/Statements/Main.lean`); it is
  not a hypothesis. Gate counts and the binary lengths of intermediate exponents
  (Section 7.3) are proof content of that step and are not stated; the
  relational semantics does not expose them.
* **Values.** `𝔼^M_s[MPR]` is `MarkovChain.expectedMPR s` on the decoded chain
  (`ApproxInput.toReal`, with unit durations) or the induced chain, with the discrete
  measurable structure on the finite state type, as in Section 5. The value of a finite-memory
  profile is `Game.payoff` (see `FMS/Defs/Induced.lean`).
-/

@[expose] public section

namespace FMS

namespace Statements

open FMS.FOR.ExFOR

/-- **Lemma 7.12** (Working-precision ANR lift).

```tex
Let $(p_j)_{j=1}^m$ be given by a $u$-bit ANR
$(a_j)_{j=1}^m$, and let $U\ge u$.
In polynomial time in the input and $U$, one can construct a
$U$-bit ANR $(b_j)_{j=1}^m$ such that its normalised distribution
$p^0_j=b_j/\sum_\ell b_\ell$ has the same support as $p$ and
\[
 \rdist(p_j,p^0_j)\le\Gamma_U(m).
\]
The binary lengths of the resulting exponents are polynomial in
the input length and $U$.
```

Formalisation (see also the module docstring).

* The index set is a finite type `X` with `m = card X`; the input is `a : ANR u X` and
  `p = a.toDistr`. (`ANR u X` already forces `2 ≤ u`.)
* The construction is `FloatArithmetic.liftRow` in the relational arithmetic at precision
  `U`, the construction of the printed proof: each
  coefficient is embedded exactly, the embedded coefficients are summed with upward rounding
  in the order `order`, and each is divided by that sum with downward rounding. A result `w`
  of this computation is the coefficient vector of `b` exactly when `a.LiftedTo order b`.
* "One can construct a `U`-bit ANR `(b_j)`" is: the set of results is nonempty, and every
  result `w` is the coefficient vector of some `b : ANR U X` (positive coefficient sum that is
  `(U,m)`-close to one). Its normalised distribution `p⁰` is `b.toDistr`.
* "Same support": `0 < p_j ↔ 0 < p⁰_j` for every `j`. The relative distance is `rdist`
  (valued in `ℝ≥0∞`) and `Γ_U(m)` is `gamma U m`.
* "The input" is the row encoded as in `EncodedDistr.bitSize`:
  `L = 1 + u + ∑_j payloadBits(a_j)` (unary precision; `2 + u + ` the binary length of the
  exponent per positive coefficient, `1` per zero). "The binary length of an exponent" is
  `UFloat.HasExponentBits` (magnitude bits; zero has no exponent), and the bound is
  `c * (L + U + 1) ^ e`.
* "In polynomial time in the input and `U`": Mathlib has no machine model. The construction
  works on `U`-bit mantissas, and its output exponents are bounded as stated; the step to a
  polynomial-time implementation is the documented machine-model consequence, not a
  hypothesis, and gate counts and intermediate exponents are not stated (module docstring).

The printed proof also gives the bounds
`S ≤ S₊ ≤ (1+g)^{m-1} S` on the upper sum, `p_j/(1+g)^m ≤ b_j ≤ p_j` on the coefficients and
the corresponding bounds on their sum, for `g = Γ_U(1)`; the formalised proof also gives the
explicit exponent bound `ApproxPrecision.exponentBits L U (3*m)`. The first three are steps of
the proof; the last is stronger than "polynomial". They are not included. -/
def lemma_7_12_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (u U : ℕ) (a : ANR u X) (order : List X),
      u ≤ U → (∀ j, j ∈ order) → order.Nodup →
        let L := 1 + u + ∑ j, (a.coeff j).payloadBits
        ((FloatArithmetic.relational U).liftRow order a.coeff).run.Nonempty ∧
        ∀ w ∈ ((FloatArithmetic.relational U).liftRow order a.coeff).run,
          ∃ b : ANR U X, b.coeff = w ∧
            (∀ j, 0 < a.toDistr j ↔ 0 < b.toDistr j) ∧
            (∀ j, rdist (a.toDistr j) (b.toDistr j) ≤
              ENNReal.ofReal (gamma U (Fintype.card X))) ∧
            ∀ j, (b.coeff j).HasExponentBits (c * (L + U + 1) ^ e)

/-- **Lemma 7.13** (Approximate mean payoff).

```tex
There is a polynomial time algorithm for the following problem.
Given a Markov chain $M$ with $n$ states whose transition distributions are
represented by $u$-bit \ANR{}s, binary-encoded rewards, and initial durations
equal to $1$, and an error $\eps\in (0,1)$ in binary,
output a value in $[v,v+\eps)$,
where $v=\ExpOf{M}{1}{\MPR}$
is the expected mean-payoff value from the initial state of $M$.
```

Formalisation (see also the module docstring).

* The input chain is `I : ApproxInput u S` on a finite state type `S`, `n = card S`: every
  row is a `u`-bit ANR (`ANR u S`), rewards are rationals, written in ordinary binary
  (`InputNumber.binary`), and the decoded chain `I.toReal` has duration `1` on every pair.
  The initial state is an arbitrary `s : S` (the paper's state `1`). The error is `ε : ℚ`
  with `0 < ε < 1`, encoded as `InputNumber.binary ε`.
* The algorithm is `I.Approximates s order complete ε`, the algorithm of the printed proof:
  lift each row with `FloatArithmetic.liftRow`
  (Lemma 7.12), shift the rewards by `R + 1` for `R` the largest absolute reward
  (`ApproxInput.maxReward`) and round them, run the elimination schedule
  `ApproxChain.procedureWithOrder` with the rounded loop and state eliminations of
  Lemmas 7.10 and 7.11 and the rounded terminal formula, and coarsen the result to a signed
  dyadic `y : ApproxDyadic` (`ApproxDyadic.coarsen`). All rounded gates work at the precision
  `U = ApproxPrecision.working u n (2R+1) ε`. The paper processes the states in decreasing
  order `n, …, 1`, which is `order = (List.finRange n).reverse` with start `0`
  (`ApproxChain.numberedValue`); the statement holds for every enumeration.
* "Output a value in `[v, v+ε)`": some output exists, and every output `y` satisfies
  `v ≤ y.value < v + ε` with `v = (I.toReal).expectedMPR s`.
* "Polynomial time": with `L = I.bitSize + bitSize(ε)` (unary precision and state count,
  coefficients with binary exponents, binary rewards and `ε`), both the working precision `U`
  and the bit size of every output are at most `c * (L + 1) ^ e`. Mathlib has no machine
  model; the step from these bounds to a polynomial-time implementation is the documented
  machine-model consequence, not a hypothesis, and gate counts and intermediate exponents
  are not stated (module docstring).

The intermediate bounds of the printed proof (initial lift and rounding errors, rate growth `< 2C`, terminal closeness
`4n+1`, the total error `E_U < ε/4` and the coarsening window), the gate count
`ApproxPrecision.chainGates n`, exponent widths `ApproxPrecision.exponentBits L U (chainGates n)`
and the output bound `ApproxPrecision.outputBits L ε` are not part of the statement. The first
group are proof steps. Gate counts and intermediate exponent widths are not stated in the
published lemma and are not
expressible in the relational semantics; the explicit output bound is stronger than
"polynomial". They are not included. -/
def lemma_7_13_stmt : Prop :=
  ∃ c e : ℕ,
    ∀ (S : Type) [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (u : ℕ) (I : ApproxInput u S) (s : S) (order : List S) (complete : ∀ i, i ∈ order)
      (ε : ℚ),
      order.Nodup → 0 < ε → ε < 1 →
        let L := I.bitSize + (InputNumber.binary ε).bitSize
        ApproxPrecision.working u (Fintype.card S)
            (2 * ApproxInput.maxReward I.reward order + 1) ε ≤ c * (L + 1) ^ e ∧
          (∃ y : ApproxDyadic, I.Approximates s order complete ε y) ∧
          ∀ y : ApproxDyadic, I.Approximates s order complete ε y →
            I.toReal.expectedMPR s ≤ (y.value : ℝ) ∧
              (y.value : ℝ) < I.toReal.expectedMPR s + ε ∧
              y.bitSize ≤ c * (L + 1) ^ e

/-- **Lemma 7.14** (Induced-chain input).

```tex
Fix a strategy profile whose action and memory-update
distributions are given by ANRs, possibly of different
precisions, in a game whose transition distributions are
given by ANRs as in Section 2. For any binary rational $\tau\in(0,1)$,
one can in time polynomial in the input length and
$\log(1/\tau)$ construct a Markov chain satisfying the
input representation of Lemma 7.13, with the same
states and transition support as the exactly induced chain
and a value within $\tau$ of its value.
```

Formalisation (see also the module docstring).

* **The game.** `G : GameInput k states actions signals rewards entries` with `G.Valid`
  (normalised `G.precision`-bit mantissas, positive row sums, no duplicate entries or reward
  values) and
  `G.HasANR` (every row sum is `(G.precision, |outcomes|)`-close to one, on the full outcome
  alphabet `rewards^k * signals^k * states`, missing entries being zero): together, the
  transition rows are ANRs as in Section 2. The
  semantic game is any `game` with `G.Represents game`. Rewards are ordinary binary rationals
  (`InputNumber.binary`), as in the paper's input convention ("The inputs `ε`, `θ` and rewards
  are given in binary", Section 3) and as in the statements of Lemmas 7.5 and 7.6.
* **The profile.** `σ` with one `EncodedStrategy (σ i)` per player: every action and
  memory-update row carries its own precision and an ANR at that precision that decodes to
  the distribution of `σ`. The rewards of the chain are those of a player `j` (the induced
  chain `game.inducedChain σ j` carries one player's rewards).
* **The construction.** `I : ApproxInput U (game.InducedState σ)` with
  `InducedApprox.Builds G enc j τ B V I`, the construction of the printed proof:
  expanded positive arithmetic trees for each edge
  probability and shifted conditional reward, evaluated with outward rounding at the interval
  precision `V`, coefficients formed with an upward row sum and downward division at the
  output precision `U`, rewards floored to a dyadic grid. The parameters are
  `N = card (game.InducedState σ)`, `B = treeBound entries actions (card ∘ Mem)`,
  `C = 2 * maxReward G + 1`, `U = outputPrecision N C τ` and `V = intervalPrecision N B U C τ`,
  as in `ApproxSearch.UpperPayoff`. `Builds` also checks the precision constraints and that
  every expanded tree has size at most `B`.
* "A Markov chain satisfying the input representation of Lemma 7.13, with the same
  states" is the type `ApproxInput U (game.InducedState σ)` (Lemma 7.13). "The same transition
  support" is `0 < P(x,y) ↔ 0 < P'(x,y)` against `game.inducedChain σ j`.
* "A value within `τ` of its value": the values from the initial induced state
  `game.initState σ` differ by less than `τ`; the exact value is `game.payoff σ j`. "Within"
  is read strictly, as the paper invokes the lemma (`|w - w_τ| < τ`,
  Section 7.4) and as the printed proof gives it.
* "Polynomial in the input length and `log(1/τ)`": the input is the game (`G.gameSize`) and
  the encoded profile (`∑ i, (enc i).bitSize`), and `log(1/τ)` is `⌈log₂(1/τ)⌉₊`, as for
  `log(1/ε)` in the statement of Lemma 7.6. The tree bound `B`, the interval precision `V` and the
  bit size of every output (which contains `U`) are at most `c * (L + 1) ^ e`, with `c, e`
  depending only on `k`. A binary rational `τ` close to `1` can have a long encoding while
  `⌈log₂(1/τ)⌉₊` stays small; the constructions depend on `τ` only through its value, so the
  bounds hold, and reading `τ` is part of the machine-model step. Mathlib has no machine
  model; the step from these bounds to a polynomial-time implementation is the documented
  machine-model consequence, not a hypothesis, and gate counts and intermediate exponents
  are not stated (module docstring).

The premise `G.HasANR` is included because the published statement assumes it, although the
printed proof normalises each row by its exact sum and does not use it. The interval and
coefficient bounds of the printed proof, the transition and reward contributions
`4NCΓ_U(2) < τ/2` and `τ/2`, the bound `N ≤ L^{2k+1}`, the gate budget `10*N^2*(B+N+1)`,
exponent widths `exponentBits L V J` and an explicit output size are not included: they are
proof steps, or not expressible in the relational semantics, or stronger than "polynomial". -/
def lemma_7_14_stmt : Prop :=
  ∀ k : ℕ, ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (σ : FMProfile k (Fin actions) (Fin signals)) (enc : ∀ i, EncodedStrategy (σ i))
      (j : Fin k) (τ : ℚ),
      G.Valid → G.HasANR → G.Represents game →
      (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      0 < τ → τ < 1 →
        let N := Fintype.card (game.InducedState σ)
        let B := InducedApprox.treeBound entries actions (fun i => Fintype.card (σ i).Mem)
        let C := 2 * InducedApprox.maxReward G + 1
        let U := InducedApprox.outputPrecision N C τ
        let V := InducedApprox.intervalPrecision N B U C τ
        let L := G.gameSize + ∑ i, (enc i).bitSize + ⌈Real.logb 2 (τ : ℝ)⁻¹⌉₊
        B ≤ c * (L + 1) ^ e ∧ V ≤ c * (L + 1) ^ e ∧
          (∃ I : ApproxInput U (game.InducedState σ),
            InducedApprox.Builds (game := game) G enc j τ B V I) ∧
          ∀ I : ApproxInput U (game.InducedState σ),
            InducedApprox.Builds (game := game) G enc j τ B V I →
              (∀ x y, 0 < (game.inducedChain σ j).P x y ↔ 0 < I.toReal.P x y) ∧
              |I.toReal.expectedMPR (game.initState σ) - game.payoff σ j| < τ ∧
              I.bitSize ≤ c * (L + 1) ^ e

end Statements

end FMS

end
