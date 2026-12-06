module

public import FMS.Defs.LowerBoundPadding
public import FMS.Defs.SimpleIrredundantInput
public import FMS.Statements.Sec4.CompleteSize
public import FMS.Statements.Sec4.Complete
public import FMS.Hypotheses

@[expose] public section

namespace FMS.Statements

open LowerBoundPadding SimpleIrredundant IrredundantLB IrredundantInput
open FOR.ExFOR

/-- **Theorem 3.5**.

```tex
The following two promise decision problems are $\NP^{\NP}$-hard. Given
$0\le\theta_l<\theta_u\le 1$ in binary encoding and a simple two-player game $G$:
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

The reduction takes a DNF with positive term and variable counts and a budget at most
the term count. It pads the variable count and uses the target `top` with opposite
objectives. The promise gap gives a decision rule: an approximation with error
`(u - l) / 4` distinguishes the cases by comparison with `(l + u) / 2`.
Unrestricted minimax is explicit, as in the original formalisation. -/
def theorem_3_5_simple_stmt : Prop :=
  ∀ (_ : Hypotheses.BehaviouralMinimax)
    (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    let m' := dyadicSize m
    let G := game (padVariables φ) k
    let T := target n m' k
    let l := irLower m'
    let u := irUpper m'
    let M := HistoryStrategy.memoryless (A := Bool) (Sig := IRSig n m')
    0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ G.IsSimpleArena ∧
    (G.toZeroSumMeanPayoff T).IsSimpleArena ∧ (G.toZeroSumMeanPayoff T).IsZeroSum ∧
    (∃ N, G.IsAbsorbedWithin N) ∧
    ∀ N, G.IsAbsorbedWithin N →
      G.lowerValue T N Set.univ Set.univ = G.upperValue T N Set.univ Set.univ ∧
      ∀ C ∈ ({Set.univ, M} : Set (Set (HistoryStrategy Bool (IRSig n m')))),
        let V := G.lowerValue T N C C
        (Positive φ k → V = (u : ℝ)) ∧ (¬ Positive φ k → V ≤ (l : ℝ)) ∧
        ∀ x : ℝ, |x - V| ≤ ((u : ℝ) - l) / 4 →
          (Positive φ k → ((l : ℝ) + u) / 2 ≤ x) ∧
          (¬ Positive φ k → x < ((l : ℝ) + u) / 2)

/-- **Section 4.2**, probability after reaching the auxiliary states.

```tex
Since $r$ is independent of $\beta$ and does not affect signals or the
other state components before $g$, under every strategy profile the
probability of reaching $\top$ via $g$ is $p$ times the probability of
reaching $g$.
```

Visiting `g 0` is the event of visiting an auxiliary state and subsequently
reaching the target, by the deterministic transition at `g 0`. This product
identity also covers profiles that reach the auxiliary states with probability zero. -/
def simple_irredundant_after_g_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m)
    (σ : HistoryProfile 2 Bool (IRSig n m)) (N : ℕ),
    (game φ k).reachProb {.g 0} N σ =
      (1 / (2 * m) : ℝ) * (game φ k).reachProb (auxiliary n m k) N σ


/-- **Theorem 3.5**, encoded hardness for items 1 and 2.

```tex
The construction has polynomial
size because $b\leq k\leq n$ and storing $r$ multiplies the number of states
by at most $2m$. The game is turn-based, and its only random
move is the initial uniform choice among $2m^2$ states. This number is a
power of two, so $G_\phi$ is simple and meets the input convention of
Section 3.
```

The table bound charges the binary thresholds after padding. The represented game has a
simple zero-sum mean-payoff translation. Its memoryless lower value and, assuming
behavioural minimax, its unrestricted value satisfy the promise and decide the original
instance. -/
def theorem_3_5_simple_encoded_stmt : Prop :=
  ∃ c e : ℕ, ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    let m' := dyadicSize m
    let ψ := padVariables φ
    let R := input ψ k
    let G := gameFin ψ k
    let T := targetFin n m' k
    let l := irLower m'
    let u := irUpper m'
    R.inputSize T l u ≤ c * (n + m + 1) ^ e ∧
    R.Valid ∧ R.HasANR ∧ R.Represents G ∧
    0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ G.IsSimpleArena ∧
    (G.toZeroSumMeanPayoff T).IsSimpleArena ∧ (G.toZeroSumMeanPayoff T).IsZeroSum ∧
    (∃ N, G.IsAbsorbedWithin N) ∧
    ∀ N, G.IsAbsorbedWithin N →
      let V := G.lowerValue T N HistoryStrategy.memoryless HistoryStrategy.memoryless
      (¬ ((l : ℝ) < V ∧ V < (u : ℝ)) ∧ ((u : ℝ) ≤ V ↔ Positive φ k)) ∧
      (Hypotheses.BehaviouralMinimax →
        let W := G.lowerValue T N Set.univ Set.univ
        W = G.upperValue T N Set.univ Set.univ ∧
        ¬ ((l : ℝ) < W ∧ W < (u : ℝ)) ∧ ((u : ℝ) ≤ W ↔ Positive φ k))

/-- **Corollary 3.6**.

```tex
The promise problem in Theorem 3.5(2) is $\NP^{\NP}$-complete.
In particular, if Theorem 3.3(2) held with $\FNP$ in place of
$\FNPNP$, then $\NP=\NP^{\NP}$.
```

The hardness direction is the memoryless case of the simple reduction and the
membership direction restricts the existing certificate bounds and search to
simple two-player arenas. Complexity classes and their collapse are read through
these reductions and polynomial bounds. -/
def corollary_3_6_simple_stmt : Prop :=
  theorem_3_5_simple_encoded_stmt ∧ corollary_3_6_size_stmt ∧
  (∃ c e : ℕ,
      ∀ (states actions signals rewards entries : ℕ)
        (G : ReachabilityGame 2 (Fin states) (Fin actions) (Fin signals))
        (T : Finset (Fin states))
        (R : GameInput 2 states actions signals rewards entries) (l u : ℚ),
        let b : Fin 2 → ℕ := ![1, 1]
        let ε : ℚ := (u - l) / 2
        let L := R.inputSize b (decisionNumbers (InputNumber.binary u) (InputNumber.binary ε))
        let bits := c * (L + 1) ^ e
        let bits' := c * (L + bits + 1) ^ e
        let s := main2Scale ε
        let Rs := main2ScaledInput R s
        let δ := ε / (3 * s)
        (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented bits (b 0) →
          ∃ enc : EncodedStrategy σ, enc.Fits bits ∧
            enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) bits) ∧
        (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented bits' (b 1) →
          ∃ enc : EncodedStrategy τ, enc.Fits bits' ∧
            enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) bits') ∧
        ApproxSearch.strategyBits actions signals (b 0) bits ≤ c * (L + bits' + 1) ^ e ∧
        ApproxSearch.strategyBits actions signals (b 1) bits' ≤ c * (L + bits' + 1) ^ e ∧
        (G.IsSimpleArena → 0 ≤ l → l < u → u ≤ 1 →
          R.Valid → R.HasANR → R.Represents (G.toZeroSumMeanPayoff T) →
          (∀ r, ∃ q, R.reward r = InputNumber.binary q) →
          ∀ N : ℕ, G.IsAbsorbedWithin N →
            let V := G.lowerValue T N HistoryStrategy.memoryless HistoryStrategy.memoryless
            ¬ ((l : ℝ) < V ∧ V < (u : ℝ)) →
            ∃ gs : Game 2 (Fin states) (Fin actions) (Fin signals), Rs.Represents gs ∧
              (∃ eval, ApproxSearch.Implements Rs gs b bits bits' δ eval) ∧
              ∀ eval, ApproxSearch.Implements Rs gs b bits bits' δ eval →
                (ApproxSearch.AchieveSucceeds eval b (u / s) δ bits bits' ↔ (u : ℝ) ≤ V)))

end FMS.Statements

end
