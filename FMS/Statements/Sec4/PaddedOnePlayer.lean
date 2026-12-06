module

public import FMS.Defs.LowerBoundPadding
public import FMS.Defs.SimpleReachabilityReward
public import FMS.Statements.Sec4.SimpleOnePlayer

@[expose] public section

namespace FMS.Statements

open LowerBound LowerBoundPadding

/-- **Theorem 3.4**, using clause padding.

```tex
By repeating one clause as often as necessary, we may assume that $n$ is a power
of two. This preserves satisfiability and increases $n$ by less than a factor of two.
```

This is the semantic reduction for both promise decisions. The lower threshold uses the
padded clause count. The reachability and reward-bearing arenas are simple, the reachability
arena has a finite absorption horizon, and an optimal deterministic memoryless strategy
exists. The unrestricted and memoryless values coincide, and both decisions refer to the
original instance. Unary encoding and input size, and the approximation consequence, are
outside this statement's scope. -/
def theorem_3_4_padded_simple_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    let n' := dyadicSize n
    let G := lbGame (padClauses φ)
    let T := lbTarget n' m
    let l : ℝ := 1 - 1 / n'
    n ≤ n' ∧ n' < 2 * n ∧ 0 ≤ l ∧ l < 1 ∧ G.IsSimpleArena ∧
    (G.toMeanPayoff ![.reach T]).IsSimpleArena ∧
    (∃ N, G.IsAbsorbedWithin N) ∧
    ∀ N, G.IsAbsorbedWithin N →
      let V := G.value T N Set.univ
      (1 ≤ V ↔ Satisfiable φ) ∧ (V ≤ l ↔ ¬ Satisfiable φ) ∧
      G.value T N HistoryStrategy.memoryless = V ∧
      ∃ σ ∈ HistoryStrategy.md, G.IsEpsOptimalWrt T N Set.univ 0 σ

end FMS.Statements

end
