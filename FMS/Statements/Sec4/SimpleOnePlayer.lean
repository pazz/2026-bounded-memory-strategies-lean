module

public import FMS.Defs.SimpleReachability
public import FMS.Statements.Sec4.OnePlayer

/-!
# The strengthened one-player lower-bound construction

This is the simple-arena part of Theorem 3.4 of the revised paper, for a clause
count that is a power of two. The existing game and value results remain in
OnePlayer. Padding an arbitrary formula and the reward-bearing game are stated in
`FMS/Statements/Sec4/PaddedOnePlayer.lean` (`theorem_3_4_padded_simple_stmt`);
the encoding size is not stated.
-/

@[expose] public section

namespace FMS.Statements

open LowerBound

/-- **Theorem 3.4**, the simple-game property of
the one-player construction.

The paper states:

Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a one-player simple game
in which the value is not in $(\theta_l,\theta_u)$ and an optimal memoryless
deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.

This part says that the Section 4.1 game has the strengthened signal/state
conditions when its nonzero clause count is already a power of two, and that
it has a finite absorption horizon. It does not formalise the padding map,
its complexity, or the reward-bearing condition.
-/
def theorem_3_4_dyadic_simple_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    (∃ i : ℕ, n = 2 ^ i) →
      (lbGame φ).IsSimpleArena ∧ ∃ N : ℕ, (lbGame φ).IsAbsorbedWithin N

end FMS.Statements

end
