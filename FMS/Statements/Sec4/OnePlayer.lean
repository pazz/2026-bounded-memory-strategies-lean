module

public import FMS.Defs.ReachabilitySolution

/-!
# Theorem 3.4 and Lemma 4.1: the lower bound for one-player games

Sources in the paper:

* the 3SAT instances and the game `G_φ`: Section 4.1 and Figure 1;
* Lemma 4.1 (Section 4.1);
* the definition of *simple* games: Section 3, before Theorem 3.4;
* Theorem 3.4, proved in Section 4.1.

This file defines (as paper definitions, not frozen statements) the 3SAT instances, the
predicate *simple*, and the reduction game `G_φ`; they are part of the statements below.

Index conventions (all 0-based in Lean, 1-based in the paper):

* clause `C_i` (`1 ≤ i ≤ n`) is `φ ⟨i-1, _⟩` with `φ : CNF3 n m`;
* variable `X_j` (`1 ≤ j ≤ m`) is `⟨j-1, _⟩ : Fin m`;
* the paper's state `(0,0)` is `LBState.init`, `(w,j)` (`1 ≤ j ≤ m+1`) is
  `LBState.win ⟨j-1, _⟩` and `(i,j)` (`1 ≤ i ≤ n`, `1 ≤ j ≤ m+1`) is
  `LBState.clause ⟨i-1, _⟩ ⟨j-1, _⟩`;
* signals are `Fin (m+2)`, the paper's signal `j` is `j` itself (no shift);
* the paper's player 1 is Lean's player `0` of a `ReachabilityGame 1`.

The paper's reachability objective `W = Reach{(w,m+1)}` is evaluated by
`ReachabilityGame.reachProb` at any horizon `N` with `IsAbsorbedWithin N`; every statement
quantifies over all such `N` (all give the same probability by `reachProb_stable`), and
`theorem_3_4_simple_stmt` asserts that such an `N` exists.
-/

@[expose] public section

namespace FMS

namespace Statements

namespace LowerBound

/-! ## 3SAT instances (Section 4.1) -/

/-- A literal over the variables `X_1, …, X_m`: a variable index and a polarity,
`(j, true)` for the positive literal `X_{j+1}` and `(j, false)` for `¬X_{j+1}`. -/
abbrev Literal (m : ℕ) := Fin m × Bool

/-- A 3SAT instance `φ = ⋀_{i=1}^n C_i`, `C_i = ⋁_{ℓ=1}^3 L_{i,ℓ}` with `n` clauses and `m`
variables: `φ i ℓ` is the literal `L_{i+1,ℓ+1}`. -/
abbrev CNF3 (n m : ℕ) := Fin n → Fin 3 → Literal m

/-- An interpretation `ν : {1,…,m} → {true, false}`. -/
abbrev Interpretation (m : ℕ) := Fin m → Bool

/-- "W.l.o.g., assume that no variable appears both positively and negatively in any clause"
(Section 4.1). -/
def NoComplementaryLiterals {n m : ℕ} (φ : CNF3 n m) : Prop :=
  ∀ i ℓ ℓ', (φ i ℓ).1 = (φ i ℓ').1 → (φ i ℓ).2 = (φ i ℓ').2

/-- Clause `C_{i+1}` is true under `ν`: "there is some `ℓ` such that either `L_{i,ℓ} = X_j`
and `ν(j) = true` or `L_{i,ℓ} = ¬X_j` and `ν(j) = false`". -/
def ClauseSat {n m : ℕ} (φ : CNF3 n m) (ν : Interpretation m) (i : Fin n) : Prop :=
  ∃ ℓ, ν (φ i ℓ).1 = (φ i ℓ).2

instance {n m : ℕ} (φ : CNF3 n m) (ν : Interpretation m) (i : Fin n) :
    Decidable (ClauseSat φ ν i) := by
  unfold ClauseSat; infer_instance

/-- The number `b` of clauses of `φ` that `ν` satisfies. -/
def numSat {n m : ℕ} (φ : CNF3 n m) (ν : Interpretation m) : ℕ :=
  (Finset.univ.filter (ClauseSat φ ν)).card

/-- `φ` is satisfiable: some interpretation makes every clause true. -/
def Satisfiable {n m : ℕ} (φ : CNF3 n m) : Prop :=
  ∃ ν : Interpretation m, ∀ i, ClauseSat φ ν i

/-! ## Simple games (Section 3) -/

/-- The support graph of a reachability game: `s → s'` if some action vector moves from `s`
to `s'` with positive probability. -/
def SupportEdge {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame k S A Sig) (s s' : S) : Prop :=
  ∃ a o, 0 < G.trans s a o ∧ o.2 = s'

/-- "Let us call a game *simple* if it is a one-player reachability game so that
the underlying transition graph is acyclic except for self-loops at absorbing states;
there is a nonempty set `U ⊆ S` such that, for every action `a`, the next state from `s₀`
is chosen uniformly from `U`; and for all actions `a` and states `s ≠ s₀` the distributions
`δ(s,a)` are Dirac." (Section 3, before Theorem 3.4)

One player is the type `ReachabilityGame 1`; the target is passed separately to the payoff.
"Acyclic except for self-loops at absorbing states" is: every state lying on a cycle of the
support graph is absorbing (an absorbing state's only successor is itself, so the only cycles
are those self-loops). "Chosen uniformly from `U`" concerns the next state, i.e. the marginal
of `δ(s₀,a)` on states; `δ(s,a)` is a distribution on (signal, state) pairs and must be Dirac
as such. -/
def IsSimple {S A Sig : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame 1 S A Sig) : Prop :=
  (∀ s, Relation.TransGen (SupportEdge G) s s → G.IsAbsorbing s) ∧
  (∃ U : Finset S, U.Nonempty ∧ ∀ (a : Fin 1 → A) (s' : S),
    ∑ t : Fin 1 → Sig, G.trans G.s₀ a (t, s') = if s' ∈ U then 1 / (U.card : ℝ) else 0) ∧
  (∀ s, s ≠ G.s₀ → ∀ a, (G.trans s a).IsDirac)

/-! ## The game `G_φ` (Section 4.1, Figure 1) -/

/-- The states of `G_φ`: "an initial state `s₀ = (0,0)` and, for every `1 ≤ j ≤ m+1`, a state
`(w,j)` as well as states `(i,j)` for all `1 ≤ i ≤ n`". `win t` is `(w, t+1)` and
`clause i t` is `(i+1, t+1)`. -/
inductive LBState (n m : ℕ)
  | init
  | win (t : Fin (m + 1))
  | clause (i : Fin n) (t : Fin (m + 1))
  deriving DecidableEq, Fintype

/-- "Every transition into a state `(*,j)` emits signal `j` to the player, and the initial
signal is `0`": the signal emitted on entering a state. -/
def LBState.sig {n m : ℕ} : LBState n m → Fin (m + 2)
  | .init => 0
  | .win t => t.succ
  | .clause _ t => t.succ

/-- The outcome (signal vector of the single player, next state) of entering `s`. -/
def LBState.emit {n m : ℕ} (s : LBState n m) : (Fin 1 → Fin (m + 2)) × LBState n m :=
  (fun _ => s.sig, s)

/-- The image under `f` of the uniform distribution on `Fin n` (`n ≥ 1`). -/
noncomputable def uniformImage {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} [NeZero n]
    (f : Fin n → X) : Distr X where
  prob x := ∑ i, if f i = x then (1 / n : ℝ) else 0
  nonneg x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(NeZero.ne n : n ≠ 0)]

/-- The deterministic moves of `G_φ` out of the states `(*,j)`, `1 ≤ j ≤ m+1`
(Section 4.1):

"At stage `0 < j ≤ m`, the player picks an action `true` or `false` to indicate that variable
`X_j` has that value in their chosen interpretation. From state `(w,j)`, the pebble moves
surely to `(w,j+1)`, regardless of this choice. Otherwise, from state `(i,j) ≠ (w,j)`, there are
three cases depending on whether clause `C_i` is satisfied by setting the value of `X_j` as
indicated by the player's action.
(a) If `C_i` contains `X_j` positively, then upon action `true` the pebble surely moves to
`(w,j+1)` and upon action `false`, it surely moves to `(i,j+1)`.
(b) If `C_i` contains `X_j` negatively, then the roles are reversed: upon action `false` the
pebble surely moves to `(w,j+1)` and upon action `true`, it surely moves to `(i,j+1)`.
(c) If `C_i` does not contain `X_j`, then upon both actions the pebble surely moves to
`(i,j+1)`.
The states `(w,m+1)` and `(i,m+1)` for `1 ≤ i ≤ n` are absorbing: under both actions, the
pebble stays where it is."

In Lean `t.val < m` is "stage `t+1 ≤ m`" and the variable is `X_{t+1}`, i.e. `⟨t, _⟩ : Fin m`.
Cases (a) and (b) are exclusive under `NoComplementaryLiterals`. The `init` clause is never
used (`lbGame` moves out of `init` by `uniformImage`). -/
def lbStep {n m : ℕ} (φ : CNF3 n m) : LBState n m → Bool → LBState n m
  | .init, _ => .init
  | .win t, _ => if h : t.val < m then .win ⟨t.val + 1, by omega⟩ else .win t
  | .clause i t, a =>
    if h : t.val < m then
      if ∃ ℓ, φ i ℓ = (⟨t.val, h⟩, true) then
        (if a then .win ⟨t.val + 1, by omega⟩ else .clause i ⟨t.val + 1, by omega⟩)
      else if ∃ ℓ, φ i ℓ = (⟨t.val, h⟩, false) then
        (if a then .clause i ⟨t.val + 1, by omega⟩ else .win ⟨t.val + 1, by omega⟩)
      else .clause i ⟨t.val + 1, by omega⟩
    else .clause i t

/-- The game `G_φ` of Section 4.1: one player, actions
`{true, false}` (`Bool`), signals `0, …, m+1`.

"The game starts in `s₀ = (0,0)` and at stage `0`, under both actions, moves uniformly at
random into a state in `{(i,1) | 1 ≤ i ≤ n}`, thereby selecting the clause `i` to be checked."
Every other move is the Dirac move `lbStep`, and every transition into `(*,j)` emits signal
`j`; the initial signal is `0`. -/
noncomputable def lbGame {n m : ℕ} [NeZero n] (φ : CNF3 n m) :
    ReachabilityGame 1 (LBState n m) Bool (Fin (m + 2)) where
  trans s a := match s with
    | .init => uniformImage fun i : Fin n => (LBState.clause i 0).emit
    | s => Distr.dirac (lbStep φ s (a 0)).emit
  s₀ := .init
  sig₀ _ := 0

/-- The target `(w,m+1)`; `W = Reach{(w,m+1)}` (Section 4.1). -/
def lbTarget (n m : ℕ) : Finset (LBState n m) := {LBState.win (Fin.last m)}

/-- The signal `j` received at stage `j` (`1 ≤ j ≤ m`), for the variable `X_j = ⟨j-1, _⟩`. -/
def stageSignal {m : ℕ} (j : Fin m) : Fin (m + 2) := ⟨j.val + 1, by omega⟩

/-- Support test for the personal pasts at the variable stages used by Lemma 4.1, i.e. pasts
of length `k = j.val + 1 ≤ m` for `j : Fin m` (Section 2). For every
zero-based position `i` in the past, the completed pair at position `i` carries signal `i`
(in `G_φ` the signal at stage `i ≤ m` is `i`, independently of the actions and of the clause
drawn), and its action has positive probability under `σ` at the preceding personal prefix
`h.take i` and that signal. For pasts of length `k ≤ m` this is exactly positive probability
under `σ`. It is not meant for longer pasts: in the absorbing column the signal `m+1` repeats,
so such pasts can have positive probability and still fail this test. -/
def ReachableStagePast {m : ℕ} (σ : HistoryStrategy Bool (Fin (m + 2)))
    (h : PersonalPast Bool (Fin (m + 2))) : Prop :=
  ∀ (i : ℕ) (hi : i < h.length),
    ((h[i]'hi).1 : ℕ) = i ∧ 0 < σ (h.take i) (h[i]'hi).1 (h[i]'hi).2

end LowerBound

open LowerBound

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1**.

```tex
Let $\nu$ be an interpretation that satisfies $b$ out of $n$ clauses
and let $\sigma$ be a strategy that plays action $\nu(j)$ at stage $0<j\le m$.
Then $\Prob{\sigma}{\state_0,0}(W) = b/n$.
```

Here `W = Reach{(w,m+1)}` in the game `G_φ` (`lbGame φ`) for a 3SAT instance `φ` with `n`
clauses and `m` variables, under the paper's standing assumptions (`n ≥ 1`, as `[NeZero n]`,
and no clause containing a variable both positively and negatively). The strategy is an
arbitrary behavioural strategy; "plays action `ν(j)` at stage `j`" is: at every personal
past `h` of stage `j` that occurs with positive probability under `σ`, it plays `ν(j)` surely
at the current signal `j`. Such an `h` has `j` completed rounds, its completed signals are
`0, …, j-1` in order, and each recorded action has positive probability under `σ` at its
preceding personal prefix and signal (`ReachableStagePast σ h`); the current signal at stage
`j` is `j` (`stageSignal`). In `G_φ` the signals are fixed by the stage and the clause draw is
independent of the actions, so this is exactly the set of personal pasts at stage `j` with
positive probability. Choices at other histories are unconstrained.
`ℙ^σ_{s₀,0}(W)` is `reachProb` at any
absorption bound `N` of `G_φ`; `b` is `numSat φ ν`. -/
def lemma_4_1_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    ∀ (ν : Interpretation m) (σ : HistoryStrategy Bool (Fin (m + 2))),
      (∀ (j : Fin m) (h : PersonalPast Bool (Fin (m + 2))), h.length = j.val + 1 →
        ReachableStagePast σ h → σ h (stageSignal j) = Distr.dirac (ν j)) →
      ∀ N : ℕ, (lbGame φ).IsAbsorbedWithin N →
        (lbGame φ).reachProb (lbTarget n m) N ![σ] = (numSat φ ν : ℝ) / n

/-! ## Theorem 3.4

Each part below quotes the published statement of Theorem 3.4. Mathlib has no NP, so the
theorem is stated as the correctness of the many-one reduction of its proof (Section 4.1): a
3SAT instance `φ` with `n ≥ 1` clauses and `m` variables and no complementary literals in a
clause is mapped to `(θ_l, θ_u, G_φ)` with `θ_l = 1 - 1/n`,
`θ_u = 1` and the target `(w,m+1)`. The parts below say that this triple satisfies the promise
(`_thresholds`, `_simple`, `_promise`), that it is a yes-instance of problem 1 iff `φ` is
satisfiable (`_1`) and a yes-instance of problem 2 iff `φ` is unsatisfiable (`_2`), and that
the memoryless value equals the value (`_memoryless`, for the "Consequently" sentence). With
NP-hardness of 3SAT, these give items 1 and 2 (for item 2 the same map reduces 3SAT
unsatisfiability, which is coNP-hard). That the map is computable in polynomial time and that
`θ_l`, `θ_u` have unary encodings of size polynomial in `n` (numerators and denominators
`≤ n`) is not stated here. The paper's preprocessing (removing tautological clauses and
outputting a fixed positive instance if none remain) is outside these statements, which assume
its result.

"The value" is the unrestricted one-player value `(lbGame φ).value (lbTarget n m) N Set.univ`
at any absorption bound `N`; the value w.r.t. memoryless strategies is the same with
`HistoryStrategy.memoryless`. Both strategy classes are nonempty (`Bool` is nonempty). -/

/-- **Theorem 3.4**, part "`0 ≤ θ_l < θ_u ≤ 1`": the thresholds `θ_l = 1 - 1/n`, `θ_u = 1` of
the reduction (Section 4.1) satisfy the hypothesis of Theorem 3.4.

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_thresholds_stmt : Prop :=
  ∀ (n : ℕ), 1 ≤ n → 0 ≤ (1 - 1 / n : ℝ) ∧ (1 - 1 / n : ℝ) < 1 ∧ (1 : ℝ) ≤ 1

/-- **Theorem 3.4**, part "a simple game": `G_φ` is simple ("This game is *simple*",
Section 4.1), and it is absorbed within some finite horizon `N` (so that the
`∀ N, IsAbsorbedWithin N → …` statements in this file are not vacuous).

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_simple_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    IsSimple (lbGame φ) ∧ ∃ N : ℕ, (lbGame φ).IsAbsorbedWithin N

/-- **Theorem 3.4**, part "in which the value is not in `(θ_l,θ_u)` and an optimal
memoryless deterministic strategy exists", for `θ_l = 1 - 1/n`, `θ_u = 1` and `G_φ` with target `(w,m+1)`.
"Optimal" is `0`-optimal w.r.t. all strategies (`IsEpsOptimalWrt … Set.univ 0`).

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_promise_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    ∀ N : ℕ, (lbGame φ).IsAbsorbedWithin N →
      ¬ ((1 - 1 / n : ℝ) < (lbGame φ).value (lbTarget n m) N Set.univ ∧
          (lbGame φ).value (lbTarget n m) N Set.univ < 1) ∧
      ∃ σ ∈ HistoryStrategy.md,
        (lbGame φ).IsEpsOptimalWrt (lbTarget n m) N Set.univ 0 σ

/-- **Theorem 3.4 (1)**, correctness of the reduction for "deciding whether the value is at
least `θ_u` is NP-hard": the value of `G_φ` is at least `θ_u = 1` iff `φ` is satisfiable.

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_1_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    ∀ N : ℕ, (lbGame φ).IsAbsorbedWithin N →
      ((1 : ℝ) ≤ (lbGame φ).value (lbTarget n m) N Set.univ ↔ Satisfiable φ)

/-- **Theorem 3.4 (2)**, correctness of the reduction for "deciding whether the value is at
most `θ_l` is coNP-hard": the value of `G_φ` is at most `θ_l = 1 - 1/n` iff `φ` is
unsatisfiable.

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_2_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    ∀ N : ℕ, (lbGame φ).IsAbsorbedWithin N →
      ((lbGame φ).value (lbTarget n m) N Set.univ ≤ 1 - 1 / n ↔ ¬ Satisfiable φ)

/-- **Theorem 3.4**, "Consequently, … the value with respect to memoryless strategies": in
`G_φ` the value w.r.t. memoryless strategies equals the unrestricted value, so parts `_1`,
`_2` and `_promise` hold for it as well ("The games constructed above all admit optimal
memoryless deterministic strategies. Therefore, the value with respect to memoryless
strategies equals the value", Section 4.1).

Published statement of Theorem 3.4:

```tex
Consider the following two promise decision problems. Given
$0\le\theta_l<\theta_u\le 1$ in unary encoding and a simple game in which the value is
not in $(\theta_l,\theta_u)$ and an optimal memoryless deterministic strategy exists:
\begin{enumerate}
\item deciding whether the value is at least $\theta_u$ is \NP-hard;
\item deciding whether the value is at most $\theta_l$ is \coNP-hard.
\end{enumerate}
Consequently, approximating either the unrestricted value or the value with respect to memoryless strategies within a unary-encoded error is both \NP-hard and \coNP-hard.
```

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.4" above. -/
def theorem_3_4_memoryless_stmt : Prop :=
  ∀ (n m : ℕ) [NeZero n] (φ : CNF3 n m), NoComplementaryLiterals φ →
    ∀ N : ℕ, (lbGame φ).IsAbsorbedWithin N →
      (lbGame φ).value (lbTarget n m) N HistoryStrategy.memoryless =
        (lbGame φ).value (lbTarget n m) N Set.univ

end Statements

end FMS

end
