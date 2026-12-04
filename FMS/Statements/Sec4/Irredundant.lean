module

public import FMS.Defs.ReachabilitySolution

/-!
# Theorem 3.5 and Lemma 4.2: the lower bound for two-player games

Sources in the paper, all in Section 4.2 except Theorem 3.5 itself (Section 3):

* the IRREDUNDANT instances, the preprocessing and the game `G_φ`;
* the class-relative lower value;
* termination, minimax and the game value `val(G_φ)`;
* Lemma 4.2;
* Theorem 3.5, proved at the end of Section 4.2.

This file defines (as paper definitions, not frozen statements) the IRREDUNDANT instances,
the predicate "acyclic except for self-loops at absorbing states" and the reduction game
`G_φ`; they are part of the statements below and frozen with them through the dependency
fingerprint.

The generic helpers `uniformImage` and `SupportEdge` duplicate those of
`FMS/Statements/Sec4/OnePlayer.lean` under a different namespace.

Index conventions (all 0-based in Lean, 1-based in the paper):

* term `t_i` (`1 ≤ i ≤ n`) is `φ ⟨i-1, _⟩` with `φ : DNF n m`;
* variable `X_j` (`1 ≤ j ≤ m`) is `⟨j-1, _⟩ : Fin m`;
* the non-target sink `⊥_r` (`1 ≤ r ≤ 2m-1`) is `IRState.bot ⟨r-1, _⟩`, so `⊥ = ⊥_1` is
  `IRState.bot ⟨0, _⟩` (`botOne`);
* the paper's Player 1 (maximiser, selects terms) is Lean's player `0`, Player 2 (minimiser,
  chooses variable values) is Lean's player `1`; both have action set `Bool`.

The paper's objective `W_⊤` (reach `⊤`) is evaluated by `ReachabilityGame.reachProb` at any
horizon `N` with `IsAbsorbedWithin N`; every statement quantifies over all such `N` (all give
the same probability by `reachProb_stable`), and `theorem_3_5_acyclic_stmt` asserts
that such an `N` exists.
-/

@[expose] public section

namespace FMS

namespace Statements

namespace IrredundantLB

/-! ## IRREDUNDANT instances (Section 4.2) -/

/-- A DNF formula `φ = ⋁_{i=1}^n t_i` over the variables `X_1, …, X_m`, *after* the paper's
preprocessing "Delete contradictory terms and repeated copies of literals; … then each
variable occurs at most once in each term": `φ i j = some true` if `X_{j+1}` occurs
positively in `t_{i+1}` (`ℓ_{j+1}^{i+1} = X_{j+1}`), `some false` if it occurs negatively
(`ℓ_{j+1}^{i+1} = ¬X_{j+1}`), and `none` if `X_{j+1}` does not occur in `t_{i+1}`. -/
abbrev DNF (n m : ℕ) := Fin n → Fin m → Option Bool

/-- A valuation `ν ∈ {true, false}^m`. -/
abbrev Valuation (m : ℕ) := Fin m → Bool

/-- Term `t_{i+1}` (a conjunction of literals) is true under `ν`. -/
def TermSat {n m : ℕ} (φ : DNF n m) (ν : Valuation m) (i : Fin n) : Prop :=
  ∀ j b, φ i j = some b → ν j = b

/-- `φ_S(ν)`, where `φ_S = ⋁_{i ∈ S} t_i`; `φ` itself is `φ_univ`. -/
def EvalOn {n m : ℕ} (φ : DNF n m) (S : Finset (Fin n)) (ν : Valuation m) : Prop :=
  ∃ i ∈ S, TermSat φ ν i

/-- "It is positive if some set `S ⊆ {1,…,n}` of size at most `k` satisfies `φ_S ≡ φ`,
where `φ_S = ⋁_{i∈S} t_i`." -/
def Positive {n m : ℕ} (φ : DNF n m) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ ν : Valuation m, (EvalOn φ S ν ↔ EvalOn φ Finset.univ ν)

/-! ## Acyclic transition graphs (Theorem 3.5) -/

/-- The support graph of a reachability game: `s → s'` if some action vector moves from `s`
to `s'` with positive probability. -/
def SupportEdge {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame k S A Sig) (s s' : S) : Prop :=
  ∃ a o, 0 < G.trans s a o ∧ o.2 = s'

/-- "transition graph is acyclic except for self-loops at absorbing states": every state lying
on a cycle of the support graph is absorbing (an absorbing state's only successor is itself,
so the only cycles are those self-loops). -/
def IsAcyclicExceptAbsorbing {k : ℕ} {S A Sig : Type*} [Fintype S] [Fintype A] [Fintype Sig]
    (G : ReachabilityGame k S A Sig) : Prop :=
  ∀ s, Relation.TransGen (SupportEdge G) s s → G.IsAbsorbing s

/-! ## The game `G_φ` (Section 4.2) -/

/-- The states of `G_φ`, for a DNF with `n` terms over `m` variables and budget `k`:

* `start`: the initial state, where "nature selects `β ∈ {1,…,m}` uniformly";
* `initQ β γ j`: the initialisation query for `X_{j+1}`, with the selected variable
  `X_{β+1}` and the stored value `γ` ("The value `γ` chosen for `X_β` is stored in the game
  state"; before the query for `X_β` it holds the placeholder `false`, which is never read);
* `evalQ β γ i j v V VS b`: the query for `X_{j+1}` while evaluating term `t_{i+1}`, with the
  current term value `v`, the disjunction `V` of all evaluated terms, the disjunction `VS` of
  the selected terms (`V_S`) and the remaining budget `b`;
* `select β γ i v V VS b`: Player 1's selection point after term `t_{i+1}` is evaluated, with
  its value `v`;
* `g`: the auxiliary state `g`;
* `top`: the absorbing target state `⊤`;
* `bot r`: the absorbing non-target state `⊥_{r+1}`, `0 ≤ r < 2m-1`. -/
inductive IRState (n m k : ℕ)
  | start
  | initQ (β : Fin m) (γ : Bool) (j : Fin m)
  | evalQ (β : Fin m) (γ : Bool) (i : Fin n) (j : Fin m) (v V VS : Bool) (b : Fin (k + 1))
  | select (β : Fin m) (γ : Bool) (i : Fin n) (v V VS : Bool) (b : Fin (k + 1))
  | g
  | top
  | bot (r : Fin (2 * m - 1))
  deriving DecidableEq

set_option synthInstance.maxSize 1024 in
deriving instance Fintype for IRState

/-- The signals: `neutral`, the variable index `var j` (the paper's signal `j+1` to Player 2)
and the term index `term i` (the paper's signal `i+1` to Player 1). -/
inductive IRSig (n m : ℕ)
  | neutral
  | var (j : Fin m)
  | term (i : Fin n)
  deriving DecidableEq, Fintype

/-- The signal vector emitted on entering a state (Section 4.2):
"Player 1 receives only neutral signals during initialisation and variable queries, and the
term index at each selection point. Player 2 receives the variable index at initialisation and
evaluation points and neutral signals at Player 1's selection points." Both players receive
neutral signals on entering `start`, `g`, `⊤` and the `⊥_r` (no decision there affects
the outcome). Index `0` is Player 1, index `1` is Player 2. -/
def IRState.sig {n m k : ℕ} : IRState n m k → Fin 2 → IRSig n m
  | .initQ _ _ j, p => if p = 1 then .var j else .neutral
  | .evalQ _ _ _ j _ _ _ _, p => if p = 1 then .var j else .neutral
  | .select _ _ i _ _ _ _, p => if p = 0 then .term i else .neutral
  | _, _ => .neutral

/-- The outcome (signal vector, next state) of entering `s`. -/
def IRState.emit {n m k : ℕ} (s : IRState n m k) : (Fin 2 → IRSig n m) × IRState n m k :=
  (s.sig, s)

/-- `⊥ = ⊥_1` ("we write `⊥` for `⊥_1`"). -/
def botOne {n m k : ℕ} [NeZero m] : IRState n m k :=
  .bot ⟨0, by have := NeZero.pos m; omega⟩

/-- The `2m` successors `⊤, ⊥_1, …, ⊥_{2m-1}` of `g`: `0 ↦ ⊤` and `r+1 ↦ ⊥_{r+1}`. -/
def gSucc {n m k : ℕ} (r : Fin (2 * m)) : IRState n m k :=
  if h : r.val = 0 then .top else .bot ⟨r.val - 1, by have := r.isLt; omega⟩

/-- The image under `f` of the uniform distribution on `Fin r` (`r ≥ 1`). -/
noncomputable def uniformImage {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ} [NeZero r]
    (f : Fin r → X) : Distr X where
  prob x := ∑ i, if f i = x then (1 / r : ℝ) else 0
  nonneg x := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(NeZero.ne r : r ≠ 0)]

/-- `λ(ℓ, a)` for the literal `ℓ` of polarity `pol` (`true` for `X_j`, `false` for `¬X_j`):
"`λ(X_j,true) = λ(¬X_j,false) = 1`, `λ(X_j,false) = λ(¬X_j,true) = 0`". -/
def litVal (pol a : Bool) : Bool := a == pol

/-- The state after term `t_{i+1}` has been processed at its selection point, with the
updated `V`, `V_S` and `b`: the first query of the next term (`v` starts at `1`), or, after the
final term, "the game moves to `g` if `V = V_S` and to `⊥` otherwise". -/
def afterTerm {n m k : ℕ} [NeZero m] (β : Fin m) (γ : Bool) (i : Fin n) (V VS : Bool)
    (b : Fin (k + 1)) : IRState n m k :=
  if h : i.val + 1 < n then .evalQ β γ ⟨i.val + 1, h⟩ 0 true V VS b
  else if V = VS then .g else botOne

/-- The deterministic moves of `G_φ` (Section 4.2), given the
action `a 0` of Player 1 and `a 1` of Player 2. The random states `start` and `g` are handled
by `irGame` (their clauses here are unused); `⊤` and `⊥_r` are absorbing.

* Initialisation (`initQ β γ j`): "Player 2 then chooses an initial value for each variable in
  order … The value `γ` chosen for `X_β` is stored in the game state." After `X_m` the game
  starts evaluating `t_1` with `v = 1`, `V = V_S = false` and `b = k` (the branch for `n = 0`
  is excluded by the standing assumption `n ≥ 1`).
* Evaluation (`evalQ β γ i j v V VS b`): "At each query for `X_j` while evaluating term `t_i`,
  Player 2 … chooses a value `a ∈ {true, false}`. If `j = β` and `a ≠ γ`, the game moves
  immediately to `⊤`. Otherwise, if `X_j` occurs in `t_i`, update the current term value `v`
  using `v ← v ∧ λ(ℓ_j^i, a)` … If `X_j` is absent from `t_i`, leave `v` unchanged."
  After `X_m` the game moves to the selection point of `t_i`.
* Selection (`select β γ i v V VS b`): "Player 1 … chooses whether to include the term in `S`.
  … Update `V ← V ∨ v`; if Player 1 includes the term and `b > 0`, also update
  `V_S ← V_S ∨ v` and `b ← b − 1`. Including a term when `b = 0` moves to `⊥`." Action `true`
  is "include". -/
def irStep {n m k : ℕ} [NeZero m] (φ : DNF n m) :
    IRState n m k → (Fin 2 → Bool) → IRState n m k
  | .start, _ => .start
  | .initQ β γ j, a =>
    let γ' := if j = β then a 1 else γ
    if h : j.val + 1 < m then .initQ β γ' ⟨j.val + 1, h⟩
    else if h0 : 0 < n then .evalQ β γ' ⟨0, h0⟩ 0 true false false (Fin.last k)
    else botOne
  | .evalQ β γ i j v V VS b, a =>
    if j = β ∧ a 1 ≠ γ then .top
    else
      let v' := match φ i j with
        | some pol => v && litVal pol (a 1)
        | none => v
      if h : j.val + 1 < m then .evalQ β γ i ⟨j.val + 1, h⟩ v' V VS b
      else .select β γ i v' V VS b
  | .select β γ i v V VS b, a =>
    if a 0 then
      if hb : b.val = 0 then botOne
      else afterTerm β γ i (V || v) (VS || v) ⟨b.val - 1, by have := b.isLt; omega⟩
    else afterTerm β γ i (V || v) VS b
  | .g, _ => .g
  | .top, _ => .top
  | .bot r, _ => .bot r

/-- The game `G_φ` of Section 4.2 for the IRREDUNDANT instance
`(φ, k)`: two players, actions `Bool`, signals `IRSig n m`, initial state `start` with neutral
initial signals.

"At the start, nature selects `β ∈ {1,…,m}` uniformly" (the move out of `start`, under every
action vector, to the initialisation query for `X_1`). "From `g`, move uniformly at random to
one of the `2m` states `⊤, ⊥_1, …, ⊥_{2m−1}`." Every other move is the Dirac move `irStep`. -/
noncomputable def irGame {n m : ℕ} [NeZero m] (φ : DNF n m) (k : ℕ) :
    ReachabilityGame 2 (IRState n m k) Bool (IRSig n m) where
  trans s a := match s with
    | .start => uniformImage fun β : Fin m => (IRState.initQ β false 0 : IRState n m k).emit
    | .g => uniformImage fun r : Fin (2 * m) => (gSucc r : IRState n m k).emit
    | s => Distr.dirac (irStep φ s a).emit
  s₀ := .start
  sig₀ _ := .neutral

/-- The target `⊤`; `W_⊤` is the set of plays that reach `⊤`. -/
def irTarget (n m k : ℕ) : Finset (IRState n m k) := {IRState.top}

/-- The strategy classes of Lemma 4.2, as subsets of behavioural strategies: `Σ` (resp. `Π`),
all strategies, is `Set.univ`; `𝔅_i(1⃗)`, the randomised memoryless strategies, is
`HistoryStrategy.memoryless` (equal to `HistoryStrategy.bounded 1` by
`HistoryStrategy.bounded_one_eq_memoryless`). Both players have the same action and signal
types, so one set of classes serves for both. -/
def irClasses (n m : ℕ) : Set (Set (HistoryStrategy Bool (IRSig n m))) :=
  {Set.univ, HistoryStrategy.memoryless}

end IrredundantLB

open IrredundantLB

/-! ## Lemma 4.2

Standing assumptions of Section 4.2, after preprocessing: `φ` is
given in the normalised form `DNF n m` (each variable at most once per term, no contradictory
terms), `m, n ≥ 1` (`[NeZero m]`, `[NeZero n]`), and `k ≤ n`. -/

/-- **Lemma 4.2**, positive instances.

```tex
Let $\mathcal C_1\in\{\Sigma,\BSP{1}{\vec 1}\}$ and
$\mathcal C_2\in\{\Pi,\BSP{2}{\vec 1}\}$, and let
$p=1/(2m)$. If the \textsc{Irredundant} instance is positive, then
$\underline{\val}_{\mathcal C_1,\mathcal C_2}(G_\phi)=p$.
If it is negative, then
\[
  \underline{\val}_{\mathcal C_1,\mathcal C_2}(G_\phi)
  \leq p(1-2^{-m}).
\]
```

`\BSP{i}{\vec 1}` is the class `𝔅_i(1⃗)` of memoryless strategies of player `i`, and
`\underline{\val}` the lower value.

This is the first claim (positive instances). `G_φ` is `irGame φ k`, the instance is
`(φ, k)` under the standing assumptions above, and `\underline{val}_{C₁,C₂}(G_φ)` is
`(irGame φ k).lowerValue (irTarget n m k) N C₁ C₂` at any absorption bound `N`
(Section 4.2). All four combinations of classes are covered by
`C₁ C₂ ∈ irClasses n m`; each class is nonempty (`Bool` is nonempty). -/
def lemma_4_2_pos_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ C₁ ∈ irClasses n m, ∀ C₂ ∈ irClasses n m,
      ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
        Positive φ k →
          (irGame φ k).lowerValue (irTarget n m k) N C₁ C₂ = 1 / (2 * m)

/-- **Lemma 4.2**, negative instances.

```tex
Let $\mathcal C_1\in\{\Sigma,\BSP{1}{\vec 1}\}$ and
$\mathcal C_2\in\{\Pi,\BSP{2}{\vec 1}\}$, and let
$p=1/(2m)$. If the \textsc{Irredundant} instance is positive, then
$\underline{\val}_{\mathcal C_1,\mathcal C_2}(G_\phi)=p$.
If it is negative, then
\[
  \underline{\val}_{\mathcal C_1,\mathcal C_2}(G_\phi)
  \leq p(1-2^{-m}).
\]
```

`\BSP{i}{\vec 1}` is the class `𝔅_i(1⃗)` of memoryless strategies of player `i`, and
`\underline{\val}` the lower value.

This is the second claim (negative instances), with the same reading as
`lemma_4_2_pos_stmt`. -/
def lemma_4_2_neg_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ C₁ ∈ irClasses n m, ∀ C₂ ∈ irClasses n m,
      ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
        ¬ Positive φ k →
          (irGame φ k).lowerValue (irTarget n m k) N C₁ C₂ ≤
            1 / (2 * m) * (1 - 1 / 2 ^ m)

/-! ## Theorem 3.5

Each part below quotes the published statement of Theorem 3.5. Mathlib has no NP^NP, so the
theorem is stated as the correctness of the many-one reduction of its proof (Section 4.2)
from IRREDUNDANT, which is `Σ_2^p`-hard (Umans
1999, Theorem 2): an instance `(φ, k)` (normalised, `m, n ≥ 1`, `k ≤ n`) is mapped to
`(θ_l, θ_u, G_φ)` with `p = 1/(2m)`, `η = p·2^{−m} = 1/(m·2^{m+1})`, `θ_l = p − η`,
`θ_u = p`, and the target `⊤`. The parts below say that the thresholds satisfy
`0 ≤ θ_l < θ_u ≤ 1` (`_thresholds`),
that `G_φ` is acyclic except for self-loops at absorbing states and absorbed within a finite
horizon (`_acyclic`), that its unrestricted lower and upper values agree, so "the
unrestricted game value" exists (`_minimax`, Section 4.2), that
for item 1 (unrestricted classes) and item 2 (memoryless classes for both players) the lower
value satisfies the promise and is at least `θ_u` iff the instance is positive (`_1`, `_2`), and
that an `η/4`-approximation of either value, compared with `p − η/2`, decides the instance
(`_approx`, for the "Consequently" sentence). Polynomial-time computability of the map and
the `O(m + log m)`-bit binary encodings of `θ_l`, `θ_u`, `η/4` are not stated here.
The paper's preprocessing (normalising terms, deciding trivial instances, replacing `k` by
`min(k, n)`) is outside these statements, which assume its result.

"The unrestricted game value" is
`(irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ`, which equals the upper value
by `_minimax`; "the lower value with respect to randomised memoryless strategies" is the same
with `HistoryStrategy.memoryless` for both players. -/

/-- **Theorem 3.5**, part "`0 ≤ θ_l < θ_u ≤ 1`": the thresholds `θ_l = p − η`, `θ_u = p`,
with `p = 1/(2m)` and `η = 1/(m·2^{m+1})`, of the reduction (proof of Theorem 3.5)
satisfy the hypothesis of Theorem 3.5 for `m ≥ 1`.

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_thresholds_stmt : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    0 ≤ (1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) ∧
      (1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) < 1 / (2 * m) ∧ (1 / (2 * m) : ℝ) ≤ 1

/-- **Theorem 3.5**, part "a two-player zero-sum partial-information reachability game `G`
whose transition graph is acyclic except for self-loops at absorbing states": `G_φ` has this
property ("As the transition graph is acyclic apart from absorbing self-loops",
Section 4.2), and it is absorbed within some finite horizon `N` (so
that the `∀ N, IsAbsorbedWithin N → …` statements in this file are not vacuous). Two players,
zero-sum and partial information are built into `irGame φ k : ReachabilityGame 2 …` with the
single target `irTarget` and the lower value.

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_acyclic_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    IsAcyclicExceptAbsorbing (irGame φ k) ∧ ∃ N : ℕ, (irGame φ k).IsAbsorbedWithin N

/-- **Theorem 3.5**, "the unrestricted game value": in `G_φ` the unrestricted lower and upper
values agree ("Minimax in its finite strategic form, together with the equivalence of mixed
and behavioural strategies for perfect-recall games [Kuhn 1953], implies that its unrestricted
lower and upper values agree. We call their common value `val(G_φ)`.",
Section 4.2; used in the proof of the theorem: "For unrestricted
strategies, the lower value is the game value by minimax").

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_minimax_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
      (irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ =
        (irGame φ k).upperValue (irTarget n m k) N Set.univ Set.univ

/-- **Theorem 3.5 (1)**, correctness of the reduction for "deciding whether the unrestricted
game value is at least `θ_u`, given that this value is not in `(θ_l,θ_u)`": for `G_φ`,
`θ_l = p − η` and `θ_u = p`, the unrestricted value is not in `(θ_l,θ_u)`, and it is at least
`θ_u` iff the
IRREDUNDANT instance `(φ, k)` is positive.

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_1_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
      ¬ ((1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) <
            (irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ ∧
          (irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ < 1 / (2 * m)) ∧
      ((1 / (2 * m) : ℝ) ≤ (irGame φ k).lowerValue (irTarget n m k) N Set.univ Set.univ ↔
        Positive φ k)

/-- **Theorem 3.5 (2)**, correctness of the reduction for "deciding whether the lower value
with respect to randomised memoryless strategies is at least `θ_u`, given that this lower
value is not in `(θ_l,θ_u)`": for `G_φ`, `θ_l = p − η` and `θ_u = p`, the lower value with both
players restricted to `HistoryStrategy.memoryless` is not in `(θ_l,θ_u)`, and it is at least
`θ_u` iff the
IRREDUNDANT instance `(φ, k)` is positive.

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_2_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
      ¬ ((1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) : ℝ) <
            (irGame φ k).lowerValue (irTarget n m k) N
              HistoryStrategy.memoryless HistoryStrategy.memoryless ∧
          (irGame φ k).lowerValue (irTarget n m k) N
              HistoryStrategy.memoryless HistoryStrategy.memoryless < 1 / (2 * m)) ∧
      ((1 / (2 * m) : ℝ) ≤ (irGame φ k).lowerValue (irTarget n m k) N
          HistoryStrategy.memoryless HistoryStrategy.memoryless ↔
        Positive φ k)

/-- **Theorem 3.5**, "Consequently, approximating either value within a binary-encoded error
is NP^NP-hard": for either value (`C = Set.univ` for item 1, `C = HistoryStrategy.memoryless`
for item 2), every `ε_m`-approximation `x` with `ε_m = η/4` decides the instance by comparison
with `p − η/2` ("An `ε_m`-approximation is at least `p − η/4` on positive instances and at most
`p − 3η/4` on negative instances. Comparing it to `p − η/2` decides IRREDUNDANT",
proof of Theorem 3.5), with `p = 1/(2m)`, `η = 1/(m·2^{m+1})`.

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

This is one part of the reduction-correctness form of the theorem described in the section
docstring "Theorem 3.5" above. -/
def theorem_3_5_approx_stmt : Prop :=
  ∀ (n m k : ℕ) [NeZero n] [NeZero m] (φ : DNF n m), k ≤ n →
    ∀ C ∈ irClasses n m,
      ∀ N : ℕ, (irGame φ k).IsAbsorbedWithin N →
        ∀ x : ℝ, |x - (irGame φ k).lowerValue (irTarget n m k) N C C| ≤
            1 / (m * 2 ^ (m + 1)) / 4 →
          (1 / (2 * m) - 1 / (m * 2 ^ (m + 1)) / 2 ≤ x ↔ Positive φ k)

end Statements

end FMS

end
