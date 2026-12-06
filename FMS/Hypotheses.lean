module

public import FMS.Defs.ExFORWitness
public import FMS.Defs.Solution
public import FMS.Defs.ReachabilitySolution
public import FMS.Defs.Applications.Public
public import FMS.Defs.Applications.Quitting
public import FMS.Defs.Applications.Discount
public import FMS.Defs.Applications.Algebraic

/-!
# External hypotheses

Every result this formalisation *assumes* rather than proves lives here, and
nowhere else. The rules are:

* Each assumption is a `structure` or `class`, never an `axiom`.
  Theorems that need it take it as an explicit argument, so `#print axioms`
  stays clean and every dependency is visible in the statement.
* Each one has a docstring with the exact citation (paper, theorem number,
  and the form of the bound) and the paper label(s) that use it.
* Entries are added or changed only together with a review of the citation.

Assumptions in this module:

* `QuantifierEliminationBound` and `SamplePointBound` for the witness bound
  (Section 6)
  and the approximate searches that use it.
* `BehaviouralMinimax` for the irredundant reduction (Theorem 3.5).
* The §8 statements use `FiniteAverageMDP`, `QuittingContinuationCycle`,
  `QuittingStageToEquilibrium`, `PersistentSafetyEquilibrium`, `ShapleyDiscounted`, `MeanDiscountLimit`,
  `GilletteDiscountRate`, `LimsupGameValue`, `SecchiStationaryLimsup`,
  `FiniteLimsupMDP`, and `AlgebraicFormulaSampling`.

The PSPACE and NP-oracle consequences of the correctness and size bounds are not
formalised.

## Finite-memory payoff semantics

`Game.payoff` (`FMS/Defs/Induced.lean`) is the expected mean payoff of the induced
chain, the quantity computed in §6 and §7. It is proved to equal the paper's
expected liminf average reward over plays for finite-memory profiles
(`play_payoff_eq_payoff` in `FMS/Sec2/PlayReward.lean`). The 15 bridge statements in
`FMS/Statements/PlayMeasure.lean` are proved in `FMS/Sec2/Play*.lean`.
-/

@[expose] public section

namespace FMS.Hypotheses

open FMS.FOR

/-- **Quantifier elimination with degree and coefficient bounds.**

S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
Springer, 2006, Theorem 14.16, pp. 550–551 (PDF pp. 554–555). Specialise to the real
field and integer sign polynomials. For `n` free variables and bound block widths `w`,
put `E = ∏ (C * w)` for a single absolute positive natural `C`. The equivalent
quantifier-free matrix has degree at most `d ^ E` and coefficient bits at most
`τ * d ^ (C * n * E)`; here `n` is BPR's `ℓ` (the number of free variables), and BPR's bit
bound is multiplicative in `O(ℓ)`. BPR's degree bound omits the free-variable factor. BPR
assumes alternating quantifier blocks; this structure does not, which is harmless: adjacent
blocks of the same kind can be merged, and `C(a+b) ≤ C²ab` for `C ≥ 2` and positive widths. The input
polynomial count enters BPR's formula-size and runtime bounds. Both bounds retained
here are independent of that count. Equivalence holds at every free valuation.

`matrixBounds` bounds the count of comparison occurrences, hence also the number of
distinct sign polynomials obtained by collecting each left-minus-right difference.
Each output sign test can use its collected integer polynomial against zero, so
its syntactic degree meets the bound. Lean counts a sign bit in addition to BPR's
magnitude bits. For positive `n` and a nonempty prefix, increasing `C` absorbs this
extra bit since `d ≥ 2` and a matrix with any atoms has `τ ≥ 1`, even for an all-zero
comparison. At `τ = 0` the matrix contains only Boolean constants and connectives.
A prefix with no blocks can keep its input matrix. A width-zero block quantifies
over a singleton and can be dropped before applying the bound. The field requires
positive written widths so its product only counts genuine blocks. At `n = 0`,
an equivalent Boolean constant has degree zero and no coefficients.

Used by: Lemma 6.5; the §7 search results (Lemmas 7.2, 7.5, 7.6 and 7.15, Theorem 3.3);
Corollary 3.6 (also for simple games); and the §8 searches (Corollaries 8.2, 8.6, 8.7 and
8.8, and the approximate transfers for weighted Emerson–Lei conditions). -/
structure QuantifierEliminationBound : Prop where
  eliminate :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n s d τ : ℕ) (p : Formula n),
        2 ≤ d →
        (∀ q ∈ p.prefixBlocks, 1 ≤ q.2) →
        p.matrixBounds s d τ →
        let E := (p.prefixBlocks.map fun q => C * q.2).prod
        ∃ M : QFMatrix n,
          M.degree ≤ d ^ E ∧
          M.integerCoefficientBound (τ * d ^ (C * n * E)) ∧
          ∀ v : Fin n → ℝ, M.realize v ↔ p.realize v

/-- **A satisfying sample point with two-sided coordinate magnitude bounds.**

S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
Springer, 2006, Theorem 13.11, p. 515 (PDF p. 519), and Algorithm 13.2, pp. 514–515
(PDF pp. 518–519). Over the real field, sample the sign condition of a satisfying
valuation for the collected integer sign polynomials. Algorithm 13.2 gives real
points with integer univariate representations after removing infinitesimals.
Their degrees and coefficient bits are bounded independently of the polynomial count.
The coordinate-polynomial bound of Hansen, Koucký, Lauritzen, Miltersen and Tsigaridas,
*Exact Algorithms for Solving Stochastic Games*, arXiv:1202.3898v1 (2012), Lemma 15,
p. 16, and Cauchy's bound (also on the reversed polynomial after removing factors of
the variable) give the interval `[2 ^ (-B), 2 ^ B]`, with `B = τ * d ^ (C * n)`
for a single absolute positive natural `C`. Zero coordinates are allowed.

The base convention `d ≥ 2` absorbs constant factors and the root-bound overhead
when `n > 0` and `τ > 0`. Lean's coefficient bits include a sign bit. The zero
coefficient costs one bit, so `τ = 0` allows only atom-free matrices. If such a
matrix is satisfiable, the zero valuation satisfies it. The empty family of
nonconstant sign polynomials also permits that valuation whenever the matrix is
satisfiable. At `n = 0` the input valuation is empty and the coordinate condition
is vacuous. The input is already quantifier-free and has no blocks.

Used by: Lemma 6.5; the §7 search results (Lemmas 7.2, 7.5, 7.6 and 7.15, Theorem 3.3);
Corollary 3.6 (also for simple games); and the §8 searches (Corollaries 8.2, 8.6, 8.7 and
8.8, and the approximate transfers for weighted Emerson–Lei conditions). -/
structure SamplePointBound : Prop where
  sample :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n d τ : ℕ) (M : QFMatrix n),
        2 ≤ d →
        M.degree ≤ d →
        M.integerCoefficientBound τ →
        (∃ v : Fin n → ℝ, M.realize v) →
        ∃ x : Fin n → ℝ, M.realize x ∧
          ∀ i,
            let B := τ * d ^ (C * n)
            x i = 0 ∨
              ((2 : ℝ) ^ (-(B : ℤ)) ≤ |x i| ∧ |x i| ≤ (2 : ℝ) ^ B)

section

private def equalsTwo {n : ℕ} (i : Fin n) : QFMatrix n :=
  .atom .eq ⟨[(1, [i])]⟩ ⟨[(2, [])]⟩

private theorem equalsTwo_realize {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    (equalsTwo i).realize v ↔ v i = 2 := by
  simp [equalsTwo, QFMatrix.realize, Comparison.realize, SparsePoly.realize]

private theorem equalsTwo_bounds {n : ℕ} (i : Fin n) :
    (Formula.matrix (equalsTwo i)).matrixBounds 1 2 3 := by
  refine ⟨by simp [equalsTwo, QFMatrix.atomCount],
    by simp [equalsTwo, QFMatrix.degree, SparsePoly.degree], ?_⟩
  intro factors
  simp only [SparsePoly.coefficient, List.filter_cons, List.filter_nil]
  split <;> split <;>
    (simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide +kernel)

-- Elimination must use one matrix for both valuations of the free variable.
example (h : QuantifierEliminationBound) :
    ∃ M : QFMatrix 1, M.realize (fun _ => 2) ∧ ¬ M.realize (fun _ => 0) := by
  let i := Fin.castAdd 1 (0 : Fin 1)
  let p : Formula 1 := .block .all 1 (.matrix (equalsTwo i))
  have hp (v : Fin 1 → ℝ) : p.realize v ↔ v 0 = 2 := by
    simp only [p, Formula.realize, equalsTwo_realize, i, Fin.append_left]
    simp
  obtain ⟨_, _, elim⟩ := h.eliminate
  obtain ⟨M, _, _, hM⟩ :=
    elim 1 1 2 3 p (by decide) (by simp [p, Formula.prefixBlocks]) (equalsTwo_bounds i)
  refine ⟨M, (hM _).mpr ((hp _).mpr rfl), ?_⟩
  intro hzero
  have heq : (0 : ℝ) = 2 := (hp _).mp ((hM _).mp hzero)
  norm_num at heq

-- The input forces a nonzero coordinate, so the sample must use the interval branch.
example (h : SamplePointBound) :
    ∃ C : ℕ, 0 < C ∧ ∃ x : Fin 1 → ℝ, x 0 = 2 ∧
      ((2 : ℝ) ^ (-((3 * 2 ^ (C * 1) : ℕ) : ℤ)) ≤ |x 0| ∧
        |x 0| ≤ (2 : ℝ) ^ (3 * 2 ^ (C * 1) : ℕ)) := by
  obtain ⟨C, hC, sample⟩ := h.sample
  have hb := equalsTwo_bounds (0 : Fin 1)
  obtain ⟨x, hx, hbound⟩ :=
    sample 1 2 3 (equalsTwo 0) (by decide) hb.2.1 hb.2.2
      ⟨fun _ => 2, (equalsTwo_realize _ _).mpr rfl⟩
  have htwo := (equalsTwo_realize _ _).mp hx
  exact ⟨C, hC, x, htwo, (hbound 0).resolve_left (by simp [htwo])⟩

end

/-- **Minimax for finite two-player zero-sum reachability games with behavioural strategies.**

For every two-player `ReachabilityGame` with finite state, action and signal types, every
target `T` and every horizon `N`, the lower value (sup over the maximiser's history-dependent
behavioural strategies of the inf over the minimiser's) of the probability of reaching `T`
within `N` steps equals the upper value (inf–sup).

Justification. Truncated at `N`, the game is a finite two-player zero-sum extensive-form game
in which both players have *perfect recall*: a `HistoryStrategy` sees the player's whole
personal history of own signals and own actions (`FMS/Defs/HistoryStrategy.lean`). By
**Kuhn's theorem** (H. W. Kuhn, *Extensive games and the problem of information*, in
Contributions to the Theory of Games II, Ann. Math. Stud. 28, 1953, pp. 193–216, Theorem 4),
behavioural strategies are outcome-equivalent to mixed strategies under perfect recall, so
the lower and upper values over behavioural strategies equal those over mixed strategies of
the finite normal form, and these coincide by **von Neumann's minimax theorem**
(J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100, 1928, 295–320).
(Mathlib's Sion theorem, `Mathlib/Topology/Sion.lean`, supplies the minimax step once the
payoff is written as a bilinear form over compact convex strategy sets, e.g. mixed strategies
or realization plans; the missing infrastructure is that reduction together with the
equivalence between behavioural strategies and those sets, which is Kuhn's theorem.)

Used by: The equality of the unrestricted lower and upper values in
`FMS.Statements.theorem_3_5_simple_stmt` and
`FMS.Statements.theorem_3_5_simple_encoded_stmt` (Section 4.2). -/
structure BehaviouralMinimax : Prop where
  lowerValue_eq_upperValue :
    ∀ (S A Sig : Type) [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] [Fintype Sig]
      (G : ReachabilityGame 2 S A Sig) (T : Finset S) (N : ℕ),
      G.lowerValue T N Set.univ Set.univ = G.upperValue T N Set.univ Set.univ

open ObservedGame Filter

/-- Martin L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic
Programming*, Wiley, 1994, Theorems 9.1.4 and 9.1.8 (finite multichain model).
A finite fully observed MDP with nonempty finite action sets has one deterministic
stationary policy optimal for the liminf of expected average rewards from every state.
Transition rewards reduce to conditional expected one-step rewards for this criterion.
For the paper's expected pathwise liminf, the application still needs bounded Fatou
for deviations and convergence for the stationary policy. The gain and bias equations
also support the direct pathwise limsup bound needed when minimising liminf.

Used by: Lemma 8.1, Theorem 8.4 and Corollary 8.7; it is also a premise of the statements
that inherit Lemma 8.1 or Theorem 8.4 (Corollaries 8.2, 8.3 and 8.5). -/
structure FiniteAverageMDP : Prop where
  optimal :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 1 X (fun _ => U) L) (r : L → ℝ),
      ∃ d : X → U, ∀ x p,
        G.expectedAverage p x r ≤
          G.expectedAverage (stationaryProfile (fun _ s => by
            classical exact Distr.dirac (d s))) x r

  gain_bias :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 1 X (fun _ => U) L) (r : L → ℝ),
      ∃ g h : X → ℝ, ∃ d : X → U, ∀ x,
        let step (f : X → ℝ) (u : U) := ∑ z : L × X, G.trans x (fun _ => u) z * f z.2
        let reward (u : U) := ∑ z : L × X, G.trans x (fun _ => u) z * r z.1
        (∀ u, step g u ≤ g x) ∧
        (∀ u, step g u = g x → reward u + step h u ≤ g x + h x) ∧
        step g (d x) = g x ∧ reward (d x) + step h (d x) = g x + h x

/-- Eilon Solan and Nicolas Vieille, *Quitting Games*, Mathematics of Operations
Research 26(2), 2001. The fields are read off the proofs: Proposition 2.2 and
its definition of ψ (pp. 269–270) give the correspondence; the proof of
Proposition 2.3 (p. 270) gives the cycle. The period bound ≤ N is the paper's
own finite-image step (in the proof of Corollary 8.5), as is the ℓ₁ estimate.
The source fixes ρ and small ε; allowing any ρ ≥ 2 max|r| and η ∈ (0,1]
is immediate from the same estimates. Proposition 2.4 is the separate
stage-to-ordinary regret step.

Used by: Corollary 8.5. -/
structure QuittingContinuationCycle : Prop where
  correspondence :
    ∀ (k : ℕ) (r : QuitRewards k) (ρ η : ℝ),
      0 < k → r.IsNormalized → (∀ s i, 2 * |r s i| ≤ ρ) → 0 < η → η ≤ 1 →
      ∀ w ∈ QuitRewards.continuationSet k ρ, ∃ x,
        η ≤ QuitRewards.quitProbability x ∧ r.IsPerfectStageEq w (ρ * η) x ∧
          (fun i => r.continuationPayoff w x i) ∈ QuitRewards.continuationSet k ρ
  cycle :
    ∀ (k N : ℕ) (r : QuitRewards k) (ρ η : ℝ) (W : Set (Fin k → ℝ)),
      0 < k → 0 < η → η ≤ 1 → 0 ≤ ρ → W.Nonempty → IsCompact W →
      (∀ w ∈ W, ∃ x, η ≤ QuitRewards.quitProbability x ∧
        r.IsPerfectStageEq w (ρ * η) x ∧ (fun i => r.continuationPayoff w x i) ∈ W) →
      ∀ cell : W → Fin N,
        (∀ w w' : W, cell w = cell w' → ∑ i, |w.val i - w'.val i| < η ^ 2) →
        ∃ period seq, period ≤ N ∧ QuitRewards.IsPeriodic period seq ∧
          ∀ n, η ≤ QuitRewards.quitProbability (seq n) ∧
            r.IsPerfectStageEq (r.continuationValue seq (n + 1)) ((ρ + 2) * η) (seq n)

/-- Eilon Solan and Nicolas Vieille, *Quitting Games*, Mathematics of Operations
Research 26(2), 2001, Proposition 2.4. The field is read off its proof:
§2.5.2 (p. 274) gives an open-ended finite list of smallness conditions,
including N₀ ε² ≤ ε; the stationary case is on p. 276. Lemmas 2.11–2.12
and equations (25)–(26) are on pp. 279–280. Lemma 2.12 prints
2 ε^(1-b-e), but (25)–(26) give 4; Lean uses 4. The estimates use
a = 1/4, b = 1/2, e = 11/40, with explicit tail and integrality premises.
Uniform positive quitting probability gives termination of every tail.
The source fixes ρ and small ε; any ρ ≥ 2 max|r| and η ∈ (0,1] are
immediate from the same estimates, with η giving the termination bound.
Used by: Corollary 8.5. -/
structure QuittingStageToEquilibrium : Prop where
  transfer :
    ∀ (k : ℕ) (r : QuitRewards k) (seq : ℕ → QuitRewards.Rows k) (ρ h η : ℝ),
      0 < k → r.IsNormalized → (∀ s i, 2 * |r s i| ≤ ρ) →
      0 < h → h < 1 → (k : ℝ) * h ^ 2 ≤ h → 0 < η →
      (∃ n : ℕ, (n : ℝ) = h ^ (-(11 / 40) : ℝ)) →
      (1 - h ^ ((1 / 4) : ℝ)) ^ (h ^ (-(11 / 40) : ℝ)) ≤ h →
      (∀ n, η ≤ QuitRewards.quitProbability (seq n) ∧
        r.IsPerfectStageEq (r.continuationValue seq (n + 1)) h (seq n)) →
      (∃ x : QuitRewards.Rows k, r.IsSubgameEpsNash
        (h + ρ * (h + k * h ^ ((1 / 2) : ℝ) + 2 * h ^ ((1 / 4) : ℝ))) (fun _ => x)) ∨
      (QuitRewards.game (k := k)).IsEpsNash r.objective
        (h + (7 * k + 2) * ρ * h ^ ((1 / 4) : ℝ) + 4 * h ^ ((9 / 40) : ℝ))
        (QuitRewards.profile seq)

/-- Piercesare Secchi and William D. Sudderth, *Stay-in-a-set games*,
International Journal of Game Theory 30, 479–490, 2002, Remark 3.2.
Remark 3.2 (pp. 488–489) applies through the enlarged state space
S̃ = S × {0,1}^n; its proof is only sketched in the source. Theorem 1.1
assumes finite S. `HasPersistentExits` is not an SS2002 hypothesis: for
such games the reachable part of S̃ is a copy of the state space.
Extra observed stage labels can be discarded for existence: against stationary
opponents, conditional action distributions given the original history reproduce
the deviator's state/action law.

Used by: Corollary 8.3. -/
structure PersistentSafetyEquilibrium : Prop where
  exists_stationary :
    ∀ (k : ℕ) (X L : Type) (A : Fin k → Type)
      [Fintype X] [Fintype L] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
      (G : ObservedGame k X A L) (safe : Fin k → Set X),
      0 < k → G.HasPersistentExits safe →
      ∃ p, G.IsEpsNash (fun i => safetyObjective (A := A) (L := L) (safe i)) 0
        (stationaryProfile p)

/-- Lloyd S. Shapley, *Stochastic Games*, Proceedings of the National Academy of
Sciences 39(10), 1095–1100, 1953, Theorems 1 and 2. Finite two-player zero-sum
games with strictly positive stopping probability have a unique value vector
given by the matrix-game equations and stationary optimal strategies. Here the
hazard is constant in (0,1), stage rewards are normalised by that hazard, and
the ordinary value is for the discounted objective. Policies here may read
the label, and rewards are realised edge labels rather than state-action rewards;
erase extra labels by conditioning on the state/action history, and replace
realised rewards by conditional expected rewards.

Used by: Corollaries 8.6 and 8.7. -/
structure ShapleyDiscounted : Prop where
  value_and_stationary :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 2 X (fun _ => U) L) (r : L → ℝ) (d : ℝ), 0 < d → d < 1 →
      ∃ v : X → ℝ, G.IsDiscountFixedPoint d r v ∧
        (∀ w, G.IsDiscountFixedPoint d r w → w = v) ∧
        ∃ p : Stationary X (fun _ : Fin 2 => U),
          ∀ x, G.IsSaddle (discountedObjective d r) x (v x) 0 (stationaryProfile p)

/-- Jean-François Mertens and Abraham Neyman, *Stochastic games*, International
Journal of Game Theory 10(2), 53–66, 1981, Theorem 4.1
(with the finite-game regularity noted there). For a finite two-player
zero-sum stochastic game with finite nonempty action sets and bounded rewards,
the ordinary average value exists and agrees with the limit of normalised
discounted values as the hazard decreases to zero. This uses the pathwise
liminf of averages for the ordinary objective. To pass from expected stage
rewards to realised edge labels, use bounded martingale-difference averages.
Policies may also read the label; erase the extra information by conditioning
on state/action histories. Hansen et al. [HKMT2011, HKMT2012] also use it.

Used by: Corollaries 8.6 and 8.7. -/
structure MeanDiscountLimit : Prop where
  value_and_limit :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 2 X (fun _ => U) L) (r : L → ℝ) (x : X),
      G.lowerValue (meanObjective r) x = G.upperValue (meanObjective r) x ∧
      Tendsto (fun d => G.lowerValue (discountedObjective d r) x)
        (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1)) (nhds (G.lowerValue (meanObjective r) x))

/-- Kristoffer A. Hansen, Michal Koucký, Niels Lauritzen, Peter B. Miltersen and
Elias P. Tsigaridas, *Exact Algorithms for Solving Stochastic Games*,
arXiv:1202.3898v1, 2012, Proposition 22 via the interval formula in Theorem 21.
For rational finite Gillette data with numerator and denominator bits bounded
by τ, a hazard at most (2^(-j))^(τ m^(C n²)) gives error at most 2^(-j).
The source bounds the Euclidean error of the entire vector, which implies
the coordinate bounds here. The action cardinality may be padded by duplicates
to any m at least two. This is for expanded state marginals and expected
one-step rewards, rather than ANR encodings.

Used by: Corollary 8.6 and, as a premise of its nested run,
Corollary 8.7(2). -/
structure GilletteDiscountRate : Prop where
  rate :
    ∃ C : ℕ, 0 < C ∧
      ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
        (G : ObservedGame 2 X (fun _ => U) L) (r : L → ℝ) (τ m j : ℕ),
        0 < τ → 2 ≤ m → Fintype.card U ≤ m → 0 < j → G.HasExpandedBits r τ →
        ∀ d : ℝ, 0 < d → d < 1 →
          d ≤ ((2 : ℝ) ^ (- (j : ℤ))) ^ (τ * m ^ (C * (Fintype.card X) ^ 2)) →
          ∀ x, |G.lowerValue (meanObjective r) x -
            G.lowerValue (discountedObjective d r) x| ≤ (2 : ℝ) ^ (- (j : ℤ))

/-- Ashok Maitra and William D. Sudderth, *Borel Stochastic Games with Limsup
Payoff*, Annals of Probability 21(2), 861–885, 1993, Theorem 1.1, finite case.
A two-player zero-sum finite-state, finite-action game with a bounded limsup
payoff has a value. Policies may read labels, and rewards here are realised
edge labels rather than state rewards: carry the observed label into the next
state to represent both the information and reward. Negating and swapping
the players gives the liminf value.

Used by: Corollary 8.8, as a premise of `corollary_8_8_stmt`; the proof
`corollary_8_8` does not use it. -/
structure LimsupGameValue : Prop where
  value :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 2 X (fun _ => U) L) (r : L → ℝ) (x : X),
      G.lowerValue (limsupObjective r) x = G.upperValue (limsupObjective r) x

/-- Piercesare Secchi, *On the existence of good stationary strategies for
nonleavable stochastic games*, International Journal of Game Theory 27(1),
61–81, 1998, Theorem 4.16 (p. 80). In the finite two-player zero-sum case with nonempty
finite action sets and bounded state rewards, the player minimising expected
limsup has ε-optimal stationary strategies for positive ε. The field takes the
per-initial-state consequence and the upper value. Policies may read labels;
erase this extra information by conditioning on state/action histories. The
field has state rewards, while the application has realised edge-label rewards:
store the last reward in the public state, reverse the roles and negate the reward.

Used by: Corollary 8.8. -/
structure SecchiStationaryLimsup : Prop where
  optimal :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 2 X (fun _ => U) L) (r : X → ℝ) (x : X) (ε : ℝ), 0 < ε →
      ∃ d : X → Distr U, ∀ p : ObservedGame.Policy X (fun _ : Fin 2 => U) L 0,
        G.expected ![p, (fun _ => d)] x (limsupStateObjective r) ≤
          G.upperValue (limsupStateObjective r) x + ε

/-- Krishnendu Chatterjee and Thomas A. Henzinger, *Probabilistic Systems with
LimSup and LimInf Objectives*, ILC 2007, LNCS 5489, 32–45, Springer 2009
(arXiv:0809.1465, 2008), Theorem 1(2). Finite turn-based stochastic games with
bounded state rewards have pure stationary optimal strategies. This is its
maximising-MDP limsup case. To handle transition rewards, insert an intermediate
state with a forced move and the realised edge-label reward rather than a
state reward, and give decision states the minimum reward. Policies may read
the label; its extra information can be erased by conditioning on the
state/action history, and the pure stationary strategy projects to the
decision states.

Used by: Corollary 8.8. -/
structure FiniteLimsupMDP : Prop where
  optimal :
    ∀ (X U L : Type) [Fintype X] [Fintype U] [Nonempty U] [Fintype L]
      (G : ObservedGame 1 X (fun _ => U) L) (r : L → ℝ),
      ∃ d : X → U, ∀ x p,
        G.expected p x (limsupObjective r) ≤
          G.expected (stationaryProfile (fun _ s => by
            classical exact Distr.dirac (d s))) x (limsupObjective r)

/-- Saugata Basu, Richard Pollack and Marie-Françoise Roy, *Algorithms in Real
Algebraic Geometry*, 2nd ed., Springer, 2006, Theorems 14.16 and 13.11 and
Algorithm 13.2. For a fixed number of quantifier blocks, integer sign input, and
a satisfiable formula over the reals, elimination and sampling give a real
univariate representation of a satisfying free valuation. The bound records
output bits (including a Thom encoding); polynomial-degree sparse input is
charged for each variable occurrence. The exponential-time sampling algorithm
itself is a documented consequence. `QuantifierEliminationBound` and
`SamplePointBound` supply related elimination and magnitude bounds, while this
field additionally supplies a univariate representation.

Used by: Corollaries 8.2(1) and 8.7(1). -/
structure AlgebraicFormulaSampling : Prop where
  sample :
    ∀ blocks : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ (n τ : ℕ) (p : Formula n), p.prefixBlocks.length ≤ blocks →
        p.matrixBounds p.size (p.size + 2) τ →
        (∃ v, p.realize v) →
        ∃ (w : RealUnivariateWitness n) (v : Fin n → ℝ), w.Decodes v ∧ p.realize v ∧
          w.bitSize ≤ 2 ^ ((n + p.size + τ + 2) ^ C)

end FMS.Hypotheses

end
