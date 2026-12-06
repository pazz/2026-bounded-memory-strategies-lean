# Bounded-Memory Strategies in Partial-Information Games

This Lean 4 formalisation accompanies the paper

> Sougata Bose, Rasmus Ibsen-Jensen and Patrick Totzke, *Bounded-Memory Strategies in Partial-Information Games*, [arXiv:2405.09406v2](https://arxiv.org/abs/2405.09406v2) (also included here as [paper.pdf](paper.pdf)).

All result numbers in this repository refer to that version of the paper. The paper studies equilibria and payoff guarantees in stochastic games where each player observes private signals and has a bound on the number of memory modes available to their strategy.

The formalisation follows the current manuscript in `src/`, which keeps every result number from arXiv v2. The revision states the lower bounds for *simple* games: Theorem 3.4 for one-player simple games, and Theorem 3.5 and Corollary 3.6 for simple two-player turn-based games, with a changed reduction game in Section 4.2. It also rewrites Section 8.1 to transfer Theorems 3.2 and 3.3 to objectives given by *weighted Emerson–Lei conditions*, which include parity, liminf and limsup objectives.

## What is proved

All **110 frozen statements** have proofs and have been audited. The only axioms reported for them are `propext`, `Classical.choice` and `Quot.sound`. The count includes supporting propositions, such as the equivalence of two payoff definitions, and counts separately the parts of a paper result that have distinct Lean statements.

| Paper section | Frozen statements | Content |
|---|---:|---|
| §2 | 19 | Integrability, almost-sure convergence, play measures and the transfer between behavioural strategies and memory implementations |
| §3 | 20 | The two main upper bounds, the two hardness reductions and the completeness corollary, including their supporting encoding and payoff results |
| §4 | 2 | Reachability as the fraction of satisfied clauses and the probability of reaching the target after the auxiliary states of the simple game |
| §5 | 9 | Cycle values, elimination, correctness for any elimination order and the executable rational procedure (Example 5.1 gives 5/3) |
| §6 | 12 | First-order formulae over the reals, their meaning, size, quantifier blocks and witness bounds |
| §7 | 23 | Floating-point representation, perturbation, rounded elimination, candidate strategies and search correctness |
| §8 | 25 | Public strategies, safety and quitting games, zero-sum values, memoryless strategies, and exact and approximate transfers for weighted Emerson–Lei conditions, with payoff identities for parity, liminf and limsup |

The proofs are organised by the section supplying the construction. In particular, the 20 statements attributed to §3 above have proofs in `FMS.Sec6` (2), `FMS.Sec7` (2), `FMS.Sec4` (13) and `FMS.SimpleIrredundant` (3). The corresponding audit totals by proof namespace are 19, 14, 4, 9, 14, 25 and 25 for `Sec2`, `Sec4`, `SimpleIrredundant`, `Sec5`, `Sec6`, `Sec7` and `Sec8` respectively.

- **Theorem 3.2** constructs polynomial-size real sentences of alternation depth at most two. Their truth characterises existence of an ε-Nash equilibrium or an ε-achieving strategy relative to the bounded classes (`FMS.Sec6.theorem_3_2_nash`, `FMS.Sec6.theorem_3_2_achieve`).
- **Theorem 3.3** proves soundness and completeness of the approximate searches, with polynomial bit bounds on guesses and deviation certificates (`FMS.Sec7.theorem_3_3_nash`, `FMS.Sec7.theorem_3_3_achieve`).
- **Theorem 3.4** is proved for one-player simple games. The reduction pads the clause count to a power of two. The padded game and its translation to a reward-bearing game are simple and absorbed within a finite horizon, an optimal deterministic memoryless strategy exists, the memoryless value equals the value, and the value gap decides satisfiability of the original formula (`FMS.Sec4.theorem_3_4_padded_simple`, with `FMS.Sec4.theorem_3_4_dyadic_simple` for clause counts that are already powers of two).
- **Theorem 3.5** is proved for simple two-player games. The reduction pads the variable count to a power of two, and nature samples the pair `(β, r)` in the single random move. The game and its zero-sum mean-payoff translation are simple. For both the unrestricted value and the memoryless lower value, the value gap and the approximation consequence decide the irredundancy instance (`FMS.SimpleIrredundant.theorem_3_5_simple`). The same holds on encoded inputs, with exact uniform representations and a polynomial size bound (`FMS.SimpleIrredundant.theorem_3_5_simple_encoded`). After the auxiliary states the target is reached with probability `1/(2m)` under every profile (`FMS.SimpleIrredundant.after_g`).
- **Corollary 3.6** combines this hardness with membership through the mean-payoff search of Theorem 3.3(2), restricted to simple two-player games (`FMS.SimpleIrredundant.corollary_3_6_simple`). The membership, search implication and size results for every game that is acyclic except for absorbing self-loops are `FMS.Sec4.corollary_3_6`, `FMS.Sec4.corollary_3_6_search` and `FMS.Sec4.corollary_3_6_size`.
- **Section 8.1** transfers Theorems 3.2 and 3.3 to weighted Emerson–Lei conditions `f_j = ∑ᵢ wᵢ φᵢ`, with rational weights and Boolean formulas over the rewards that occur infinitely often. The expected objective of a finite-memory profile is its expected payoff in an auxiliary chain on the bottom strongly connected components (`FMS.Sec8.wel_payoff_eq_play`). A payoff formula defines this payoff (`FMS.Sec8.wel_payoff_formula`). The exact transfer has sentence sizes polynomial in the input and the size of the conditions (`FMS.Sec8.wel_transfer_exact_nash`, `FMS.Sec8.wel_transfer_exact_achieve`). The approximate transfer uses an integer bound `C` on `∑ᵢ |wᵢ|` (`FMS.Sec8.wel_transfer_approx_nash`, `FMS.Sec8.wel_transfer_approx_achieve`). The parity, liminf and limsup payoff identities specialise the component evaluation to those objectives.

## External hypotheses

The 14 structures in [Hypotheses.lean](FMS/Hypotheses.lean) state the results used from the literature. The real algebraic geometry bounds control witness size and sampling. The game-theoretic hypotheses supply minimax, stationary strategies, equilibrium witnesses and value theorems in the settings indicated below. Solan's Markov-chain perturbation bounds (Lemmas 7.3 and 7.9) are proved within the formalisation.

An **explicit argument** belongs to the proof theorem and appears in the audit's `assumes` field. A **premise** occurs inside the frozen proposition, sometimes only in its semantic conclusion after unconditional size bounds. A proof with `assumes=[]` can therefore still establish a conditional result.

| Structure and mathematical input | Citation | Results using it | How it enters |
|---|---|---|---|
| `QuantifierEliminationBound`<br>Degree and coefficient bounds after quantifier elimination | BPR2006 (Basu, Pollack, Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.), Thm 14.16, pp. 550–551 | Lemma 6.5, Lemmas 7.2, 7.5, 7.6 and 7.15, Theorem 3.3, Corollary 3.6 (membership, for all acyclic games and for simple games), Corollaries 8.2 (approximate), 8.3 (search), 8.5 (search), 8.6, 8.7 (approximate) and 8.8, Theorem 8.4 (search), and the approximate Nash and threshold transfers for weighted Emerson–Lei conditions, with payoff identities for parity, liminf and limsup | explicit argument |
| `SamplePointBound`<br>Bounds on the magnitude of sample points | BPR2006, Thm 13.11, p. 515, and Alg. 13.2, pp. 514–515 | The same results as `QuantifierEliminationBound` | explicit argument |
| `BehaviouralMinimax`<br>Equality of unrestricted lower and upper values | Kuhn 1953 (*Extensive games and the problem of information*, Ann. Math. Stud. 28, Thm 4) with von Neumann's minimax theorem, as justified in the docstring | The unrestricted value in `theorem_3_5_simple_stmt` and `theorem_3_5_simple_encoded_stmt` | premise |
| `FiniteAverageMDP`<br>Stationary optimal policies and gain and bias equations for finite average-reward decision processes | Puterman 1994, *Markov Decision Processes*, Thms 9.1.4, 9.1.8 | Lemma 8.1, Corollaries 8.2 (all parts), 8.3 (search), 8.5 (search) and 8.7 (all parts), and Theorem 8.4 (both parts) | premise |
| `QuittingContinuationCycle`<br>A periodic sequence of approximate stage equilibria with a bound on the period | Solan, Vieille, *Quitting Games*, Math. Oper. Res. 26(2), 2001, Props 2.2, 2.3 | Corollary 8.5, witness and search | premise |
| `QuittingStageToEquilibrium`<br>From stage-wise regret to an ordinary approximate equilibrium | Solan, Vieille 2001, Prop 2.4 (§2.5.2, p. 274) | Corollary 8.5, witness and search | premise |
| `PersistentSafetyEquilibrium`<br>Existence of a finite-memory safety equilibrium under persistent exits | Secchi, Sudderth, *Stay-in-a-set games*, Int. J. Game Theory 30, 2002, Remark 3.2 | Corollary 8.3, existence and search | premise |
| `ShapleyDiscounted`<br>Discounted values and stationary optimal strategies | Shapley, *Stochastic Games*, PNAS 39(10), 1953, Thms 1, 2 | Corollaries 8.6 and 8.7 (all three parts of 8.7) | premise |
| `MeanDiscountLimit`<br>Convergence of normalised discounted values to the mean-payoff value | Mertens, Neyman, *Stochastic games*, Int. J. Game Theory 10(2), 1981, Thm 4.1 | Corollaries 8.6 and 8.7 (all three parts of 8.7) | premise |
| `GilletteDiscountRate`<br>A quantitative rate for approximating the mean-payoff value by discounting | Hansen, Koucký, Lauritzen, Miltersen, Tsigaridas, *Exact Algorithms for Solving Stochastic Games*, arXiv:1202.3898v1, Prop 22 via Thm 21 | Corollary 8.6 and Corollary 8.7(2), which uses the value search | premise |
| `LimsupGameValue`<br>Equality of lower and upper values for limsup games | Maitra, Sudderth, *Borel Stochastic Games with Limsup Payoff*, Ann. Probab. 21(2), 1993, Thm 1.1 | Corollary 8.8 includes `LimsupGameValue` as a premise of `corollary_8_8_stmt`. The proof leaves it unused. | premise (unused by the proof) |
| `SecchiStationaryLimsup`<br>Stationary ε-optimal strategies for the limsup minimiser | Secchi, Int. J. Game Theory 27(1), 1998, Thm 4.16, p. 80 | Corollary 8.8 | premise |
| `FiniteLimsupMDP`<br>Pure stationary optimal policies for the limsup maximiser in a finite decision process | Chatterjee, Henzinger, *Probabilistic Systems with LimSup and LimInf Objectives*, LNCS 5489, 2009, Thm 1(2) | Corollary 8.8 | premise |
| `AlgebraicFormulaSampling`<br>Algebraic representation of a witness for a satisfiable formula | BPR2006, Thms 14.16, 13.11 and Alg. 13.2 (univariate representation of a sample point) | Corollaries 8.2(1) and 8.7(1), algebraic witness parts | premise |

## Modelling choices and deviations

**Complexity.** Lean proves correctness plus explicit size bounds. For fixed player count, a polynomial bound has the form `c · (L + 1)^e` in the encoded input length. The exact reduction bounds the size and quantifier structure of a concrete sentence. The approximate reduction gives an acceptance relation, constructs a payoff evaluator and proves the search correct for every evaluator implementing the construction. The machine-model steps are hypotheses behind the paper's complexity conclusions. For instance, the PSPACE consequence of Theorem 3.2 uses the decision procedure for real sentences with a fixed number of quantifier blocks (Basu, Pollack and Roy, Remark 13.10), and FNP^NP uses a polynomial-time verifier with an NP oracle. The frozen theorems express the mathematical reductions and bounds. Corollary 8.7(1) uses five quantifier blocks.

**Strategies and payoffs.** The paper describes a strategy on personal histories. Lean represents a bounded strategy by a finite memory implementation with randomised actions and action-dependent randomised updates. The induced Markov chain records the game state, memory vector and signal vector. The §2 proofs identify its expected mean payoff with the expected objective on plays, establish almost-sure convergence and transfer the bounded equilibrium and threshold predicates. The paper's player 1 has Lean index `0`.

**Encoding and boundary cases.** Memory bounds are unary. Numerical inputs use binary or scaled binary encodings. The reachability encoding accounts for the target, thresholds and precision, and counts the player parameter in unary. The paper requires positive memory bounds. Lean also allows zero, in which case the corresponding bounded strategy class is empty. The §6 existence sentence is then false, and the threshold search checks that a bounded opponent exists. Lemma 6.5 requires nonempty quantifier blocks. The representation existence results in Proposition 7.7 and Lemma 7.8 require precision at least two, and comparison of normalised coefficients requires a positive coefficient sum.

**Reachability.** In the acyclic reductions, every play reaches an absorbing state within the number of states, so reachability values can be computed over a finite horizon. The encoded hardness construction fixes precision at two bits and represents its power-of-two coefficients exactly. Precision is part of the input, so this family suffices for the reduction. The translation to mean payoff pays on entry to a target and keeps the target absorbing.

**Simple games.** The revised notion of a simple game is `ReachabilityGame.IsSimpleArena`, with `Game.IsSimpleArena` for the reward-bearing translation, in [SimpleReachability.lean](FMS/Defs/SimpleReachability.lean). It requires one or two players, turn-based moves, an acyclic support graph apart from absorbing self-loops, an initial move uniform over a set of size `2^i` whose signals (and rewards) are functions of the sampled state, and Dirac moves elsewhere. Zero-sum is not part of the predicate: the reachability statements use one target with opposite objectives, and the mean-payoff translation is stated to be zero-sum separately. The paddings are `dyadicSize d = 2^⌈log₂ d⌉`, repeating the first clause for Theorem 3.4 and adding unused variables for Theorem 3.5. The statements quantify over the original instance and pad inside, so the decision refers to the original formula. The revised game of Theorem 3.5 is `SimpleIrredundant.game`. Its proofs transfer the value bounds from the auxiliary game `irGame` by averaging over the hidden sample `r`, which no signal reveals. The sample `r = 1` of the paper is Lean's `0 : Fin (2m)`.

**Weighted Emerson–Lei conditions.** A condition is a list of pairs `(wᵢ, φᵢ)` with `wᵢ : ℚ` ([WeightedEL.lean](FMS/Defs/Applications/WeightedEL.lean)). The atoms of the formulas are reward *values*, so a condition means the same in every game and every encoding, and an atom that is not a reward value is false. The size of a condition charges the binary length of every weight and atom and every formula node. The bounds of the transfers are polynomial in the input size plus the sizes of the conditions. The bound `C` of the approximate transfer is `weightBound = max 1 ⌈∑ᵢ |wᵢ|⌉`, taken after the normalisation for `ε ≥ 1/2`, which divides the weights. The tail-chain evaluator therefore takes `C` as a parameter (`TailSearch.ImplementsC`). The earlier evaluator, whose precision assumed values bounded by the largest absolute reward, is the instance with that reward bound in place of `C`. The threshold statements read only player 1's condition and have no zero-sum premise, because `Game.IsZeroSum` (opposite rewards) does not express that two conditions are complementary.

**Perfect information and the initial signal.** `Game.IsPerfectInformation` constrains only stages `i > 0`. Each player's signal then identifies the preceding joint action, reward vector and current state. For §8 the paper additionally assumes that all players receive the same initial signal, that it reveals the initial state and that it differs from every later signal. Together these conditions imply `Game.SignalRevealsPublicObservation`: a player can recover the state and the entire signal vector from their own signal, including at the start. This premise appears in Corollaries 8.2, 8.3 (search), 8.7 and 8.8 and Theorem 8.4 (search). Corollary 8.6 handles the initial observation by constructing a fresh signal in the absorbing game. [Game definition](FMS/Defs/Game.lean) · [Public observation](FMS/Defs/Applications/Public.lean)

**Public and absorbing games.** The public-memory expansion pads the players' mode requests to a shared alphabet. Each signal encodes the public state, signals and modes. The paper counts reachable states of the expansion. The sentence and searches quantify over fixed initial mode vectors, and a deviator can choose its own initial mode. The survival game records the last entry and tracks survival flags in the chain, hidden from strategies. Corollary 8.3 specialises the search of Theorem 8.4 to a memory bound of `2^k` and zero initial approximation error. In Corollary 8.5 a separate bridge identifies equilibria of the encoded mean-payoff game with those of the quitting game. In Corollary 8.6 continuation edges retain their original rewards. Almost-sure absorption makes the absorbing loop determine the mean payoff.

## Paper results and Lean declarations

Results are cited by their numbering in version 2 of the arXiv preprint (`paper.pdf`), which the revision keeps, and proof names are taken from the axiom audit. Statement names are relative to `FMS.Statements`. Each row pairs a proposition with its proof, including the unnumbered steps used by the numbered results. [RESULTS.md](RESULTS.md) lists the same results with the files that prove them.

### §2. Model and play semantics

| Paper result | Lean statement | Lean proof |
|---|---|---|
| §2 play measures | `mixed_playMeasure_eq_stmt` | `FMS.Sec2.mixed_playMeasure_eq` |
|  | `realises_toHistoryStrategy_stmt` | `FMS.Sec2.realises_toHistoryStrategy` |
|  | `realisedBounded_iff_playEquivalent_stmt` | `FMS.Sec2.realisedBounded_iff_playEquivalent` |
|  | `playMeasure_eq_of_playEquivalentAt_stmt` | `FMS.Sec2.playMeasure_eq_of_playEquivalentAt` |
|  | `play_payoff_eq_payoff_stmt` | `FMS.Sec2.play_payoff_eq_payoff` |
|  | `play_ae_tendsto_stmt` | `FMS.Sec2.play_ae_tendsto` |
|  | `payoff_eq_of_playMeasure_eq_stmt` | `FMS.Sec2.payoff_eq_of_playMeasure_eq` |
|  | `play_zero_sum_objectives_ae_stmt` | `FMS.Sec2.play_zero_sum_objectives_ae` |
|  | `play_zero_sum_expectedObjective_eq_payoff_stmt` | `FMS.Sec2.play_zero_sum_expectedObjective_eq_payoff` |
|  | `isEpsNashBounded_iff_play_stmt` | `FMS.Sec2.isEpsNashBounded_iff_play` |
|  | `exists_isEpsNashBounded_iff_play_stmt` | `FMS.Sec2.exists_isEpsNashBounded_iff_play` |
|  | `isEpsNashBounded_iff_zeroSumPlay_stmt` | `FMS.Sec2.isEpsNashBounded_iff_zeroSumPlay` |
|  | `exists_isEpsNashBounded_iff_zeroSumPlay_stmt` | `FMS.Sec2.exists_isEpsNashBounded_iff_zeroSumPlay` |
|  | `epsAchievesWrt_bounded_iff_play_stmt` | `FMS.Sec2.epsAchievesWrt_bounded_iff_play` |
|  | `exists_epsAchievesWrt_bounded_iff_play_stmt` | `FMS.Sec2.exists_epsAchievesWrt_bounded_iff_play` |
| §2 mean payoff | `mpr_integrable_stmt` | `FMS.Sec2.mpr_integrable` |
|  | `mpr_ae_limit_stmt` | `FMS.Sec2.mpr_ae_limit` |
|  | `payoff_zero_sum_stmt` | `FMS.Sec2.payoff_zero_sum` |
|  | `expectedMPR_mem_Icc_stmt` | `FMS.Sec2.expectedMPR_mem_Icc` |

### §3. Main results

| Paper result | Lean statement | Lean proof |
|---|---|---|
| Theorem 3.2 | `theorem_3_2_nash_stmt` | `FMS.Sec6.theorem_3_2_nash` |
|  | `theorem_3_2_achieve_stmt` | `FMS.Sec6.theorem_3_2_achieve` |
| Theorem 3.3 | `theorem_3_3_nash_stmt` | `FMS.Sec7.theorem_3_3_nash` |
|  | `theorem_3_3_achieve_stmt` | `FMS.Sec7.theorem_3_3_achieve` |
| Theorem 3.4 | `theorem_3_4_padded_simple_stmt` | `FMS.Sec4.theorem_3_4_padded_simple` |
|  | `theorem_3_4_dyadic_simple_stmt` | `FMS.Sec4.theorem_3_4_dyadic_simple` |
| Theorem 3.4, unpadded construction | `theorem_3_4_thresholds_stmt` | `FMS.Sec4.theorem_3_4_thresholds` |
|  | `theorem_3_4_promise_stmt` | `FMS.Sec4.theorem_3_4_promise` |
|  | `theorem_3_4_1_stmt` | `FMS.Sec4.theorem_3_4_1` |
|  | `theorem_3_4_2_stmt` | `FMS.Sec4.theorem_3_4_2` |
|  | `theorem_3_4_memoryless_stmt` | `FMS.Sec4.theorem_3_4_memoryless` |
| Theorem 3.5 | `theorem_3_5_simple_stmt` | `FMS.SimpleIrredundant.theorem_3_5_simple` |
|  | `theorem_3_5_simple_encoded_stmt` | `FMS.SimpleIrredundant.theorem_3_5_simple_encoded` |
| Corollary 3.6 | `corollary_3_6_simple_stmt` | `FMS.SimpleIrredundant.corollary_3_6_simple` |
|  | `corollary_3_6_stmt` | `FMS.Sec4.corollary_3_6` |
|  | `corollary_3_6_search_stmt` | `FMS.Sec4.corollary_3_6_search` |
|  | `toZeroSumMeanPayoff_playPayoff_eq_reachProb_stmt` | `FMS.Sec4.toZeroSumMeanPayoff_playPayoff_eq_reachProb` |
|  | `toZeroSumMeanPayoff_payoff_eq_reachProb_stmt` | `FMS.Sec4.toZeroSumMeanPayoff_payoff_eq_reachProb` |
|  | `toZeroSumMeanPayoff_epsAchieves_iff_stmt` | `FMS.Sec4.toZeroSumMeanPayoff_epsAchieves_iff` |
|  | `corollary_3_6_size_stmt` | `FMS.Sec4.corollary_3_6_size` |

### §4. Lower-bound constructions

| Paper result | Lean statement | Lean proof |
|---|---|---|
| Lemma 4.1 | `lemma_4_1_stmt` | `FMS.Sec4.lemma_4_1` |
| §4.2 probability after `g` | `simple_irredundant_after_g_stmt` | `FMS.SimpleIrredundant.after_g` |

### §5. Markov-chain values

| Paper result | Lean statement | Lean proof |
|---|---|---|
| Example 5.1 | `valueQ_eq_stmt` | `FMS.Sec5.valueQ_eq` |
|  | `running_example_value_stmt` | `FMS.Sec5.running_example_value` |
| Lemma 5.3 | `lemma_5_3_stmt` | `FMS.Sec5.lemma_5_3` |
| §5.3 procedure | `procedureWithOrder_value_stmt` | `FMS.Sec5.procedureWithOrder_value` |
|  | `procedure_value_stmt` | `FMS.Sec5.procedure_value` |
| Lemma 5.6 | `lemma_5_6_stmt` | `FMS.Sec5.lemma_5_6` |
| Lemma 5.7 | `lemma_5_7_stmt` | `FMS.Sec5.lemma_5_7` |
| Lemma 5.10 | `lemma_5_10_stmt` | `FMS.Sec5.lemma_5_10` |
| Lemma 5.13 | `lemma_5_13_stmt` | `FMS.Sec5.lemma_5_13` |

### §6. Exact real formulae

| Paper result | Lean statement | Lean proof |
|---|---|---|
| §6 constants | `exFO_constants_stmt` | `FMS.Sec6.exFO_constants` |
|  | `exFO_constants_size_stmt` | `FMS.Sec6.exFO_constants_size` |
| Lemma 6.1 | `lemma_6_1_stmt` | `FMS.Sec6.lemma_6_1` |
|  | `lemma_6_1_profile_stmt` | `FMS.Sec6.lemma_6_1_profile` |
|  | `lemma_6_1_size_stmt` | `FMS.Sec6.lemma_6_1_size` |
| Lemma 6.3 | `lemma_6_3_stmt` | `FMS.Sec6.lemma_6_3` |
|  | `lemma_6_3_size_stmt` | `FMS.Sec6.lemma_6_3_size` |
| Lemma 6.4 | `lemma_6_4_nash_stmt` | `FMS.Sec6.lemma_6_4_nash` |
|  | `lemma_6_4_achieve_stmt` | `FMS.Sec6.lemma_6_4_achieve` |
|  | `lemma_6_4_size_stmt` | `FMS.Sec6.lemma_6_4_size` |
|  | `lemma_6_4_depth_stmt` | `FMS.Sec6.lemma_6_4_depth` |
| Lemma 6.5 | `lemma_6_5_stmt` | `FMS.Sec6.lemma_6_5` |

### §7. Approximation

| Paper result | Lean statement | Lean proof |
|---|---|---|
| §7 evaluator | `approx_evaluator_exists_stmt` | `FMS.Sec7.approx_evaluator_exists` |
|  | `approx_evaluator_sound_stmt` | `FMS.Sec7.approx_evaluator_sound` |
| Lemma 7.2 | `lemma_7_2_nash_stmt` | `FMS.Sec7.lemma_7_2_nash` |
|  | `lemma_7_2_achieve_stmt` | `FMS.Sec7.lemma_7_2_achieve` |
| Lemma 7.3 | `lemma_7_3_stmt` | `FMS.Sec7.lemma_7_3` |
| Claim 7.4 | `claim_7_4_stmt` | `FMS.Sec7.claim_7_4` |
| Lemma 7.5 | `lemma_7_5_nash_stmt` | `FMS.Sec7.lemma_7_5_nash` |
|  | `lemma_7_5_achieve_stmt` | `FMS.Sec7.lemma_7_5_achieve` |
| Lemma 7.6 | `lemma_7_6_stmt` | `FMS.Sec7.lemma_7_6` |
| Proposition 7.7 | `proposition_7_7_1_stmt` | `FMS.Sec7.proposition_7_7_1` |
|  | `proposition_7_7_2_stmt` | `FMS.Sec7.proposition_7_7_2` |
|  | `proposition_7_7_3_stmt` | `FMS.Sec7.proposition_7_7_3` |
|  | `proposition_7_7_4_stmt` | `FMS.Sec7.proposition_7_7_4` |
| Lemma 7.8 | `lemma_7_8_1_stmt` | `FMS.Sec7.lemma_7_8_1` |
|  | `lemma_7_8_2_stmt` | `FMS.Sec7.lemma_7_8_2` |
| Lemma 7.9 | `lemma_7_9_stmt` | `FMS.Sec7.lemma_7_9` |
| Lemma 7.10 | `lemma_7_10_stmt` | `FMS.Sec7.lemma_7_10` |
| Lemma 7.11 | `lemma_7_11_stmt` | `FMS.Sec7.lemma_7_11` |
| Lemma 7.12 | `lemma_7_12_stmt` | `FMS.Sec7.lemma_7_12` |
| Lemma 7.13 | `lemma_7_13_stmt` | `FMS.Sec7.lemma_7_13` |
| Lemma 7.14 | `lemma_7_14_stmt` | `FMS.Sec7.lemma_7_14` |
| Lemma 7.15 | `lemma_7_15_nash_stmt` | `FMS.Sec7.lemma_7_15_nash` |
|  | `lemma_7_15_achieve_stmt` | `FMS.Sec7.lemma_7_15_achieve` |

### §8. Applications

| Paper result | Lean statement | Lean proof |
|---|---|---|
| §8.1 weighted Emerson–Lei conditions | `wel_payoff_eq_play_stmt` | `FMS.Sec8.wel_payoff_eq_play` |
|  | `wel_payoff_formula_stmt` | `FMS.Sec8.wel_payoff_formula` |
|  | `wel_transfer_exact_nash_stmt` | `FMS.Sec8.wel_transfer_exact_nash` |
|  | `wel_transfer_exact_achieve_stmt` | `FMS.Sec8.wel_transfer_exact_achieve` |
|  | `wel_transfer_approx_nash_stmt` | `FMS.Sec8.wel_transfer_approx_nash` |
|  | `wel_transfer_approx_achieve_stmt` | `FMS.Sec8.wel_transfer_approx_achieve` |
| §8 tail objectives, payoffs on plays | `liminf_payoff_eq_play_stmt` | `FMS.Sec8.liminf_payoff_eq_play` |
|  | `limsup_payoff_eq_play_stmt` | `FMS.Sec8.limsup_payoff_eq_play` |
|  | `parity_payoff_eq_play_stmt` | `FMS.Sec8.parity_payoff_eq_play` |
| Lemma 8.1 | `lemma_8_1_stmt` | `FMS.Sec8.lemma_8_1` |
| Corollary 8.2 | `corollary_8_2_exact_stmt` | `FMS.Sec8.corollary_8_2_exact` |
|  | `corollary_8_2_exact_sample_stmt` | `FMS.Sec8.corollary_8_2_exact_sample` |
|  | `corollary_8_2_approx_stmt` | `FMS.Sec8.corollary_8_2_approx` |
| Corollary 8.3 | `corollary_8_3_exists_stmt` | `FMS.Sec8.corollary_8_3_exists` |
|  | `corollary_8_3_search_stmt` | `FMS.Sec8.corollary_8_3_search` |
| Theorem 8.4 | `theorem_8_4_deviations_stmt` | `FMS.Sec8.theorem_8_4_deviations` |
|  | `theorem_8_4_stmt` | `FMS.Sec8.theorem_8_4` |
| Corollary 8.5 | `corollary_8_5_witness_stmt` | `FMS.Sec8.corollary_8_5_witness` |
|  | `corollary_8_5_stmt` | `FMS.Sec8.corollary_8_5` |
|  | `corollary_8_5_bridge_stmt` | `FMS.Sec8.corollary_8_5_bridge` |
| Corollary 8.6 | `corollary_8_6_stmt` | `FMS.Sec8.ZeroSum.corollary_8_6` |
| Corollary 8.7 | `corollary_8_7_exact_stmt` | `FMS.Sec8.MemorylessExact.corollary_8_7_exact` |
|  | `corollary_8_7_exact_sample_stmt` | `FMS.Sec8.MemorylessExact.corollary_8_7_exact_sample` |
|  | `corollary_8_7_approx_stmt` | `FMS.Sec8.ZeroSum.corollary_8_7_approx` |
| Corollary 8.8 | `corollary_8_8_stmt` | `FMS.Sec8.Liminf.corollary_8_8` |

Corollary 8.8 instantiates the weighted Emerson–Lei threshold search of §8.1 at memory bound
one. The weighted liminf condition agrees with the liminf payoff, and its component-value
identity connects the weighted evaluator to the frozen `TailSearch.Implements` relation.
[CzsLiminf.lean](FMS/Sec8/CzsLiminf.lean) · [WeightedELLiminf.lean](FMS/Sec8/WeightedELLiminf.lean)

### Numbered definitions

Definitions give meaning to the propositions above. They have Lean declarations of their own and are excluded from the proof count. Names in this table are relative to `FMS`.

| Paper | Lean definition |
|---|---|---|
| Equation (1) | `MarkovChain.MPR` |
| Definition 3.1 | `Game.IsEpsNashWrt`, `Game.EpsAchievesWrt` |
| Definition 5.2 | `MarkovChain.expectedCycleReward`, `MarkovChain.expectedCycleDuration`, `MarkovChain.cycleRatio` |
| Definition 5.5 | `MarkovChain.IsSummary` |
| Definition 5.8 | `MarkovChain.eliminateState` |
| Definition 5.11 | `MarkovChain.eliminateLoop` |
| Definition 7.1 | `FMStrategy.IsUBitRepresented`, `FMProfile.IsUBitRepresented` |

## Checking the main theorems

Lean checks a proof when it compiles it. If `lake build` finishes without errors, Lean's kernel has accepted every proof in the project. Two further questions remain for a reader:
- whether any proof is left open (`sorry`) or rests on an added axiom;
- whether the formal statements say what the paper says.

`#print axioms` answers the first. [scripts/MainTheorems.lean](scripts/MainTheorems.lean) prints the axioms used by the proofs of the results of Section 3 of the paper and of their transfer to weighted Emerson–Lei conditions in Section 8.1. With [elan](https://github.com/leanprover/elan) installed, run from the directory containing this README:

```sh
lake exe cache get                        # Mathlib build files, about 7 GB
lake build                                # compiles and checks every proof
lake env lean scripts/MainTheorems.lean   # axioms of the Section 3 results
```

Every line of the output should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. An open proof would show `sorryAx`. Results that rely on theorems from the literature take them as explicit arguments, so they appear in the type of the theorem and not as axioms; see [External hypotheses](#external-hypotheses).

For the second question, the statements are in [FMS/Statements/Main.lean](FMS/Statements/Main.lean) for Section 3, and under [FMS/Statements/](FMS/Statements/) for the other sections. Each docstring quotes the paper's statement. The sections below describe the full gate and the independent checks that the continuous integration runs on every push.

## Build and check

Install [elan](https://github.com/leanprover/elan) and put its binaries on your path. The project selects Lean and Mathlib v4.36.0. From the directory containing this README, the first command downloads Mathlib build artefacts for a fresh checkout.

```sh
lake exe cache get
lake build
scripts/check.sh
```

The full check verifies that the root module imports every module under `FMS/`, runs the build, scans for `axiom` declarations and checks the restrictions on `sorry`. The current list of permitted proof placeholders is empty. For each frozen proposition it compares a hash of the source block, including the statement docstring, and a fingerprint of the elaborated declaration and its transitive local definitions against [FROZEN](FMS/Statements/FROZEN).

The axiom audit collects the axioms used by each proof concluding in a statement name. It checks the permitted axioms and the provenance of any explicit premises. An `AUDIT` line reports the theorem, the short statement name, whether the proof uses `sorryAx`, the axioms and the external arguments. A theorem taking another paper statement as an argument is reported as `INTERMEDIATE`. Only final proofs count towards the total. For this version the 110 distinct names on the `AUDIT` lines cover the frozen list exactly, and every line reports `sorry=false`.

## Independent checks

The checks above run inside the project's own Lean environment. Two further checks, in a separate CI job, do not rely on any output of project code. The CI workflow runs only when triggered manually; the `independent` input selects these checks.

```sh
scripts/kernel-replay.sh
(cd tools/fms-audit && lake build)
lake env tools/fms-audit/.lake/build/bin/fms-audit FMS/Statements/FROZEN
```

The kernel replay runs `leanchecker --fresh FMS`, distributed with the Lean toolchain. It reads the `.olean` files without running initializers and re-checks every declaration in the import closure of `FMS`, including the parts of Mathlib and Lean core that it uses, with the Lean kernel, starting from an empty environment. A proof added by metaprogramming with the kernel check disabled is rejected. The kernel itself is trusted. `scripts/kernel-replay.sh --modules` is a faster local variant that re-checks only the project's own modules.

The standalone audit is a separate Lean program that does not link any code of this project. It loads the `.olean` files without running `initialize` blocks or reading environment extensions and computes the axiom closure of every theorem that concludes a frozen proposition. It fails unless each frozen proposition has such a theorem whose premises are all structures from [FMS/Hypotheses.lean](FMS/Hypotheses.lean), every such theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and no module of the project declares an axiom. It does not type-check proofs, which the kernel replay does, and it does not judge whether a proposition matches the paper, which rests on review of each statement against the paper, protected afterwards by the frozen fingerprints.

## Directory layout

| Path | Contents |
|---|---|
| [FMS.lean](FMS.lean) | Root module importing the formalisation |
| [FMS/Defs/](FMS/Defs/) | Games, strategies, measures, Markov chains, formulae and input encodings |
| [FMS/Defs/Applications/](FMS/Defs/Applications/) | Public and zero-sum games, tail objectives and the constructions for §8 |
| [FMS/Statements/](FMS/Statements/) | Propositions with their paper references and the frozen statement manifest |
| [FMS/Hypotheses.lean](FMS/Hypotheses.lean) | Statements and sources of the external mathematical results |
| `FMS/Sec2/`, `FMS/Sec4/` through `FMS/Sec8/` | Proofs and supporting lemmas |
| [scripts/](scripts/) | Build and audit driver, source scanner, statement hashing and kernel replay |
| [tools/fms-audit/](tools/fms-audit/) | Standalone axiom and statement audit |
| [RESULTS.md](RESULTS.md) | Index of paper results, Lean statements and proofs |
| [paper.pdf](paper.pdf) | The paper, in the version whose numbering the repository cites |

## Use of generative AI

The research presented in the paper did not use any AI tools and is the sole responsibility of its authors.

This Lean formalisation of the paper was created afterwards with generative-AI tools. The Lean code, the statement docstrings and this README were written by generative-AI agents. The authors of the paper planned the work, set the conventions, decided design questions and questions of fidelity to the paper, and supervised the agents. Once the checks and reviews below had passed, an orchestrating agent merged most changes, under a standing instruction from the authors. The authors revised the paper in response to the findings of the formalisation.

Correctness does not rest on trust in the agents. Lean's kernel checks every proof (see [Independent checks](#independent-checks)). Whether a formal statement says what the paper says rests on review. Before it was frozen, each statement was compared with the paper by a different model from the one that wrote it. The frozen fingerprints then rule out unreviewed later changes.

Three tools were used:
- Claude Code (Anthropic), with the models `Claude Opus 5.5` and `Claude Sonnet 5.5`;
- the Codex CLI (OpenAI), with the models `gpt-6.2-astra`, `gpt-6.2-sol` and `gpt-6.1-terra`;
- the GitHub Copilot CLI, with the model `Claude Sonnet 5.5`, as a second reviewer of the definitions and statements for the revision of the paper.

| Contribution | Tool and model |
|---|---|
| Orchestration: splitting the work into tasks, assigning them to agents, merging | Claude Code, Claude Opus 5.5 |
| Definitions | Claude Code, Claude Opus 5.5: the model (games, strategies, Markov chains, solution concepts), the encodings of Sections 4 and 8, and weighted Emerson–Lei conditions. Codex CLI: reachability games, the elimination procedure, first-order formulae over the reals, floating-point representations, the approximation search, play measures, the applications, and simple games with their padded reductions |
| External hypotheses, with their sources | Codex CLI |
| Formal statements | Claude Code, Claude Opus 5.5: most, including the weighted Emerson–Lei transfers. Codex CLI: Theorem 3.2, the play-measure bridge, and the statements for simple games |
| Review of each statement against the paper | Codex CLI: statements written by Claude. Claude Code, Claude Sonnet 5.5: definitions and hypotheses written by Codex, and statements written while Codex was unavailable. Claude Code, Claude Sonnet 5.5: the statements for simple games, with the GitHub Copilot CLI (Claude Sonnet 5.5) as a second reviewer |
| Proofs | Claude Code, Claude Opus 5.5: most. Codex CLI: parts of Section 8, the weighted Emerson–Lei transfers and the results for simple games |
| Audits of the proof status | Claude Code, Claude Sonnet 5.5 |
| Review of the checking scripts | Codex CLI |
| Proof simplification | Codex CLI |
| This README | Claude Code, Claude Opus 5.5, revised with the Codex CLI |
