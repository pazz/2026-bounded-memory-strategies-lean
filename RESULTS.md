# Paper results and their Lean statements

This table maps the results of

> Sougata Bose, Rasmus Ibsen-Jensen and Patrick Totzke, "Bounded-Memory Strategies in Partial-Information Games", arXiv:2405.09406v2.

to the frozen Lean statements (`FMS.Statements.<name>`, in `FMS/Statements/`) and the files that prove them. Numbers are those of the published version. A statement name ending in `_stmt` is a `Prop`; its proof is the theorem of the same name without the suffix. Results the paper states without a number are listed by the section that contains them.

## Results

| Paper | Lean statements | Proof files |
|---|---|---|
| Equation (1) (definition) | — | `FMS/Defs/MarkovChain.lean`, `FMS/Defs/MeanPayoff.lean` |
| unnumbered, Section 2 (definition) | — | `FMS/Defs/Game.lean`, `FMS/Defs/Strategy.lean` |
| Definition 3.1 (definition) | — | `FMS/Defs/Induced.lean`, `FMS/Defs/Solution.lean` |
| unnumbered, Section 2, Section 3, Section 7.3 | `mixed_playMeasure_eq_stmt`, `realises_toHistoryStrategy_stmt`, `realisedBounded_iff_playEquivalent_stmt`, `playMeasure_eq_of_playEquivalentAt_stmt`, `play_payoff_eq_payoff_stmt`, `play_ae_tendsto_stmt`, `payoff_eq_of_playMeasure_eq_stmt`, `play_zero_sum_objectives_ae_stmt`, `play_zero_sum_expectedObjective_eq_payoff_stmt`, `isEpsNashBounded_iff_play_stmt`, `exists_isEpsNashBounded_iff_play_stmt`, `isEpsNashBounded_iff_zeroSumPlay_stmt`, `exists_isEpsNashBounded_iff_zeroSumPlay_stmt`, `epsAchievesWrt_bounded_iff_play_stmt`, `exists_epsAchievesWrt_bounded_iff_play_stmt` | `FMS/Sec2/PlayTraj.lean`, `FMS/Sec2/PlayRealise.lean`, `FMS/Sec2/PlayChain.lean`, `FMS/Sec2/PlayReward.lean`, `FMS/Sec2/PlayTransfer.lean` |
| unnumbered, Section 2 | `mpr_integrable_stmt`, `mpr_ae_limit_stmt`, `payoff_zero_sum_stmt`, `expectedMPR_mem_Icc_stmt` | `FMS/Sec2/RunMeasure.lean`, `FMS/Sec2/Ergodic.lean`, `FMS/Sec2/MeanPayoff.lean` |
| Definition 5.2 (definition) | — | `FMS/Defs/Summary.lean` |
| Lemma 5.3 | `lemma_5_3_stmt` | `FMS/Sec2/Cycles.lean`, `FMS/Sec5/CycleValues.lean` |
| Definition 5.5 (definition) | — | `FMS/Defs/Summary.lean` |
| Lemma 5.6 | `lemma_5_6_stmt` | `FMS/Sec2/Decompose.lean`, `FMS/Sec5/Summary.lean` |
| Lemma 5.7 | `lemma_5_7_stmt` | `FMS/Sec2/Reach.lean`, `FMS/Sec5/EdgeCollapse.lean` |
| Definition 5.8 (definition) | — | `FMS/Defs/Elimination.lean` |
| Lemma 5.10 | `lemma_5_10_stmt` | `FMS/Sec5/StateElim.lean` |
| Definition 5.11 (definition) | — | `FMS/Defs/Elimination.lean` |
| Lemma 5.13 | `lemma_5_13_stmt` | `FMS/Sec5/LoopElim.lean` |
| unnumbered, Section 5.3 | `procedureWithOrder_value_stmt`, `procedure_value_stmt` | `FMS/Sec5/Procedure.lean` |
| Example 5.1 | `valueQ_eq_stmt`, `running_example_value_stmt` | `FMS/Sec5/Procedure.lean` |
| unnumbered, Section 6 (definition) | — | `FMS/Defs/FOR.lean`, `FMS/Defs/FORClear.lean` |
| Lemma 6.1 | `lemma_6_1_stmt`, `lemma_6_1_profile_stmt`, `lemma_6_1_size_stmt` | `FMS/Sec6/Strategy.lean` |
| unnumbered, Section 6 | `exFO_constants_stmt`, `exFO_constants_size_stmt` | `FMS/Sec6/Constants.lean` |
| Lemma 6.3 | `lemma_6_3_stmt`, `lemma_6_3_size_stmt` | `FMS/Sec6/Elimination.lean`, `FMS/Sec6/ElimSize.lean` |
| Lemma 6.4 | `lemma_6_4_nash_stmt`, `lemma_6_4_achieve_stmt`, `lemma_6_4_size_stmt`, `lemma_6_4_depth_stmt` | `FMS/Sec6/Sentences.lean`, `FMS/Sec6/NashSentence.lean`, `FMS/Sec6/ThresholdSentence.lean`, `FMS/Sec6/SentenceSize.lean`, `FMS/Sec6/ChainTransport.lean`, `FMS/Sec6/Padding.lean` |
| Lemma 6.5 | `lemma_6_5_stmt` | `FMS/Sec6/Witness.lean` |
| Theorem 3.2 | `theorem_3_2_nash_stmt`, `theorem_3_2_achieve_stmt` | `FMS/Sec6/Main.lean` |
| Definition 7.1 (definition) | — | `FMS/Defs/Floats.lean`, `FMS/Defs/ANR.lean`, `FMS/Defs/Induced.lean` |
| Proposition 7.7 | `proposition_7_7_1_stmt`, `proposition_7_7_2_stmt`, `proposition_7_7_3_stmt`, `proposition_7_7_4_stmt` | `FMS/Sec7/Floats.lean` |
| Lemma 7.8 | `lemma_7_8_1_stmt`, `lemma_7_8_2_stmt` | `FMS/Sec7/Floats.lean` |
| Lemma 7.2 | `lemma_7_2_nash_stmt`, `lemma_7_2_achieve_stmt` | `FMS/Sec7/SmallProbs.lean` |
| Lemma 7.5 | `lemma_7_5_nash_stmt`, `lemma_7_5_achieve_stmt` | `FMS/Sec7/SmallCandidates.lean` |
| Lemma 7.6 | `lemma_7_6_stmt` | `FMS/Sec7/BestResponse.lean`, `FMS/Sec7/BestResponseCoef.lean`, `FMS/Sec7/BestResponseFormula.lean` |
| Lemma 7.3 | `lemma_7_3_stmt` | `FMS/Sec7/Solan.lean` |
| Claim 7.4 | `claim_7_4_stmt` | `FMS/Sec7/TranDiff.lean` |
| Lemma 7.9 | `lemma_7_9_stmt` | `FMS/Sec7/SolanOriginal.lean` |
| Lemma 7.10 | `lemma_7_10_stmt` | `FMS/Sec7/ApproxState.lean`, `FMS/Sec7/ApproxElimCommon.lean` |
| Lemma 7.11 | `lemma_7_11_stmt` | `FMS/Sec7/ApproxLoop.lean`, `FMS/Sec7/ApproxElimCommon.lean` |
| Lemma 7.12 | `lemma_7_12_stmt` | `FMS/Sec7/WorkingANR.lean` |
| Lemma 7.13 | `lemma_7_13_stmt` | `FMS/Sec7/ApproxMC.lean` |
| Lemma 7.14 | `lemma_7_14_stmt` | `FMS/Sec7/InducedInput.lean` |
| Lemma 7.15 | `approx_evaluator_exists_stmt`, `approx_evaluator_sound_stmt`, `lemma_7_15_nash_stmt`, `lemma_7_15_achieve_stmt` | `FMS/Sec7/Evaluator.lean`, `FMS/Sec7/ApproxCorrect.lean`, `FMS/Sec7/Final.lean` |
| Theorem 3.3 | `theorem_3_3_nash_stmt`, `theorem_3_3_achieve_stmt` | `FMS/Sec7/MainTwo.lean`, `FMS/Sec7/Final.lean` |
| unnumbered, Sections 2–4 (definition) | — | `FMS/Defs/ReachabilityExamples.lean` |
| Lemma 4.1 | `lemma_4_1_stmt` | `FMS/Sec4/OnePlayer.lean` |
| Theorem 3.4 | `theorem_3_4_thresholds_stmt`, `theorem_3_4_simple_stmt`, `theorem_3_4_promise_stmt`, `theorem_3_4_1_stmt`, `theorem_3_4_2_stmt`, `theorem_3_4_memoryless_stmt` | `FMS/Sec4/OnePlayer.lean` |
| Lemma 4.2 | `lemma_4_2_pos_stmt`, `lemma_4_2_neg_stmt` | `FMS/Sec4/Irredundant.lean` |
| Theorem 3.5 | `theorem_3_5_thresholds_stmt`, `theorem_3_5_acyclic_stmt`, `theorem_3_5_minimax_stmt`, `theorem_3_5_1_stmt`, `theorem_3_5_2_stmt`, `theorem_3_5_approx_stmt` | `FMS/Sec4/Irredundant.lean` |
| Corollary 3.6 | `corollary_3_6_stmt`, `corollary_3_6_search_stmt`, `toZeroSumMeanPayoff_playPayoff_eq_reachProb_stmt`, `toZeroSumMeanPayoff_payoff_eq_reachProb_stmt`, `toZeroSumMeanPayoff_epsAchieves_iff_stmt`, `corollary_3_6_size_stmt`, `theorem_3_5_encoded_size_stmt`, `theorem_3_5_encoded_stmt` | `FMS/Sec4/Complete.lean`, `FMS/Sec4/CompleteSize.lean`, `FMS/Sec4/CompleteFinal.lean` |
| Lemma 8.1 | `lemma_8_1_stmt` | `FMS/Sec8/Public.lean`, `FMS/Sec8/Observed.lean`, `FMS/Sec8/Traj.lean`, `FMS/Sec8/PublicBridge.lean`, `FMS/Sec8/PublicNash.lean` |
| Corollary 8.2 | `corollary_8_2_exact_stmt`, `corollary_8_2_exact_sample_stmt`, `corollary_8_2_approx_stmt` | `FMS/Sec8/PublicComplexity.lean`, `FMS/Sec8/PublicSentenceProof.lean`, `FMS/Sec8/PublicSentenceSize.lean`, `FMS/Sec8/PublicSearchProof.lean`, `FMS/Sec8/StartFamily.lean` |
| Corollary 8.5 | `corollary_8_5_witness_stmt`, `corollary_8_5_stmt` | `FMS/Sec8/Quitting.lean`, `FMS/Sec8/QuitTransfer.lean`, `FMS/Sec8/PublicComplexity.lean`, `FMS/Sec8/PublicQuitProof.lean` |
| Corollary 8.5 | `corollary_8_5_bridge_stmt` | `FMS/Sec8/QuitBridgeProof.lean` |
| Theorem 8.4 | `theorem_8_4_deviations_stmt`, `theorem_8_4_stmt` | `FMS/Sec8/Safety.lean`, `FMS/Sec8/PublicComplexity.lean`, `FMS/Sec8/PublicSurvivalProof.lean`, `FMS/Sec8/StartFamily.lean` |
| Corollary 8.3 | `corollary_8_3_exists_stmt`, `corollary_8_3_search_stmt` | `FMS/Sec8/StayInSet.lean`, `FMS/Sec8/PublicComplexity.lean` |
| Corollary 8.6 | `corollary_8_6_stmt` | `FMS/Sec8/ZeroSumValue.lean`, `FMS/Sec8/ZeroSumFresh.lean`, `FMS/Sec8/ZeroSumDiscount.lean`, `FMS/Sec8/ZeroSumBits.lean`, `FMS/Sec8/HistoryObserved.lean` |
| Corollary 8.7 | `corollary_8_7_exact_stmt`, `corollary_8_7_exact_sample_stmt`, `corollary_8_7_approx_stmt` | `FMS/Sec8/MemorylessExact.lean`, `FMS/Sec8/MemorylessSample.lean`, `FMS/Sec8/MemorylessShapley.lean`, `FMS/Sec8/MemorylessSentence.lean`, `FMS/Sec8/MemorylessSize.lean`, `FMS/Sec8/Memoryless.lean`, `FMS/Sec8/MDPMin.lean`, `FMS/Sec8/TrajMart.lean`, `FMS/Sec8/MemorylessApprox.lean`, `FMS/Sec8/MemorylessSwap.lean`, `FMS/Sec8/MemorylessOneSided.lean`, `FMS/Sec8/MemorylessValue.lean`, `FMS/Sec8/MemorylessBits.lean` |
| Corollary 8.8 | `corollary_8_8_stmt`, `liminf_payoff_eq_play_stmt`, `limsup_payoff_eq_play_stmt` | `FMS/Sec8/CzsLiminf.lean`, `FMS/Sec8/LiminfSearch.lean`, `FMS/Sec8/LiminfScale.lean`, `FMS/Sec8/LiminfBits.lean`, `FMS/Sec8/LiminfMDP.lean`, `FMS/Sec8/LiminfSecchi.lean` |
| unnumbered, Section 8.1 | `parity_payoff_eq_play_stmt`, `parity_transfer_approx_nash_stmt`, `parity_transfer_approx_achieve_stmt`, `tail_payoff_formula_stmt`, `parity_transfer_exact_nash_stmt`, `parity_transfer_exact_achieve_stmt`, `liminf_transfer_exact_nash_stmt`, `liminf_transfer_exact_achieve_stmt`, `limsup_transfer_exact_nash_stmt`, `limsup_transfer_exact_achieve_stmt` | `FMS/Sec8/Tail.lean`, `FMS/Sec8/TailChain.lean`, `FMS/Sec8/TailFormula.lean`, `FMS/Sec8/TailTransfer.lean`, `FMS/Sec8/TailSize.lean`, `FMS/Sec8/ParityExact.lean`, `FMS/Sec8/ParityApprox.lean`, `FMS/Sec8/TailEvaluator.lean`, `FMS/Sec8/TailSolan.lean`, `FMS/Sec8/TailBlock.lean`, `FMS/Sec8/BlockSentence.lean`, `FMS/Sec8/TailCorrect.lean`, `FMS/Sec8/TailSmallProbs.lean`, `FMS/Sec8/TailCandidates.lean`, `FMS/Sec8/TailBlockSize.lean`, `FMS/Sec8/BlockBestResponse.lean`, `FMS/Sec8/TailBestResponse.lean`, `FMS/Sec8/TailApprox.lean` |
| unnumbered, Section 8.3.3 | `liminf_transfer_approx_nash_stmt`, `liminf_transfer_approx_achieve_stmt`, `limsup_transfer_approx_nash_stmt`, `limsup_transfer_approx_achieve_stmt` | `FMS/Sec8/TailTransferApprox.lean` |

## Definitions

| Paper notion | Paper | Lean | File |
|---|---|---|---|
| `𝒟(X)`, distributions over a finite set | Section 2 | `FMS.Distr` | `FMS/Defs/Distr.lean` |
| Markov chain `(S, P, r, d)`, `d > 0` on edges | Section 5 | `FMS.MarkovChain` | `FMS/Defs/MarkovChain.lean` |
| BSCC, recurrent, transient, absorbing | Section 5 | `MarkovChain.IsBSCC`, `.IsRecurrent`, `.IsTransient`, `.IsAbsorbing` | `FMS/Defs/MarkovChain.lean` |
| runs `S^ω` and their distribution `ℙ^M_s` | Section 5 | `MarkovChain.runMeasure` | `FMS/Defs/MeanPayoff.lean` |
| `MPR(ρ)` | Section 5 | `MarkovChain.MPR` | `FMS/Defs/MeanPayoff.lean` |
| `𝔼^M_s[MPR]` | Section 5 | `MarkovChain.expectedMPR` | `FMS/Defs/MeanPayoff.lean` |
| `k`-player game `(S, A, 𝕊, C, Δ, s₀, 𝐬₀)` | Section 2 | `FMS.Game` | `FMS/Defs/Game.lean` |
| perfect-information, turn-based, zero-sum | Section 2 | `Game.IsPerfectInformation`, `.IsTurnBased`, `.IsZeroSum` | `FMS/Defs/Game.lean` |
| memory implementation `(M, m₀, σ_act, σ_up)` | Section 2 | `FMS.FMStrategy` | `FMS/Defs/Strategy.lean` |
| memoryless, discrete | Section 2 | `FMStrategy.IsMemoryless`, `.IsDiscrete` | `FMS/Defs/Strategy.lean` |
| `𝓑ᵢ(𝐛)`, `𝓑(𝐛)` | Section 3 | `FMS.boundedStrategies`, `FMS.boundedProfiles` | `FMS/Defs/Strategy.lean` |
| `J_σ(𝐦,𝐬;𝐚,𝐦')` | Section 7 | `Game.jointProb` | `FMS/Defs/Induced.lean` |
| induced chain on `(v, 𝐦, 𝐬)` | Section 6 | `Game.InducedState`, `Game.inducedChain`, `Game.initState` | `FMS/Defs/Induced.lean` |
| `𝔼^σ_{s₀,𝐬₀}[𝒪ⱼ]` (finite-memory `σ`, mean payoff) | Section 2 | `Game.payoff` (by definition, see `Hypotheses.lean`) | `FMS/Defs/Induced.lean` |
| ε-NE wrt `𝒜`; ε-achieves `θ` wrt `𝒜` | Section 3 | `Game.IsEpsNashWrt`, `Game.EpsAchievesWrt` | `FMS/Defs/Solution.lean` |

## External results

Each is a `structure` in `FMS/Hypotheses.lean`, whose docstring gives the exact citation. It is either an explicit argument of the proof or a premise of the frozen statement itself.

| Structure | Source | Paper results | How it enters |
|---|---|---|---|
| `QuantifierEliminationBound` | BPR2006 (Basu, Pollack, Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.), Thm 14.16, pp. 550–551 | Theorem 3.3, Corollary 3.6, Lemma 6.5, Lemma 7.2, Lemma 7.5, Lemma 7.6, Lemma 7.15, Corollary 8.2, Corollary 8.6, Corollary 8.7, Corollary 8.8 | explicit argument |
| `SamplePointBound` | BPR2006, Thm 13.11, p. 515, and Alg. 13.2, pp. 514–515 | Theorem 3.3, Corollary 3.6, Lemma 6.5, Lemma 7.2, Lemma 7.5, Lemma 7.6, Lemma 7.15, Corollary 8.2, Corollary 8.6, Corollary 8.7, Corollary 8.8 | explicit argument |
| `BehaviouralMinimax` | Kuhn 1953 (*Extensive games and the problem of information*, Ann. Math. Stud. 28, Thm 4) with von Neumann's minimax theorem, as justified in the docstring | Theorem 3.5 | explicit argument |
| `FiniteAverageMDP` | Puterman 1994, *Markov Decision Processes*, Thms 9.1.4, 9.1.8 | Lemma 8.1, Corollary 8.2, Corollary 8.3, Theorem 8.4, Corollary 8.5, Corollary 8.7 | premise |
| `QuittingContinuationCycle` | Solan, Vieille, *Quitting Games*, Math. Oper. Res. 26(2), 2001, Props 2.2, 2.3 | Corollary 8.5 | premise |
| `QuittingStageToEquilibrium` | Solan, Vieille 2001, Prop 2.4 (§2.5.2, p. 274) | Corollary 8.5 | premise |
| `PersistentSafetyEquilibrium` | Secchi, Sudderth, *Stay-in-a-set games*, Int. J. Game Theory 30, 2002, Remark 3.2 | Corollary 8.3 | premise |
| `ShapleyDiscounted` | Shapley, *Stochastic Games*, PNAS 39(10), 1953, Thms 1, 2 | Corollary 8.6, Corollary 8.7 | premise |
| `MeanDiscountLimit` | Mertens, Neyman, *Stochastic games*, Int. J. Game Theory 10(2), 1981, Thm 4.1 | Corollary 8.6, Corollary 8.7 | premise |
| `GilletteDiscountRate` | Hansen, Koucký, Lauritzen, Miltersen, Tsigaridas, *Exact Algorithms for Solving Stochastic Games*, arXiv:1202.3898v1, Prop 22 via Thm 21 | Corollary 8.6, Corollary 8.7 | premise |
| `LimsupGameValue` | Maitra, Sudderth, *Borel Stochastic Games with Limsup Payoff*, Ann. Probab. 21(2), 1993, Thm 1.1 | Corollary 8.8 | premise (unused by the proof) |
| `SecchiStationaryLimsup` | Secchi, Int. J. Game Theory 27(1), 1998, Thm 4.16, p. 80 | Corollary 8.8 | premise |
| `FiniteLimsupMDP` | Chatterjee, Henzinger, *Probabilistic Systems with LimSup and LimInf Objectives*, LNCS 5489, 2009, Thm 1(2) | Corollary 8.8 | premise |
| `AlgebraicFormulaSampling` | BPR2006, Thms 14.16, 13.11 and Alg. 13.2 (univariate representation of a sample point) | Corollary 8.2, Corollary 8.7 | premise |
