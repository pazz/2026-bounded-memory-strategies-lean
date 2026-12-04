import FMS

/-!
# Axioms of the Section 3 results

Run from the project root, after `lake build`:

    lake env lean scripts/MainTheorems.lean

Each `#print axioms` line lists the axioms that the proof depends on. Expected for every
theorem: `propext`, `Classical.choice` and `Quot.sound` only; an unfinished proof would add
`sorryAx`. Results from the literature enter as explicit arguments (see `FMS/Hypotheses.lean`)
and so appear in the theorem's type, not here. The statements are in
`FMS/Statements/Main.lean`; `RESULTS.md` lists every result of the paper.
-/

-- Theorem 3.2
#print axioms FMS.Sec6.theorem_3_2_nash
#print axioms FMS.Sec6.theorem_3_2_achieve

-- Theorem 3.3
#print axioms FMS.Sec7.theorem_3_3_nash
#print axioms FMS.Sec7.theorem_3_3_achieve

-- Theorem 3.4
#print axioms FMS.Sec4.theorem_3_4_thresholds
#print axioms FMS.Sec4.theorem_3_4_simple
#print axioms FMS.Sec4.theorem_3_4_promise
#print axioms FMS.Sec4.theorem_3_4_1
#print axioms FMS.Sec4.theorem_3_4_2
#print axioms FMS.Sec4.theorem_3_4_memoryless

-- Theorem 3.5
#print axioms FMS.Sec4.theorem_3_5_thresholds
#print axioms FMS.Sec4.theorem_3_5_acyclic
#print axioms FMS.Sec4.theorem_3_5_minimax
#print axioms FMS.Sec4.theorem_3_5_1
#print axioms FMS.Sec4.theorem_3_5_2
#print axioms FMS.Sec4.theorem_3_5_approx
#print axioms FMS.Sec4.theorem_3_5_encoded_size
#print axioms FMS.Sec4.theorem_3_5_encoded

-- Corollary 3.6
#print axioms FMS.Sec4.corollary_3_6
#print axioms FMS.Sec4.corollary_3_6_search
#print axioms FMS.Sec4.corollary_3_6_size
#print axioms FMS.Sec4.toZeroSumMeanPayoff_playPayoff_eq_reachProb
#print axioms FMS.Sec4.toZeroSumMeanPayoff_payoff_eq_reachProb
#print axioms FMS.Sec4.toZeroSumMeanPayoff_epsAchieves_iff
