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

-- Section 8.1: weighted Emerson-Lei transfer of Theorems 3.2 and 3.3
#print axioms FMS.Sec8.wel_payoff_eq_play
#print axioms FMS.Sec8.wel_payoff_formula
#print axioms FMS.Sec8.wel_transfer_exact_nash
#print axioms FMS.Sec8.wel_transfer_exact_achieve
#print axioms FMS.Sec8.wel_transfer_approx_nash
#print axioms FMS.Sec8.wel_transfer_approx_achieve

-- Theorem 3.4
#print axioms FMS.Sec4.theorem_3_4_thresholds
#print axioms FMS.Sec4.theorem_3_4_promise
#print axioms FMS.Sec4.theorem_3_4_1
#print axioms FMS.Sec4.theorem_3_4_2
#print axioms FMS.Sec4.theorem_3_4_memoryless
#print axioms FMS.Sec4.theorem_3_4_dyadic_simple
#print axioms FMS.Sec4.theorem_3_4_padded_simple

-- Theorem 3.5
#print axioms FMS.SimpleIrredundant.after_g
#print axioms FMS.SimpleIrredundant.theorem_3_5_simple
#print axioms FMS.SimpleIrredundant.theorem_3_5_simple_encoded

-- Corollary 3.6
#print axioms FMS.Sec4.corollary_3_6
#print axioms FMS.Sec4.corollary_3_6_search
#print axioms FMS.Sec4.corollary_3_6_size
#print axioms FMS.SimpleIrredundant.corollary_3_6_simple
#print axioms FMS.Sec4.toZeroSumMeanPayoff_playPayoff_eq_reachProb
#print axioms FMS.Sec4.toZeroSumMeanPayoff_payoff_eq_reachProb
#print axioms FMS.Sec4.toZeroSumMeanPayoff_epsAchieves_iff
