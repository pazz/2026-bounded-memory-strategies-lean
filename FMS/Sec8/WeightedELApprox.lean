module

public import FMS.Sec8.TailApproxAssembly
public import FMS.Sec8.WeightedELCandidates
public import FMS.Statements.Sec8.WeightedELComplexity

@[expose] public section

namespace FMS.Sec8

open FMS.FOR.ExFOR FMS.Statements

private def weightedObjective (k : ℕ) : TailApproxAssembly.Objective k where
  Condition := Fin k → WELCondition
  length := WeightedELCandidates.length
  value game cond j := game.welValue j (cond j)
  bound cond s := ((Finset.univ.sup fun j => ((cond j).scale (1 / s)).weightBound : ℕ) : ℚ)
  bound_nonneg _ _ := Nat.cast_nonneg _
  value_bound := by
    intro states actions signals game cond s _ j l
    change |(cond j).valueQ (game.infLabels j l) / s| ≤ _
    rw [← WELCondition.valueQ_div]
    exact (((cond j).scale (1 / s)).abs_valueQ_le_weightBound _).trans
      (Nat.cast_le.mpr (Finset.le_sup (f := fun i => ((cond i).scale (1 / s)).weightBound)
        (Finset.mem_univ j)))

theorem wel_transfer_approx_nash (hQE : Hypotheses.QuantifierEliminationBound) (hS : Hypotheses.SamplePointBound) :
    wel_transfer_approx_nash_stmt := by
  intro k hk
  have h := TailApproxAssembly.approx_nash (weightedObjective k)
    (WeightedELCandidates.small_candidates_nash hQE hS k hk)
    (WeightedELCandidates.best_response hQE hS k)
  simpa only [TailApproxAssembly.Objective.pay, weightedObjective, Game.welPayoff, Game.welValue,
    WELCondition.valueQ_div] using h

theorem wel_transfer_approx_achieve (hQE : Hypotheses.QuantifierEliminationBound) (hS : Hypotheses.SamplePointBound) :
    wel_transfer_approx_achieve_stmt := by
  unfold wel_transfer_approx_achieve_stmt
  have h := TailApproxAssembly.approx_achieve (weightedObjective 2)
    (WeightedELCandidates.small_candidates_achieve hQE hS)
    (WeightedELCandidates.best_response hQE hS 2)
  simpa only [TailApproxAssembly.Objective.pay, weightedObjective, Game.welPayoff, Game.welValue,
    WELCondition.valueQ_div] using h

end FMS.Sec8

end
