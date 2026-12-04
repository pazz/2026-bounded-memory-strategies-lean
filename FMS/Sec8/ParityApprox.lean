module

public import FMS.Sec8.TailApprox
public import FMS.Sec8.ParityExact
public import FMS.Sec8.TailFormula

/-!
# Theorem 3.3 for parity objectives: final theorems

`parity_transfer_approx_nash` and `parity_transfer_approx_achieve`: the intermediate theorems of
`FMS/Sec8/TailApprox.lean` with the proved `tail_payoff_formula` (`FMS/Sec8/TailFormula.lean`)
and exact parity transfers (`FMS/Sec8/ParityExact.lean`). The BPR hypotheses stay explicit
arguments, as for Theorem 3.3 (`FMS/Sec7/Final.lean`).
-/

@[expose] public section

namespace FMS.Sec8

theorem parity_transfer_approx_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.parity_transfer_approx_nash_stmt :=
  parity_transfer_approx_nash_of hQE hS tail_payoff_formula parity_transfer_exact_nash

theorem parity_transfer_approx_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.parity_transfer_approx_achieve_stmt :=
  parity_transfer_approx_achieve_of hQE hS tail_payoff_formula parity_transfer_exact_achieve

end FMS.Sec8

end
