module

public import FMS.Sec7.ApproxMC
public import FMS.Sec7.InducedInput
public import FMS.Sec7.Evaluator
public import FMS.Sec7.ApproxCorrect
public import FMS.Sec7.MainTwo

/-!
# Lemma 7.15 and Theorem 3.3

The six statements of Lemma 7.15 and Theorem 3.3 were first proved as intermediate theorems from the frozen
Lemma 7.13 and 7.14 statements (`FMS/Sec7/{Evaluator,ApproxCorrect,MainTwo}.lean`). Lemmas
7.13 and 7.14 are now proved (`lemma_7_13`, `lemma_7_14`), so this file
instantiates them. The BPR structures enter as explicit arguments, as in `lemma_6_5`.
-/

@[expose] public section

namespace FMS.Sec7

theorem approx_evaluator_exists : Statements.approx_evaluator_exists_stmt :=
  approx_evaluator_exists_of lemma_7_13 lemma_7_14

theorem approx_evaluator_sound : Statements.approx_evaluator_sound_stmt :=
  approx_evaluator_sound_of lemma_7_13 lemma_7_14

theorem lemma_7_15_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_15_nash_stmt :=
  lemma_7_15_nash_of hQE hS lemma_7_13 lemma_7_14

theorem lemma_7_15_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_15_achieve_stmt :=
  lemma_7_15_achieve_of hQE hS lemma_7_13 lemma_7_14

theorem theorem_3_3_nash (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.theorem_3_3_nash_stmt :=
  theorem_3_3_nash_of hQE hS lemma_7_13 lemma_7_14

theorem theorem_3_3_achieve (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.theorem_3_3_achieve_stmt :=
  theorem_3_3_achieve_of hQE hS lemma_7_13 lemma_7_14

end FMS.Sec7

end
