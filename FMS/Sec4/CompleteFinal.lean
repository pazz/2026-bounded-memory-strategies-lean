module

public import FMS.Sec4.Complete
public import FMS.Sec7.Final

/-!
# Corollary 3.6, membership

`corollary_3_6_of` proves the corollary from the frozen Theorem 3.3
achievement statement; Theorem 3.3 is now proved (`FMS.Sec7.theorem_3_3_achieve`, which takes
the BPR structures as explicit arguments).
-/

@[expose] public section

namespace FMS.Sec4

theorem corollary_3_6 (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.corollary_3_6_stmt :=
  corollary_3_6_of (FMS.Sec7.theorem_3_3_achieve hQE hS)

end FMS.Sec4

end
