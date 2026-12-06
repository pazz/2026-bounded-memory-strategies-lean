module

public import FMS.Sec4.SimpleIrredundant
public import FMS.Sec4.CompleteFinal

@[expose] public section

namespace FMS.SimpleIrredundant

theorem corollary_3_6_simple (hQE : Hypotheses.QuantifierEliminationBound)
    (hSP : Hypotheses.SamplePointBound) : Statements.corollary_3_6_simple_stmt := by
  obtain ⟨c, e, h⟩ := Sec4.corollary_3_6 hQE hSP
  refine ⟨theorem_3_5_simple_encoded, Sec4.corollary_3_6_size, c, e, ?_⟩
  intro states actions signals rewards entries G T R l u
  obtain ⟨hσ, hτ, hσsize, hτsize, hsearch⟩ := h states actions signals rewards entries G T R l u
  refine ⟨hσ, hτ, hσsize, hτsize, fun hs => hsearch hs.2.2.1⟩

end FMS.SimpleIrredundant

end
