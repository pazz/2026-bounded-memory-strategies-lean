module

public import FMS.Statements.Sec4.PaddedOnePlayer
public import FMS.Sec4.SimpleOnePlayer

@[expose] public section

namespace FMS.Sec4

open Statements.LowerBound LowerBoundPadding

theorem theorem_3_4_padded_simple : Statements.theorem_3_4_padded_simple_stmt := by
  intro n m _ φ hφ
  have hp := padClauses_noComplementary hφ
  obtain ⟨hs, hN⟩ := theorem_3_4_dyadic_simple (dyadicSize n) m (padClauses φ) hp
    ⟨Nat.clog 2 n, rfl⟩
  obtain ⟨hl, hlu, _⟩ := theorem_3_4_thresholds (dyadicSize n) NeZero.one_le
  refine ⟨le_dyadicSize n, dyadicSize_lt_twice (NeZero.pos n), hl, hlu, hs,
    hs.toMeanPayoff _, hN, ?_⟩
  intro N hN
  refine ⟨?_, ?_, theorem_3_4_memoryless _ _ _ hp _ hN,
    (theorem_3_4_promise _ _ _ hp _ hN).2⟩
  · exact (theorem_3_4_1 _ _ _ hp _ hN).trans (padClauses_satisfiable φ)
  · exact (theorem_3_4_2 _ _ _ hp _ hN).trans (not_congr (padClauses_satisfiable φ))

end FMS.Sec4

end
