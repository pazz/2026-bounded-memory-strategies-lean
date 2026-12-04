module

public import FMS.Sec8.MemorylessSize

/-!
# Corollary 8.7(1), decision part: `corollary_8_7_exact`

the proof of Corollary 8.7(1). The sentence `G.memorylessOptimalSentence (.binary ε)`,
denominator-cleared, has polynomial size, integer coefficients, matrix degree at most `6` and
five quantifier blocks (`FMS/Sec8/MemorylessSize.lean`); it is true iff both players have
memoryless `ε`-optimal strategies (`exact_sound`, `exact_complete`,
`FMS/Sec8/MemorylessSentence.lean`). The constants `C e` are absolute; no case split on a
hypothesis is needed.
-/

@[expose] public section

namespace FMS.Sec8.MemorylessExact

open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6

/-- The sentence size as a polynomial in the input length. -/
theorem sentence_size_le_input {states actions signals rewards entries : ℕ}
    (G : GameInput 2 states actions signals rewards entries) (ε : ℚ) :
    (G.memorylessOptimalSentence (InputNumber.binary ε)).size ≤
      (2 * (30000000 * 2 ^ 40)) *
        (G.inputSize (fun _ : Fin 2 => 1) ![InputNumber.binary ε] + 1) ^ (40 * (2 * 2 + 1)) := by
  have h1 := sentence_size_le_scale G (InputNumber.binary ε)
  have h2 := scale_le G (fun _ : Fin 2 => 1) (valueNumbers (InputNumber.binary ε))
  change _ ≤ 2 * (30000000 * 2 ^ 40) *
    (G.inputSize (fun _ : Fin 2 => 1) (valueNumbers (InputNumber.binary ε)) + 1) ^
      (40 * (2 * 2 + 1))
  omega

/-- **Corollary 8.7(1)**, decision part. -/
theorem corollary_8_7_exact : Statements.corollary_8_7_exact_stmt := by
  refine ⟨3 * (2 * (30000000 * 2 ^ 40)) ^ 2, 2 * (40 * (2 * 2 + 1)), ?_⟩
  intro states actions signals rewards entries G ε
  have hsize := sentence_size_le_input G ε
  obtain ⟨-, hs, hint, hmb⟩ := final_bounds _ (by norm_num) hsize
    (sentence_matrixDegree G (InputNumber.binary ε))
  refine ⟨hs, hint, hmb, ?_, ?_⟩
  · rw [Formula.prefixBlocks_clearDenominators, sentence_prefixBlocks]
  · intro hSh hML hP game hv hRep hPI hSR _hZS _hε
    rw [Sentence.realize_clearDenominators]
    constructor
    · exact exact_sound hSh hML hP hv hRep hPI hSR ε
    · rintro ⟨σ, π, hσ, hπ, h₁, h₂⟩
      exact exact_complete hSh hML hv hRep hPI hSR ε σ π hσ hπ h₁ h₂

end FMS.Sec8.MemorylessExact

end
