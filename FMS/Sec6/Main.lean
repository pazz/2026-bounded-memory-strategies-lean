module

public import FMS.Sec6.NashSentence
public import FMS.Sec6.ThresholdSentence
public import FMS.Sec6.SentenceSize
public import FMS.Statements.Main

/-!
# Theorem 3.2

Both items follow from Lemma 6.4 (`lemma_6_4_nash`, `lemma_6_4_achieve`,
`lemma_6_4_size`, `lemma_6_4_depth`) together with `Sentence.realize_clearDenominators`
and `Formula.altDepth_clearDenominators`. For item (1) the unused threshold `.binary 0` adds
`bitSize (.binary 0) = 3` to the input size of Lemma 6.4, absorbed by the factor `4 ^ e`.
-/

@[expose] public section

namespace FMS.Sec6

open FMS.FOR FMS.FOR.ExFOR

private theorem integerCoefficientBound_mono {n : ℕ} (p : QFMatrix n) {τ τ' : ℕ}
    (h : τ ≤ τ') (hp : p.integerCoefficientBound τ) : p.integerCoefficientBound τ' := by
  induction p with
  | truth | falsity => trivial
  | atom op p q =>
    intro factors
    obtain ⟨h1, h2⟩ := hp factors
    exact ⟨h1, h2.trans h⟩
  | neg p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    exact ⟨ihp hp.1, ihq hp.2⟩

private theorem matrixBounds_mono {n : ℕ} (p : Formula n) {s s' d τ τ' : ℕ}
    (hs : s ≤ s') (hτ : τ ≤ τ') (hp : p.matrixBounds s d τ) : p.matrixBounds s' d τ' := by
  induction p with
  | matrix p =>
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1.trans hs, h2, integerCoefficientBound_mono p hτ h3⟩
  | block q w body ih => exact ih hp

private theorem inputSize_nash {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (ε : InputNumber) :
    G.inputSize b (decisionNumbers (.binary 0) ε) =
      G.inputSize b (fun _ : Fin 1 => ε) + 3 := by
  simp [GameInput.inputSize, decisionNumbers, List.ofFn_succ, InputNumber.bitSize]
  omega

theorem theorem_3_2_nash : Statements.theorem_3_2_nash_stmt := by
  intro k _
  obtain ⟨C₀, e₀, hsize⟩ := lemma_6_4_size.1 k
  refine ⟨C₀ * 4 ^ e₀, e₀, ?_⟩
  intro states actions signals rewards entries G b ε
  obtain ⟨-, hpsize, hint, hmb⟩ := hsize states actions signals rewards entries G b (.binary 0) ε
  set S := G.inputSize b (fun _ : Fin 1 => ε)
  have hB : C₀ * (G.inputSize b (decisionNumbers (.binary 0) ε) + 1) ^ e₀ ≤
      C₀ * 4 ^ e₀ * (S + 1) ^ e₀ := by
    rw [inputSize_nash, mul_assoc, ← mul_pow]
    gcongr
    omega
  refine ⟨hpsize.trans hB, hint, matrixBounds_mono _ hB hB hmb, ?_, ?_⟩
  · simp only [Statements.main1NashSentence, Formula.altDepth_clearDenominators]
    exact (lemma_6_4_depth.1 k states actions signals rewards entries G b (.binary 0) ε).1
  · intro game hV hR hε
    simp only [Statements.main1NashSentence, Sentence.realize_clearDenominators]
    exact lemma_6_4_nash k states actions signals rewards entries G game b (.binary 0) ε
      hV hR hε

theorem theorem_3_2_achieve : Statements.theorem_3_2_achieve_stmt := by
  obtain ⟨C, e, hsize⟩ := lemma_6_4_size.2
  refine ⟨C, e, ?_⟩
  intro states actions signals rewards entries G b θ ε
  obtain ⟨-, hpsize, hint, hmb⟩ := hsize states actions signals rewards entries G b θ ε
  refine ⟨hpsize, hint, hmb, ?_, ?_⟩
  · simp only [Statements.main1AchieveSentence, Formula.altDepth_clearDenominators]
    exact (lemma_6_4_depth.2 states actions signals rewards entries G b θ ε).1
  · intro game hV hR hZ hε
    simp only [Statements.main1AchieveSentence, Sentence.realize_clearDenominators]
    exact lemma_6_4_achieve states actions signals rewards entries G game b θ ε hV hR hZ hε

end FMS.Sec6

end
