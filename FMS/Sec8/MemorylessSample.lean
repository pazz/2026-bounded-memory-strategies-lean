module

public import FMS.Sec8.MemorylessExact

/-!
# Corollary 8.7(1), output part: `corollary_8_7_exact_sample`

* **Sampling.** `Hypotheses.AlgebraicFormulaSampling` (four blocks) applied to the
  denominator-cleared companion formula `φ'`, which has the same models as the companion `φ`.
  Its matrix bounds hold with `τ = 3·size + 1` (`integerCoefficientBound_clearDenominators`), and
  `n + size φ' + τ + 2` is polynomial in the input length because `φ` is a subformula of the
  sentence (`sentence_size_le_scale`). The exponent `C` of the statement depends on the constant
  of the hypothesis; it is chosen by a classical case split on `AlgebraicFormulaSampling` (if the
  hypothesis fails, the claim is vacuous).
* **Decoding.** A valuation of the free variables satisfying `φ` is a first block of the
  sentence; `decode_sound` turns it into the two memoryless strategies and identifies the value
  coordinate with `val(G)`.
-/

@[expose] public section

namespace FMS.Sec8.MemorylessExact

open FMS.FOR FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec6

variable {states actions signals rewards entries : ℕ}

theorem append_cast4 {a b c d e : ℕ} (h : a + (b + (c + (d + e))) = 0 + a + b + c + d + e)
    (x₁ : Fin (0 + a) → ℝ) (x₂ : Fin b → ℝ) (x₃ : Fin c → ℝ) (x₄ : Fin d → ℝ) (x₅ : Fin e → ℝ) :
    Fin.append (Fin.append (Fin.append (Fin.append x₁ x₂) x₃) x₄) x₅ ∘ Fin.cast h =
      Fin.append (fun j => x₁ (Fin.cast (by omega) j))
        (Fin.append x₂ (Fin.append x₃ (Fin.append x₄ x₅))) := by
  funext i
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.castAdd _ j) = Fin.castAdd e (Fin.castAdd d (Fin.castAdd c
      (Fin.castAdd b (Fin.cast (by omega) j)))) from Fin.ext (by simp)]
    simp only [Fin.append_left]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.castAdd _ j)) = Fin.castAdd e (Fin.castAdd d
      (Fin.castAdd c (Fin.natAdd _ j))) from Fin.ext (by simp)]
    simp only [Fin.append_left, Fin.append_right]
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j))) = Fin.castAdd e
      (Fin.castAdd d (Fin.natAdd _ j)) from Fin.ext (by simp; omega)]
    simp only [Fin.append_left, Fin.append_right]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j)))) =
      Fin.castAdd e (Fin.natAdd _ j) from Fin.ext (by simp; omega)]
    simp only [Fin.append_left, Fin.append_right]
  · rw [show Fin.cast h (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ j)))) =
      Fin.natAdd _ j from Fin.ext (by simp; omega)]
    simp only [Fin.append_right]

/-- The companion formula at a valuation of its free variables. -/
theorem realize_companion (G : GameInput 2 states actions signals rewards entries)
    (ε : InputNumber) (v : Fin (0 + G.valueExWidth ε) → ℝ) :
    (G.memorylessOptimalCompanion ε).realize v ↔
      ∀ u : Fin (valueUnivWidth states actions signals) → ℝ, ∃ l₀ : Fin 1 → ℝ,
        ∀ l : Fin 1 → ℝ, ∃ a₅ : Fin (shapleyWidth states actions) → ℝ,
          (MLayout.mat G ε).realize
            (MLayout.W (fun j => v (G.valueCompanionCoord ε j)) u l₀ l a₅) := by
  simp only [memorylessOptimalCompanion, Formula.realize, QFMatrix.realize_relabel,
    append_cast4, MLayout.mat_eq]
  rfl

/-- Size of the companion against the sentence. -/
theorem companion_size_le (G : GameInput 2 states actions signals rewards entries)
    (ε : InputNumber) :
    G.valueExWidth ε + (G.memorylessOptimalCompanion ε).size + 1 ≤
      (G.memorylessOptimalSentence ε).size := by
  simp only [memorylessOptimalSentence, Formula.size]
  omega

/-- Sampling a four-block formula `∀∃∀∃` through its denominator-cleared form. -/
theorem sample_core (hA : Hypotheses.AlgebraicFormulaSampling) {n a b : ℕ}
    (M' : QFMatrix (n + a + 1 + 1 + b))
    (h : ∃ v, (Formula.block .all a (.block .ex 1 (.block .all 1 (.block .ex b (.matrix M')))) :
      Formula n).realize v) :
    ∃ (w : RealUnivariateWitness n) (v : Fin n → ℝ), w.Decodes v ∧
      (Formula.block .all a (.block .ex 1 (.block .all 1 (.block .ex b (.matrix M')))) :
        Formula n).realize v ∧
      w.bitSize ≤ 2 ^ ((10 * (n + (Formula.block .all a (.block .ex 1 (.block .all 1
        (.block .ex b (.matrix M')))) : Formula n).size + 1) ^ 2) ^ (hA.sample 4).choose) := by
  obtain ⟨-, hS⟩ := (hA.sample 4).choose_spec
  generalize hφ : (Formula.block .all a (.block .ex 1 (.block .all 1 (.block .ex b
    (.matrix M')))) : Formula n) = φ at h ⊢
  have hreal' : ∃ v, φ.clearDenominators.realize v := by
    obtain ⟨x, hx⟩ := h
    exact ⟨_, (Formula.realize_clearDenominators _ _).2 hx⟩
  have hblocks : φ.clearDenominators.prefixBlocks.length ≤ 4 := by
    rw [Formula.prefixBlocks_clearDenominators, ← hφ]; simp [Formula.prefixBlocks]
  have hmb : φ.clearDenominators.matrixBounds φ.clearDenominators.size
      (φ.clearDenominators.size + 2) (3 * M'.size + 1) := by
    subst hφ
    simp only [Formula.clearDenominators, Formula.matrixBounds, Formula.size]
    refine ⟨(M'.clearDenominators.atomCount_le_size).trans (by omega),
      (M'.clearDenominators.degree_le_size).trans (by omega),
      M'.integerCoefficientBound_clearDenominators⟩
  obtain ⟨w, x, hw, hx, hbits⟩ := hS _ _ φ.clearDenominators hblocks hmb hreal'
  refine ⟨w, x, hw, (Formula.realize_clearDenominators _ _).1 hx, hbits.trans ?_⟩
  refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left ?_ _)
  have hcl := φ.size_clearDenominators_le
  have hMs : M'.size ≤ φ.size := by subst hφ; simp only [Formula.size]; omega
  have key : ∀ j l f : ℕ, l ≤ f → j ≤ (f + f + 1) * f →
      n + j + (3 * l + 1) + 2 ≤ 10 * (n + f + 1) ^ 2 := by
    intro j l f h1 h2
    have h3 : (f + f + 1) * f = 2 * (f * f) + f := by ring
    have h4 : (n + f + 1) ^ 2 = n * n + 2 * (n * f) + f * f + 2 * n + 2 * f + 1 := by ring
    omega
  exact key _ _ _ hMs hcl

/-- **Corollary 8.7(1)**, output part. -/
theorem corollary_8_7_exact_sample : Statements.corollary_8_7_exact_sample_stmt := by
  classical
  let Cs : ℕ := if h : Hypotheses.AlgebraicFormulaSampling then (h.sample 4).choose else 0
  let K₀ : ℕ := 2 * (30000000 * 2 ^ 40)
  refine ⟨(10 * K₀ ^ 2) ^ Cs, 2 * (40 * (2 * 2 + 1)) * Cs, ?_⟩
  intro states actions signals rewards entries G ε
  refine ⟨fun hA hreal => ?_, fun hSh hML hP game hv hRep hPI hSR _ _ v hv' => ?_⟩
  · -- sampling
    have hCs : Cs = (hA.sample 4).choose := by simp [Cs, hA]
    obtain ⟨w, x, hw, hx, hbits⟩ := sample_core hA _ (by obtain ⟨x, hx⟩ := hreal; exact ⟨_, hx⟩)
    refine ⟨w, x, hw, hx, hbits.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
    rw [← hCs]
    have hS0 := sentence_size_le_input G ε
    have hc := companion_size_le G (InputNumber.binary ε)
    have key : ∀ (K e n f S L : ℕ), n + f + 1 ≤ S → S ≤ K * (L + 1) ^ e →
        (10 * (0 + n + f + 1) ^ 2) ^ Cs ≤ (10 * K ^ 2) ^ Cs * (L + 1) ^ (2 * e * Cs) := by
      intro K e n f S L h1 h2
      have h3 : 0 + n + f + 1 ≤ K * (L + 1) ^ e := by omega
      calc (10 * (0 + n + f + 1) ^ 2) ^ Cs ≤ (10 * (K * (L + 1) ^ e) ^ 2) ^ Cs :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)) _
        _ = (10 * K ^ 2) ^ Cs * (L + 1) ^ (2 * e * Cs) := by
            rw [mul_pow K, ← pow_mul, ← mul_assoc, mul_pow, ← pow_mul, Nat.mul_comm e 2]
    exact key K₀ (40 * (2 * 2 + 1)) _ _ _ _ hc hS0
  · -- decoding
    obtain ⟨σ, π, hσb, hπb, -, -, hσa, hπa, hval, h₁, h₂⟩ := decode_sound hSh hML hP hv hRep hPI
      hSR ε (fun j => v (G.valueCompanionCoord (InputNumber.binary ε) j))
      ((realize_companion G _ v).1 hv')
    exact ⟨σ, π, hσb, hπb, hσa, hπa, hval, h₁, h₂⟩

end FMS.Sec8.MemorylessExact

end
