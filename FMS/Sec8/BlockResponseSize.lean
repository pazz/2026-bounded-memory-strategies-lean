module

public import FMS.Sec8.BlockSize

@[expose] public section

namespace FMS.Sec8.GBR

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7
open FMS.Sec7.BestResponse (BRData Xw mkData coeffBits_mkData smallExp witnessExponent_single_le
  relabel_cast_realize)

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {P : G.PayoffBlock b} {pay : FMProfile k (Fin actions) (Fin signals) → Fin k → ℝ}

section
variable (D : BRData G b)

/-- `BlockBounds` at the parameter of `coreBounds`, for every list of extra numbers. -/
def UniformBoundsAt (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (P : G.PayoffBlock b) (additionalSize : ℕ) : Prop :=
  ∀ {extra : ℕ} (numbers : Fin extra → InputNumber), BlockBounds G b P
    ((G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b
      + additionalSize + 1) ^ 5)

theorem sentence_size_le_at {additionalSize : ℕ} (hP : UniformBoundsAt G b P additionalSize) (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2) :
    (sentence P D hb).size ≤ 22000000 * ((G.inputSize b D.numbers +
      GameInput.stateCount (states := states) (signals := signals) b + additionalSize + 1) ^ 5) ^ 7 :=
  sentence_size_le_aux D hb hκ (BlockSize.coreBounds_mono G D.numbers b (Nat.pow_le_pow_left (by omega) 5)
      (coreBounds G D.numbers b)) (hP D.numbers)
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))

/-- The size of the response sentence, polynomially in the input size and a bound `B` on the
bit sizes of the coefficients (`Sec7.BestResponse.sentence_size_poly`). -/
theorem sentence_size_poly_at {additionalSize : ℕ} (hP : UniformBoundsAt G b P additionalSize) (hb : ∀ i, 0 < b i)
    (hκ : D.κ.num.natAbs.size + D.κ.den.size ≤ 2)
    {B : ℕ} (hB : ∀ s p, (D.coef s p).bitSize ≤ B) :
    (sentence P D hb).size ≤
      (22000000 * 5 ^ 35) * (G.inputSize b ![D.θ] + additionalSize + B + 1) ^ (35 * (2 * k + 6)) := by
  set n₀ := G.inputSize b ![D.θ] + additionalSize
  have hn₀ : G.inputSize b ![D.θ] + additionalSize = n₀ := rfl
  set m := n₀ + B + 1
  have hm : 1 ≤ m := by omega
  have hX : Xw G b ≤ m ^ 5 :=
    (Sec7.BestResponse.profileWidth_le G b ![D.θ]).trans (Nat.pow_le_pow_left (by omega) 5)
  have hn := Sec7.BestResponse.inputSize_numbers_le D hB
  have hN : GameInput.stateCount (states := states) (signals := signals) b ≤ m ^ (2 * k + 1) :=
    (stateCount_le G b ![D.θ]).trans (Nat.pow_le_pow_left (by omega) _)
  have e6 : m ^ 6 ≤ m ^ (2 * k + 6) := Nat.pow_le_pow_right hm (by omega)
  have e1 : m ^ (2 * k + 1) ≤ m ^ (2 * k + 6) := Nat.pow_le_pow_right hm (by omega)
  have e0 : m ≤ m ^ 6 := Nat.le_self_pow (by norm_num) m
  have e0' : 1 ≤ m ^ (2 * k + 6) := Nat.one_le_pow _ _ hm
  have hXB : 2 * Xw G b * B ≤ 2 * m ^ 6 := by
    have := Nat.mul_le_mul hX (show B ≤ m by omega)
    have e : m ^ 5 * m = m ^ 6 := by ring
    nlinarith
  have hextra : additionalSize ≤ m ^ (2 * k + 6) :=
    (show additionalSize ≤ m by omega).trans (e0.trans e6)
  have hQ : G.inputSize b D.numbers +
      GameInput.stateCount (states := states) (signals := signals) b + additionalSize + 1 ≤
        5 * m ^ (2 * k + 6) := by omega
  refine (sentence_size_le_at D hP hb hκ).trans ?_
  have h5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ 5) 7
  have e : ((5 * m ^ (2 * k + 6)) ^ 5) ^ 7 = 5 ^ 35 * m ^ (35 * (2 * k + 6)) := by
    rw [← pow_mul, mul_pow, ← pow_mul, show (2 * k + 6) * (5 * 7) = 35 * (2 * k + 6) by ring]
  rw [e] at h5
  calc 22000000 * (_ ^ 5) ^ 7 ≤ 22000000 * (5 ^ 35 * m ^ (35 * (2 * k + 6))) :=
        Nat.mul_le_mul_left _ h5
    _ = _ := (Nat.mul_assoc _ _ _).symm

end

theorem small_solution_at {C : ℕ} (hF : FORBound C) (D : BRData G b) {additionalSize : ℕ} (hP : UniformBoundsAt G b P additionalSize)
    (hb : ∀ i, 0 < b i) (h : ∃ v, (matrix P D hb).realize v) :
    ∃ v, (matrix P D hb).realize v ∧ ∀ q, v q = 0 ∨
      ((2 : ℝ) ^ witnessExponent C (max 3 (2 * k + 2)) (3 * (sentence P D hb).size + 1)
        [(.ex, nW P D)])⁻¹ ≤ |v q| := by
  have hreal := (Sentence.realize_clearDenominators _).2 ((realize_sentence P D hb).2 h)
  have hmb := (sentence P D hb).matrixBounds_clearDenominators le_rfl
    (matrixDegree_sentence D (hP D.numbers) hb) le_rfl
  have hp : (sentence P D hb).clearDenominators = .block .ex (nW P D)
      (Formula.matrix ((matrix P D hb).relabel (Fin.cast (Nat.zero_add _).symm))).clearDenominators :=
    rfl
  rw [hp] at hreal hmb
  have hW : 1 ≤ nW P D := by simp only [nW, Sw]; omega
  obtain ⟨x, hx, hbd⟩ := hF (nW P D) _ _ _ _
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]; omega)
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]) hmb hreal
  refine ⟨x, (relabel_cast_realize _ x).1 ((Formula.realize_clearDenominators _ _).1 hx),
    fun q => ?_⟩
  rcases hbd q with h0 | ⟨hlo, -⟩
  · exact Or.inl h0
  · right
    simpa [Formula.prefixBlocks, Formula.clearDenominators, zpow_neg, zpow_natCast] using hlo

/-- **The small response** (`Sec7.BestResponse.exists_small_response` for the block `P`). -/
theorem exists_small_response_at {CF additionalSize : ℕ} (hF : FORBound CF) (hv : G.Valid)
    (hB : BlockCorrect G b P pay) (hsim : SimInvariant pay) (hP : UniformBoundsAt G b P additionalSize)
    (hb : ∀ l, 0 < b l) (u : ℕ) (i j : Fin k)
    (σ : FMProfile k (Fin actions) (Fin signals)) (θ : InputNumber) (t : ℝ)
    (hσ : ∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l))
    (ht : t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = pay ρ l + θ.value)
    (up : Bool) {τ : FMStrategy (Fin actions) (Fin signals)} (hτ : τ ∈ boundedStrategies (b i))
    (hcmp : if up then t < pay (Function.update σ i τ) j
      else pay (Function.update σ i τ) j < t) :
    ∃ τ' ∈ boundedStrategies (b i),
      Statements.positiveProbsAtLeast τ'
        ((2 : ℝ) ^ 2 ^ smallExp k CF (G.inputSize b ![θ] + additionalSize) u)⁻¹ ∧
      (if up then t < pay (Function.update σ i τ') j
        else pay (Function.update σ i τ') j < t) := by
  classical
  have hπ₀ : Function.update σ i τ ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; exact hτ
    · rw [Function.update_of_ne hl]; exact (hσ l hl).1
  obtain ⟨π₁, hπ₁, F₁, pl₁, κ, hrep₁, hκ0, hκ, rfl⟩ :=
    slot_one_data (pay := pay) (u := u) (j := j) hπ₀ ht
  have hQ : ∀ s, (![Function.update σ i τ, π₁] : Fin 2 → FMProfile k (Fin actions) (Fin signals))
      s ∈ boundedProfiles b := fun s => by
    fin_cases s
    · exact hπ₀
    · exact hπ₁
  have hrep : ∀ s l, (![fun l => decide (l ≠ i), F₁] : Fin 2 → Fin k → Bool) s l = true →
      ((![Function.update σ i τ, π₁] : Fin 2 → FMProfile k (Fin actions) (Fin signals)) s
        l).IsUBitRepresented u (b l) := by
    intro s l hl
    fin_cases s
    · have hl' : l ≠ i := by simpa using hl
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Function.update_of_ne hl']
      exact hσ l hl'
    · exact hrep₁ l hl
  have hcmp₀ : if up then (κ : ℝ) * pay π₁ pl₁ + θ.value <
        pay (Function.update σ i τ) j
      else pay (Function.update σ i τ) j < (κ : ℝ) * pay π₁ pl₁ + θ.value :=
    hcmp
  obtain ⟨v, hm, hsmall⟩  := small_solution_at hF _ hP hb
    (mkData_complete (P := P) (pl := ![j, pl₁]) (κ := κ) (θ := θ) (up := up) hv hB hsim hb hrep
      hcmp₀)
  obtain ⟨d, hsimd, hbd, hcmp'⟩ := mkData_sound hv hB hb hrep v hm
  have hpay0 : pay (d 0) j = pay (Function.update σ i (d 0 i)) j := by
    refine hsim (Function.update σ i (d 0 i)) (d 0) (fun l => ?_) j
    by_cases hl : l = i
    · subst hl
      exact Simulation.ofEq (Function.update_self ..)
    · refine (hsimd 0 l (by simpa using hl)).some.congrLeft ?_
      simp [Function.update_of_ne hl]
  have hpay1 : (κ : ℝ) * pay (d 1) pl₁ = κ * pay π₁ pl₁ := by
    rcases hκ0 with h0 | hall
    · simp [h0]
    · rw [hsim _ _ (fun l => (hsimd 1 l (hall l)).some) pl₁]
      rfl
  refine ⟨d 0 i, (hbd 0 i).1,
    positiveProbsAtLeast_of_valuesIn (hbd 0 i).2 (range_small ?_ hsmall), ?_⟩
  · have hsz := sentence_size_poly_at
      (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) hP hb hκ
      (B := 2 * u + 4) (fun s p => coeffBits_mkData s p)
    have hw : nW P (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) ≤
        (sentence P (mkData G b u θ _ hQ ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up)
          hb).size := by
      simp only [sentence, Formula.size]
      omega
    refine (witnessExponent_single_le CF _ _ _ hw).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold smallExp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz) 1
  · rw [← hpay0]
    have e1 : (![j, pl₁] : Fin 2 → Fin k) 1 = pl₁ := rfl
    have e0 : (![j, pl₁] : Fin 2 → Fin k) 0 = j := rfl
    rw [e1, e0, hpay1] at hcmp'
    exact hcmp'

end FMS.Sec8.GBR

end
