module

public import FMS.Statements.Sec7.Stationary
public import FMS.Sec7.BestResponseCoef
public import FMS.Sec7.SmallCandidates

/-!
# Lemma 7.6: small responses

Paper: Lemma 7.6 and its proof.

Proof route, as in the paper.

1. The existential response formula (`BestResponseFormula.lean`) has two slots, each a profile
   valuation with its payoff. Slot `0` is the response profile `σ[i ↦ τ]`, whose players `l ≠ i`
   are fixed by the coefficients of their ANRs (`BestResponseCoef.lean`). Slot `1` is the profile
   `ρ` of the threshold `t = 𝔼^ρ[𝒪_l] + θ` with all players fixed (weight `κ = 1`), or is unused
   (weight `κ = 0`) when `t = θ` (`slot_one_data`). `mkData` builds the formula data from two
   bounded profiles. Their encodings satisfy the formula when the comparison holds
   (`mkData_complete`); every satisfying valuation decodes to profiles that simulate the fixed
   strategies, whose probabilities are coordinates of the valuation, and which satisfy the
   comparison (`mkData_sound`).
2. Lemma 6.5 (`lemma_6_5`, from the BPR hypotheses) applied to the true existential sentence gives
   a satisfying valuation whose coordinates are `0` or at least `2^{-W}` in absolute value
   (`small_solution`). The sentence has size polynomial in the input size and `u`
   (`sentence_size_poly`; the coefficients are `.scaled` literals of bit size at most `2u + 4`),
   so `W ≤ 2^{u₀}` with `u₀ = smallExp k C n u` (`witnessExponent_single_le`). The decoded
   response of player `i` keeps the strict comparison and has positive probabilities at least
   `2^{-2^{u₀}}` (`exists_small_response`).
3. As in Lemma 7.5, rounding this response down to `u'`-bit floats gives a `u'`-bit represented
   strategy once `u' ≥ u₀ + 3` (`roundStrat_isUBitRepresented`, `exponent_room`), and Lemma 7.3
   bounds the change of payoff by `9 N C Γ_{u'}(2k) ≤ ε/2` (`payoff_close`,
   `rounding_error_bounds`) once `2^{u'} ≥ 512 (k+1)(N+1) C 2^{n+L}`, where `n` is the input
   length, `C = 2^n` bounds the binary rewards and `L = ⌈log₂(1/ε)⌉`
   (`one_le_mul_two_pow_ceil`, `big_bound`). A payoff strictly above `t` thus stays above
   `t - ε`, and one strictly below `t` stays below `t + ε`.

The threshold is `u'_* = (A B 5^E + 2k + 16)(n + u + L + 1)^{E+1}`, where `A B (n + 2u + 5)^E`
bounds `u₀` (`threshold_arith`); it depends only on `k` and Lemma 6.5's constant.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec7.BestResponse

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

variable {k states actions signals rewards entries : ℕ}

/-! ### Lemma 6.5 for the response sentence -/

section Small

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}

/-- Lemma 6.5 applied to the existential response sentence. -/
theorem small_solution {C : ℕ} (hF : FORBound C) (D : BRData G b) (hb : ∀ i, 0 < b i)
    (h : ∃ v, (matrix D hb).realize v) :
    ∃ v, (matrix D hb).realize v ∧ ∀ q, v q = 0 ∨
      ((2 : ℝ) ^ witnessExponent C (max 3 (2 * k + 2)) (3 * (sentence D hb).size + 1)
        [(.ex, nW D)])⁻¹ ≤ |v q| := by
  have hreal := (Sentence.realize_clearDenominators _).2 ((realize_sentence D hb).2 h)
  have hmb := (sentence D hb).matrixBounds_clearDenominators le_rfl (matrixDegree_sentence D hb)
    le_rfl
  have hp : (sentence D hb).clearDenominators = .block .ex (nW D)
      (Formula.matrix ((matrix D hb).relabel (Fin.cast (Nat.zero_add _).symm))).clearDenominators :=
    rfl
  rw [hp] at hreal hmb
  have hW : 1 ≤ nW D := by simp only [nW, Sw]; omega
  obtain ⟨x, hx, hbd⟩ := hF (nW D) _ _ _ _
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]; omega)
    (by simp [Formula.prefixBlocks, Formula.clearDenominators]) hmb hreal
  refine ⟨x, (relabel_cast_realize _ x).1 ((Formula.realize_clearDenominators _ _).1 hx),
    fun q => ?_⟩
  rcases hbd q with h0 | ⟨hlo, -⟩
  · exact Or.inl h0
  · right
    simpa [Formula.prefixBlocks, Formula.clearDenominators, zpow_neg, zpow_natCast] using hlo

/-- The Lemma 6.5 exponent of a single existential block of width `w ≤ S`, for coefficient bits
`3 S + 1`. -/
theorem witnessExponent_single_le (C d S w : ℕ) (hw : w ≤ S) :
    witnessExponent C d (3 * S + 1) [(.ex, w)] ≤ 2 ^ ((4 + 2 * max 2 d * C) * S + 1) := by
  simp only [witnessExponent, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  set D := 2 * max 2 d
  have h1 : 3 * S + 1 ≤ 2 ^ (3 * S + 1) := Nat.lt_two_pow_self.le
  have h2 : D ^ (C * w) ≤ 2 ^ (D * C * S) :=
    calc D ^ (C * w) ≤ (2 ^ D) ^ (C * w) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (D * (C * w)) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * C * S) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_assoc D C S]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
  calc (3 * S + 1) * D ^ (C * w) ≤ 2 ^ (3 * S + 1) * 2 ^ (D * C * S) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (3 * S + 1 + D * C * S) := (pow_add 2 (3 * S + 1) (D * C * S)).symm
    _ ≤ 2 ^ ((4 + D * C) * S + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end Small

/-! ### The formula data of two bounded profiles -/

section Data

/-- The formula data for two bounded profiles `P 0` (the response profile) and `P 1` (the
threshold profile): the coefficients are those of the profiles, `F s l` says whether player `l`
is fixed in slot `s`. -/
noncomputable def mkData (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) (u : ℕ) (θ : InputNumber)
    (P : Fin 2 → FMProfile k (Fin actions) (Fin signals)) (hP : ∀ s, P s ∈ boundedProfiles b)
    (F : Fin 2 → Fin k → Bool) (pl : Fin 2 → Fin k) (κ : ℚ) (up : Bool) : BRData G b where
  θ := θ
  coef s := profileCoef u (P s) (hP s)
  fixed := F
  pl := pl
  κ := κ
  up := up

variable {G : GameInput k states actions signals rewards entries} {b : Fin k → ℕ}
  {game : Game k (Fin states) (Fin actions) (Fin signals)} {u : ℕ} {θ : InputNumber}
  {P : Fin 2 → FMProfile k (Fin actions) (Fin signals)} {hP : ∀ s, P s ∈ boundedProfiles b}
  {F : Fin 2 → Fin k → Bool} {pl : Fin 2 → Fin k} {κ : ℚ} {up : Bool}

theorem cv_mkData (s : Fin 2) (l : Fin k) :
    cv (mkData G b u θ P hP F pl κ up) s l =
      fun r => (stratCoef u (P s l) (initialLabelOfBound _ (hP s l)) r).toReal := by
  funext r
  simp only [cv, mkData, profileCoef_apply, floatInput_value]

theorem coefRep_mkData (hrep : ∀ s l, F s l = true → (P s l).IsUBitRepresented u (b l))
    {s : Fin 2} {l : Fin k} (hl : F s l = true) :
    CoefRep (cv (mkData G b u θ P hP F pl κ up) s l)
      (encodePadded (P s l) (initialLabelOfBound _ (hP s l))) := by
  rw [cv_mkData]
  exact coefRep_stratCoef (hrep s l hl) _

theorem coeffBits_mkData (s : Fin 2) (p : Fin (Xw G b)) :
    ((mkData G b u θ P hP F pl κ up).coef s p).bitSize ≤ 2 * u + 4 :=
  profileCoef_bitSize u (P s) (hP s) p

/-- **Completeness.** The encodings of the two profiles satisfy the formula when the comparison
holds. -/
theorem mkData_complete (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (hrep : ∀ s l, F s l = true → (P s l).IsUBitRepresented u (b l))
    (hcmp : if up then (κ : ℝ) * game.payoff (P 1) (pl 1) + θ.value < game.payoff (P 0) (pl 0)
      else game.payoff (P 0) (pl 0) < (κ : ℝ) * game.payoff (P 1) (pl 1) + θ.value) :
    ∃ v, (matrix (mkData G b u θ P hP F pl κ up) hb).realize v := by
  classical
  have hx (s : Fin 2) := ((lemma_6_1_profile k signals actions b).2.2 (P s) (hP s)).1
  have hpay (s : Fin 2) (l' : Fin k) :
      game.payoff (decodeProfileAssignment _ (hx s)) l' = game.payoff (P s) l' :=
    payoff_eq_of_simulation game (fun l =>
      (simulationPadded (P s l) _ (realize_encodePadded _ _)).congrRight
        (decodeProfileAssignment_apply _ (hx s) l
          (NashLayout.block_encodeBoundedProfile (hP s) l) _).symm) l'
  refine matrix_complete _ hv hRep hb (fun s => encodeBoundedProfile (P s) (hP s)) hx
    (fun s l hl => ?_) ?_
  · rw [NashLayout.block_encodeBoundedProfile (hP s) l]
    exact (coefRep_mkData hrep hl).2.2
  · rw [hpay, hpay]
    exact hcmp

/-- **Soundness.** A satisfying valuation decodes to two bounded profiles that simulate the
fixed strategies, whose probabilities are coordinates of the valuation, and which satisfy the
comparison. -/
theorem mkData_sound (hv : G.Valid) (hRep : G.Represents game) (hb : ∀ i, 0 < b i)
    (hrep : ∀ s l, F s l = true → (P s l).IsUBitRepresented u (b l))
    (v : Fin (nW (mkData G b u θ P hP F pl κ up)) → ℝ)
    (hm : (matrix (mkData G b u θ P hP F pl κ up) hb).realize v) :
    ∃ d : Fin 2 → FMProfile k (Fin actions) (Fin signals),
      (∀ s l, F s l = true → Nonempty (Simulation (P s l) (d s l))) ∧
      (∀ s l, d s l ∈ boundedStrategies (b l) ∧ ValuesIn (d s l) (Set.range v)) ∧
      (if up then (κ : ℝ) * game.payoff (d 1) (pl 1) + θ.value < game.payoff (d 0) (pl 0)
        else game.payoff (d 0) (pl 0) < (κ : ℝ) * game.payoff (d 1) (pl 1) + θ.value) := by
  obtain ⟨hslots, hcmp⟩ := matrix_sound _ hv hRep hb v hm
  choose hx hfix hy using hslots
  refine ⟨fun s => decodeProfileAssignment _ (hx s), fun s l hl => ?_, fun s l => ⟨?_, ?_⟩, ?_⟩
  · have heq := eq_of_fixRows (coefRep_mkData hrep hl) (hfix s l hl)
    exact ⟨(simulationPadded (P s l) _ (realize_encodePadded _ _)).congrRight
      (decodeProfileAssignment_apply _ (hx s) l heq _).symm⟩
  · exact (lemma_6_1_profile k signals actions b).2.1 _ (hx s) l
  · have hblk := ((lemma_6_1_profile k signals actions b).1 _).1 (hx s) l
    beta_reduce
    rw [decodeProfileAssignment_apply _ (hx s) l rfl hblk]
    refine (valuesIn_decodeStrategy _ hblk).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
  · rw [hy 0, hy 1] at hcmp
    exact hcmp

end Data

/-! ### A response with lower-bounded probabilities -/

section Response

/-- The exponent `u₀` of the small response: its positive probabilities are at least
`2^{-2^{u₀}}`. -/
def smallExp (k CF n u : ℕ) : ℕ :=
  (4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) *
    (22000000 * 5 ^ 35 * (n + (2 * u + 4) + 1) ^ (35 * (2 * k + 6))) + 1

variable {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)} {b : Fin k → ℕ}

/-- The data of slot `1`: for `t = θ` an unused slot (weight `κ = 0`), for `t = 𝔼^ρ[𝒪_l] + θ`
the profile `ρ` with all players fixed (weight `κ = 1`). -/
theorem slot_one_data {u : ℕ} {i j : Fin k} {σ : FMProfile k (Fin actions) (Fin signals)}
    {θ : InputNumber} {t : ℝ} {τ : FMStrategy (Fin actions) (Fin signals)}
    (hπ₀ : Function.update σ i τ ∈ boundedProfiles b)
    (ht : t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.payoff ρ l + θ.value) :
    ∃ (π₁ : FMProfile k (Fin actions) (Fin signals)) (_ : π₁ ∈ boundedProfiles b)
      (F₁ : Fin k → Bool) (pl₁ : Fin k) (κ : ℚ),
      (∀ l, F₁ l = true → (π₁ l).IsUBitRepresented u (b l)) ∧ (κ = 0 ∨ ∀ l, F₁ l = true) ∧
        κ.num.natAbs.size + κ.den.size ≤ 2 ∧ t = (κ : ℝ) * game.payoff π₁ pl₁ + θ.value := by
  rcases ht with ht | ⟨ρ, l, hρ, ht⟩
  · exact ⟨_, hπ₀, fun _ => false, j, 0, fun l h => absurd h (by simp), Or.inl rfl, by simp,
      by simp [ht]⟩
  · exact ⟨ρ, fun l => (hρ l).1, fun _ => true, l, 1, fun l _ => hρ l, Or.inr fun _ => rfl,
      by simp, by simp [ht]⟩

/-- **The small response.** If some bounded response of player `i` satisfies the strict
comparison with `t`, so does one whose positive probabilities are at least `2^{-2^{u₀}}`,
`u₀ = smallExp k C n u`. -/
theorem exists_small_response {CF : ℕ} (hF : FORBound CF) (hv : G.Valid)
    (hRep : G.Represents game) (hb : ∀ l, 0 < b l) (u : ℕ) (i j : Fin k)
    (σ : FMProfile k (Fin actions) (Fin signals)) (θ : InputNumber) (t : ℝ)
    (hσ : ∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l))
    (ht : t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = game.payoff ρ l + θ.value)
    (up : Bool) {τ : FMStrategy (Fin actions) (Fin signals)} (hτ : τ ∈ boundedStrategies (b i))
    (hcmp : if up then t < game.payoff (Function.update σ i τ) j
      else game.payoff (Function.update σ i τ) j < t) :
    ∃ τ' ∈ boundedStrategies (b i),
      Statements.positiveProbsAtLeast τ'
        ((2 : ℝ) ^ 2 ^ smallExp k CF (G.inputSize b ![θ]) u)⁻¹ ∧
      (if up then t < game.payoff (Function.update σ i τ') j
        else game.payoff (Function.update σ i τ') j < t) := by
  classical
  have hπ₀ : Function.update σ i τ ∈ boundedProfiles b := by
    intro l
    by_cases hl : l = i
    · subst hl; rw [Function.update_self]; exact hτ
    · rw [Function.update_of_ne hl]; exact (hσ l hl).1
  obtain ⟨π₁, hπ₁, F₁, pl₁, κ, hrep₁, hκ0, hκ, rfl⟩ := slot_one_data (u := u) (j := j) hπ₀ ht
  have hP : ∀ s, (![Function.update σ i τ, π₁] : Fin 2 → FMProfile k (Fin actions) (Fin signals))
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
  have hcmp₀ : if up then (κ : ℝ) * game.payoff π₁ pl₁ + θ.value <
        game.payoff (Function.update σ i τ) j
      else game.payoff (Function.update σ i τ) j < (κ : ℝ) * game.payoff π₁ pl₁ + θ.value :=
    hcmp
  obtain ⟨v, hm, hsmall⟩ := small_solution hF _ hb
    (mkData_complete (pl := ![j, pl₁]) (κ := κ) (θ := θ) (up := up) hv hRep hb hrep hcmp₀)
  obtain ⟨d, hsim, hbd, hcmp'⟩ := mkData_sound hv hRep hb hrep v hm
  have hpay0 : game.payoff (d 0) j = game.payoff (Function.update σ i (d 0 i)) j := by
    refine payoff_eq_of_simulation game (fun l => ?_) j
    by_cases hl : l = i
    · subst hl
      exact Simulation.ofEq (Function.update_self ..)
    · refine (hsim 0 l (by simpa using hl)).some.congrLeft ?_
      simp [Function.update_of_ne hl]
  have hpay1 : (κ : ℝ) * game.payoff (d 1) pl₁ = κ * game.payoff π₁ pl₁ := by
    rcases hκ0 with h0 | hall
    · simp [h0]
    · rw [payoff_eq_of_simulation game (fun l => (hsim 1 l (hall l)).some) pl₁]
      rfl
  refine ⟨d 0 i, (hbd 0 i).1,
    positiveProbsAtLeast_of_valuesIn (hbd 0 i).2 (range_small ?_ hsmall), ?_⟩
  · have hsz := sentence_size_poly
      (mkData G b u θ _ hP ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) hb hκ
      (B := 2 * u + 4) (fun s p => coeffBits_mkData s p)
    have hw : nW (mkData G b u θ _ hP ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) ≤
        (sentence (mkData G b u θ _ hP ![fun l => decide (l ≠ i), F₁] ![j, pl₁] κ up) hb).size := by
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

end Response

/-! ### The threshold -/

theorem threshold_arith {A B Es k n u L u' : ℕ}
    (h : (A * B * 5 ^ Es + 2 * k + 16) * (n + u + L + 1) ^ (Es + 1) ≤ u') :
    A * (B * (n + (2 * u + 4) + 1) ^ Es) + 1 + 3 ≤ u' ∧ 9 + (2 * k + 4) * n + L ≤ u' := by
  set m := n + u + L + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have h5 : n + (2 * u + 4) + 1 ≤ 5 * m := by omega
  have hpow : (n + (2 * u + 4) + 1) ^ Es ≤ 5 ^ Es * m ^ Es :=
    (Nat.pow_le_pow_left h5 _).trans (mul_pow _ _ _).le
  have hmE : m ^ Es ≤ m ^ (Es + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hmE1 : m ≤ m ^ (Es + 1) :=
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (Es + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have h1 : 1 ≤ m ^ (Es + 1) := Nat.one_le_pow _ _ hm1
  have e : (A * B * 5 ^ Es + 2 * k + 16) * m ^ (Es + 1) =
      A * B * 5 ^ Es * m ^ (Es + 1) + (2 * k + 16) * m ^ (Es + 1) := by ring
  rw [e] at h
  constructor
  · have h2 : A * (B * (n + (2 * u + 4) + 1) ^ Es) ≤ A * B * 5 ^ Es * m ^ (Es + 1) :=
      calc A * (B * (n + (2 * u + 4) + 1) ^ Es) ≤ A * (B * (5 ^ Es * m ^ Es)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ ≤ A * (B * (5 ^ Es * m ^ (Es + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmE))
        _ = A * B * 5 ^ Es * m ^ (Es + 1) := by ring
    have h3 : 16 ≤ (2 * k + 16) * m ^ (Es + 1) := by nlinarith
    omega
  · have h2 : 9 + (2 * k + 4) * n + L ≤ (2 * k + 16) * m := by rw [hm]; nlinarith
    have h3 : (2 * k + 16) * m ≤ (2 * k + 16) * m ^ (Es + 1) := Nat.mul_le_mul_left _ hmE1
    omega

theorem one_le_mul_two_pow_ceil {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    1 ≤ ε * 2 ^ (n + ⌈Real.logb 2 ε⁻¹⌉₊) := by
  set L := ⌈Real.logb 2 ε⁻¹⌉₊
  have h1 : ε⁻¹ ≤ (2 : ℝ) ^ L :=
    calc ε⁻¹ = (2 : ℝ) ^ (Real.logb 2 ε⁻¹) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.2 hε)).symm
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ 2 ^ L := by positivity
  rw [pow_add]
  calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
    _ ≤ ε * 2 ^ L := by gcongr
    _ ≤ ε * (2 ^ n * 2 ^ L) := by gcongr; nlinarith

end FMS.Sec7.BestResponse

namespace FMS.Sec7

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6

/-- **Lemma 7.6**. -/
theorem lemma_7_6 (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) : Statements.lemma_7_6_stmt := by
  obtain ⟨CF, -, hF⟩ := lemma_6_5 hQE hS
  intro k
  refine ⟨(4 + 2 * max 2 (max 3 (2 * k + 2)) * CF) * (22000000 * 5 ^ 35) *
    5 ^ (35 * (2 * k + 6)) + 2 * k + 16, 35 * (2 * k + 6) + 1, ?_⟩
  intro states actions signals rewards entries G game b u i j σ θ t ε hv hRep hrewbin _hθbin hσ
    ht hε _hε1 u' hu'
  obtain ⟨hu₀, hun⟩ := BestResponse.threshold_arith hu'
  have hexp : BestResponse.smallExp k CF (G.inputSize b ![θ]) u + 3 ≤ u' := hu₀
  have hu2 : 2 ≤ u' := by omega
  have hK := exponent_room hexp
  obtain ⟨hk, hs, hsig, hbn, hr, -⟩ := inputSize_bounds G b ![θ]
  have hrew : ∀ q ∈ game.rewards, |(q : ℝ)| ≤ ((2 ^ G.inputSize b ![θ] : ℕ) : ℝ) := by
    intro q hq
    obtain ⟨r, rfl⟩ := (hRep.2.2.1 q).1 hq
    calc |((G.reward r).value : ℝ)| ≤ 2 ^ (G.reward r).bitSize :=
          abs_value_le_two_pow _ (hrewbin r)
      _ ≤ 2 ^ G.inputSize b ![θ] := pow_le_pow_right₀ (by norm_num) (hr r)
      _ = ((2 ^ G.inputSize b ![θ] : ℕ) : ℝ) := by push_cast; rfl
  have hbig : 512 * (k + 1) *
      (Fintype.card (Fin states) * Fintype.card (Fin signals) ^ k * ∏ j, b j + 1) *
        2 ^ G.inputSize b ![θ] * 2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) ≤ 2 ^ u' := by
    simp only [Fintype.card_fin]
    have h1 := big_bound b hk hs hsig hbn
    calc 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ G.inputSize b ![θ] *
          2 ^ (G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊)
        = 512 * (k + 1) * (states * signals ^ k * ∏ j, b j + 1) * 2 ^ G.inputSize b ![θ] *
          2 ^ G.inputSize b ![θ] * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ := by rw [pow_add]; ring
      _ ≤ 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ]) * 2 ^ ⌈Real.logb 2 ε⁻¹⌉₊ :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (9 + (2 * k + 4) * G.inputSize b ![θ] + ⌈Real.logb 2 ε⁻¹⌉₊) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ u' := Nat.pow_le_pow_right (by norm_num) hun
  obtain ⟨hsmall, herr⟩ := rounding_error_bounds
    (BestResponse.one_le_mul_two_pow_ceil hε (G.inputSize b ![θ])) hu2 hbig Nat.one_le_two_pow
  have key : ∀ up : Bool, (∃ τ ∈ boundedStrategies (b i),
      if up then t < game.payoff (Function.update σ i τ) j
      else game.payoff (Function.update σ i τ) j < t) →
      ∃ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b i) ∧
        (if up then t - ε < game.payoff (Function.update σ i τ) j
        else game.payoff (Function.update σ i τ) j < t + ε) := by
    rintro up ⟨τ, hτ, hcmp⟩
    have hb : ∀ l, 0 < b l := by
      by_contra hb
      refine not_bounded_of_zero hb (Function.update σ i τ) fun l => ?_
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    obtain ⟨τ', hτ', hpos, hcmp'⟩ :=
      BestResponse.exists_small_response hF hv hRep hb u i j σ θ t hσ ht up hτ hcmp
    refine ⟨roundStrat u' τ', roundStrat_isUBitRepresented hu2 hK hτ' hpos, ?_⟩
    have hmem : Function.update σ i τ' ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have hmem' : Function.update σ i (roundStrat u' τ') ∈ boundedProfiles b := by
      intro l
      by_cases hl : l = i
      · subst hl; rw [Function.update_self]; exact roundStrat_mem hτ'
      · rw [Function.update_of_ne hl]; exact (hσ l hl).1
    have h2 := payoff_close hu2 game _ Nat.one_le_two_pow hrew b _ _ hmem hmem' (fun l => by
      by_cases hl : l = i
      · subst hl; right; simp
      · left; simp [Function.update_of_ne hl]) hsmall j
    rw [abs_le] at h2
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp' ⊢
      linarith [h2.2]
    · simp only [↓reduceIte] at hcmp' ⊢
      linarith [h2.1]
  exact ⟨key true, key false⟩

end FMS.Sec7

end
