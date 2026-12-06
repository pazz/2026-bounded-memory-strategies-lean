module

public import FMS.Sec8.TailApprox
public import FMS.Sec8.TailEvaluatorBound
public import FMS.Defs.Applications.PayoffSentence

@[expose] public section

namespace FMS.Sec8.TailApproxAssembly

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

/-- The input and rational component values of a tail objective, with a bound for the evaluator. -/
structure Objective (k : ℕ) where
  Condition : Type
  length : Condition → ℕ
  value : ∀ {states actions signals : ℕ} (game : Game k (Fin states) (Fin actions) (Fin signals)),
    Condition → Fin k → Finset (Fin k → game.rewards) → ℚ
  bound : Condition → ℚ → ℚ
  bound_nonneg : ∀ cond s, 0 ≤ bound cond s
  value_bound : ∀ {states actions signals : ℕ} (game : Game k (Fin states) (Fin actions)
    (Fin signals)) (cond : Condition) {s : ℚ}, 1 ≤ s → ∀ j l, |value game cond j l / s| ≤ bound cond s

variable {k states actions signals rewards entries : ℕ}

noncomputable def Objective.pay (O : Objective k) (game : Game k (Fin states) (Fin actions)
    (Fin signals)) (cond : O.Condition) (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k) : ℝ :=
  game.tailPayoff σ j fun l => (O.value game cond j l : ℝ)

private theorem eval_bounds (O : Objective k) (cond : O.Condition)
    {G : GameInput k states actions signals rewards entries}
    {game : Game k (Fin states) (Fin actions) (Fin signals)}
    (hv : G.Valid) (hRep : G.Represents game)
    {b : Fin k → ℕ} {u u' : ℕ} {s δ : ℚ} (hs : 1 ≤ s)
    {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    (heval : TailSearch.ImplementsC G game (fun j l => O.value game cond j l / s)
      (O.bound cond s) b u u' δ eval)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {σ : FMProfile k (Fin actions) (Fin signals)} (j : Fin k)
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    O.pay game cond σ j / s ≤ (eval σ j : ℝ) ∧
      (eval σ j : ℝ) < O.pay game cond σ j / s + (δ : ℝ) / 3 := by
  have h := tail_implementsC_bounds hv hRep (O.bound_nonneg cond s) heval hδ hδ2 j
    (O.value_bound game cond hs j) hσ
  change game.tailPayoff σ j (fun l => ((O.value game cond j l / s : ℚ) : ℝ)) ≤ _ ∧ _ at h
  simp only [Rat.cast_div, tailPayoff_div] at h
  exact h

def NashCandidates {k : ℕ} (O : Objective k) : Prop :=
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals)) (cond : O.Condition) (b : Fin k → ℕ) (ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b ![ε] + O.length cond + 1) ^ e ≤ u →
          (∃ σ : FMProfile k (Fin actions) (Fin signals),
            IsEpsNashWrtPayoff (fun σ j => O.pay game cond σ j) (boundedProfiles b)
              (ε.value : ℝ) σ) →
          ∃ σ : FMProfile k (Fin actions) (Fin signals),
            FMProfile.IsUBitRepresented σ u b ∧
            IsEpsNashWrtPayoff (fun σ j => O.pay game cond σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) σ

def AchieveCandidates (O : Objective 2) : Prop :=
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals)) (cond : O.Condition) (b : Fin 2 → ℕ)
      (θ ε : InputNumber),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∃ q, ε = InputNumber.binary q) → 0 < ε.value →
        ∀ u : ℕ, c * (G.inputSize b (decisionNumbers θ ε) + O.length cond + 1) ^ e ≤ u →
          (∃ τ : FMStrategy (Fin actions) (Fin signals),
            EpsAchievesWrtPayoff (fun σ j => O.pay game cond σ j) (boundedProfiles b)
              (ε.value : ℝ) (θ.value : ℝ) τ) →
          ∃ τ : FMStrategy (Fin actions) (Fin signals),
            τ.IsUBitRepresented u (b 0) ∧
            EpsAchievesWrtPayoff (fun σ j => O.pay game cond σ j) (boundedProfiles b)
              (2 * (ε.value : ℝ)) (θ.value : ℝ) τ

def Responses {k : ℕ} (O : Objective k) : Prop :=
    ∃ c e : ℕ, ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (cond : O.Condition) (b : Fin k → ℕ) (u : ℕ) (i j : Fin k) (σ : FMProfile k (Fin actions) (Fin signals))
      (θ : InputNumber) (t ε : ℝ),
      G.Valid → G.Represents game → (∀ r, ∃ q, G.reward r = InputNumber.binary q) →
      (∀ l, l ≠ i → (σ l).IsUBitRepresented u (b l)) →
      (t = θ.value ∨ ∃ (ρ : FMProfile k (Fin actions) (Fin signals)) (l : Fin k),
        FMProfile.IsUBitRepresented ρ u b ∧ t = O.pay game cond ρ l + θ.value) →
      0 < ε →
        ∀ u' : ℕ, c * (G.inputSize b ![θ] + O.length cond + u + ⌈Real.logb 2 ε⁻¹⌉₊ + 1) ^ e ≤ u' →
          ((∃ τ ∈ boundedStrategies (b i), t < O.pay game cond (Function.update σ i τ) j) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                t - ε < O.pay game cond (Function.update σ i τ) j) ∧
          ((∃ τ ∈ boundedStrategies (b i), O.pay game cond (Function.update σ i τ) j < t) →
            ∃ τ : FMStrategy (Fin actions) (Fin signals),
              τ.IsUBitRepresented u' (b i) ∧
                O.pay game cond (Function.update σ i τ) j < t + ε)

/-- Search correctness for the Nash problem. -/
theorem approx_nash {k : ℕ} (O : Objective k)
    (hcand : NashCandidates O) (hresp : Responses O) :
   ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput k states actions signals rewards entries)
      (game : Game k (Fin states) (Fin actions) (Fin signals))
      (cond : O.Condition) (b : Fin k → ℕ) (ε : ℚ),
      let L := G.inputSize b ![InputNumber.binary ε] + O.length cond
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMProfile k (Fin actions) (Fin signals), FMProfile.IsUBitRepresented σ u b →
        ∃ enc : ∀ i, EncodedStrategy (σ i), (∀ i, (enc i).Fits u) ∧
          1 + u + ∑ i, (enc i).bitSize ≤ ApproxSearch.profileBits actions signals b u) ∧
      (∀ (i : Fin k) (τ : FMStrategy (Fin actions) (Fin signals)),
        τ.IsUBitRepresented u' (b i) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          2 + k.size + u' + enc.bitSize ≤ ApproxSearch.deviationBits actions signals b u') ∧
      ApproxSearch.profileBits actions signals b u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.deviationBits actions signals b u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.ImplementsC G game (fun j l => O.value game cond j l / s) (O.bound cond s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.ImplementsC G game (fun j l => O.value game cond j l / s) (O.bound cond s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.NashAccepts eval b δ u u' σ →
              σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                (∀ i, i ≠ j → σ' i = σ i) → O.pay game cond σ' j ≤ O.pay game cond σ j + ε) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, σ ∈ boundedProfiles b ∧ ∀ σ' ∈ boundedProfiles b, ∀ j : Fin k,
                  (∀ i, i ≠ j → σ' i = σ i) →
                    O.pay game cond σ' j ≤ O.pay game cond σ j + ε') →
              ApproxSearch.NashSucceeds eval b δ u u')) := by
  obtain ⟨c5, e5, h5⟩ := hcand
  obtain ⟨c6, e6, h6⟩ := hresp
  refine ⟨20 + (c5 + c6) * 4 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game cond b ε L u u' s δ
  set C := 20 + (c5 + c6) * 4 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b ![InputNumber.binary ε] + O.length cond := rfl
  have hudef : u = C * (L + 1) ^ E := rfl
  have hu'def : u' = C * (L + u + 1) ^ E := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_single G b (InputNumber.binary ε)
  have hkL : k ≤ L := by omega
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ E := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hsum := strategyBits_sum_le actions signals b u (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hsum' := strategyBits_sum_le actions signals b u' (L + u' + 1) (by omega) (by omega)
    (fun i => by have := hbL i; omega) (by omega) (by omega) (by omega)
  have hY6 : L + u' + 1 ≤ (L + u' + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hYe : (L + u' + 1) ^ 6 ≤ (L + u' + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 20 * (L + u' + 1) ^ E ≤ C * (L + u' + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
  have hksize : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    have h := fun i => exists_encoding_fits (hσ i) (le_refl u)
    choose enc hfit using h
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.profileBits
    have hb := fun i => ApproxSearch.bitSize_le_strategyBits (enc i) (hσ i).1 (hfit i)
    simp only [Fintype.card_fin] at hb
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
    omega
  · intro i τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    unfold ApproxSearch.deviationBits
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simp only [Fintype.card_fin] at hb
    have := Finset.single_le_sum
      (f := fun i => ApproxSearch.strategyBits actions signals (b i) u')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · unfold ApproxSearch.profileBits
    omega
  · unfold ApproxSearch.deviationBits
    omega
  intro hv _hanr hRep hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by have : (0 : ℚ) < s := by linarith
                               exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  refine ⟨tail_exists_implementsC hv hRep _ (O.bound_nonneg cond s) b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => eval_bounds O cond (σ := σ) hv hRep hs1 heval hδ hδ2 j hσ
  -- precisions
  have hε3 : (InputNumber.binary (ε / 3)).bitSize ≤ (InputNumber.binary ε).bitSize + 2 :=
    bitSize_div_three ε
  have hL3 : G.inputSize b ![InputNumber.binary (ε / 3)] ≤ L + 2 :=
    (inputSize_single_le G b hε3).trans (by omega)
  have hu5 : c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + O.length cond + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + O.length cond + 1) ^ e5
        ≤ c5 * (4 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 4 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 4 ^ e5 ≤ 4 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary ε] + O.length cond + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h3 : (InputNumber.binary ε).bitSize ≤ L := by omega
    have hinv : ((ε : ℝ) / 9)⁻¹ = ((((ε / 9 : ℚ) : ℝ)))⁻¹ := by push_cast; rfl
    calc c6 * (G.inputSize b ![InputNumber.binary ε] + O.length cond + u +
          ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (4 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 4 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ C * (L + u + 1) ^ E := poly_mono (by
          have : 4 ^ e6 ≤ 4 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c6 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  refine ⟨?_, ?_⟩
  · -- soundness: every accepted profile is an `ε`-NE
    rintro σ ⟨hσrep, hnot⟩
    refine ⟨fun i => (hσrep i).1, ?_⟩
    intro σ' hσ' j hj
    by_contra hlt
    push Not at hlt
    apply hnot
    have hσ'eq : σ' = Function.update σ j (σ' j) := by
      funext l
      by_cases hl : l = j
      · subst hl; simp
      · rw [Function.update_of_ne hl]; exact hj l hl
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game cond b u j j σ
      (InputNumber.binary ε) (O.pay game cond σ j + ε) ((ε : ℝ) / 9) hv hRep hrew
      (fun l _ => hσrep l)
      (Or.inr ⟨σ, j, hσrep, by simp [InputNumber.value]⟩) (by positivity)
      u' hu'6).1 ⟨σ' j, hσ' j, by rw [← hσ'eq]; exact hlt⟩
    refine ⟨j, τ, hτ, ?_⟩
    have hA := (hbd j (update_mixed hσrep j hτ)).1
    have hB := (hbd (σ := σ) j (fun l => Or.inl (hσrep l))).2
    have hdiv : O.pay game cond σ j / s + 8 * δ / 3 <
        O.pay game cond (Function.update σ j τ) j / s := by
      rw [div_add' _ _ _ hsR.ne', div_lt_div_iff_of_pos_right hsR]
      have : 8 * (δ : ℝ) / 3 * s = 8 * ε / 9 := by rw [← h3δR]; ring
      linarith
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((eval (Function.update σ j τ) j - eval σ j : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · -- completeness: an `ε'`-NE with `ε' < ε/3` gives an accepting guess
    rintro ⟨ε', hε'0, hε'lt, σ0, hσ0, hσ0nash⟩
    have hε3R : ((InputNumber.binary (ε / 3)).value : ℝ) = (ε : ℝ) / 3 := by
      simp [InputNumber.value]
    obtain ⟨σ, hσrep, hσnash⟩ := h5 states actions signals rewards entries G game cond b
      (InputNumber.binary (ε / 3)) hv hRep hrew ⟨_, rfl⟩
      (by simp only [InputNumber.value]; positivity) u hu5
      ⟨σ0, hσ0, fun σ' h' j hj => by
        have := hσ0nash σ' h' j hj
        rw [hε3R]; linarith⟩
    refine ⟨σ, hσrep, ?_⟩
    rintro ⟨i, τ, hτ, hgt⟩
    have hle := hσnash.2 (Function.update σ i τ)
      (fun l => by
        by_cases hl : l = i
        · subst hl; simpa using hτ.1
        · rw [Function.update_of_ne hl]; exact (hσrep l).1)
      i (fun l hl => Function.update_of_ne hl _ _)
    rw [hε3R] at hle
    have hA := (hbd i (update_mixed hσrep i hτ)).2
    have hB := (hbd (σ := σ) i (fun l => Or.inl (hσrep l))).1
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((eval (Function.update σ i τ) i - eval σ i : ℚ) : ℝ) := by
      exact_mod_cast hgt
    push_cast at this
    have hdiv : O.pay game cond (Function.update σ i τ) i / s ≤
        O.pay game cond σ i / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    linarith

/-! ### Theorem 3.3 (2) -/

/-- Search correctness for the two-player threshold problem. -/
theorem approx_achieve (O : Objective 2)
    (hcand : AchieveCandidates O) (hresp : Responses O) :
  ∃ c e : ℕ,
    ∀ (states actions signals rewards entries : ℕ)
      (G : GameInput 2 states actions signals rewards entries)
      (game : Game 2 (Fin states) (Fin actions) (Fin signals))
      (cond : O.Condition) (b : Fin 2 → ℕ) (θ ε : ℚ),
      let L := G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) + O.length cond
      let u := c * (L + 1) ^ e
      let u' := c * (L + u + 1) ^ e
      let s : ℚ := if ε < 1/2 then 1 else 4 * ε
      let δ := ε / (3 * s)
      (∀ σ : FMStrategy (Fin actions) (Fin signals), σ.IsUBitRepresented u (b 0) →
        ∃ enc : EncodedStrategy σ, enc.Fits u ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 0) u) ∧
      (∀ τ : FMStrategy (Fin actions) (Fin signals), τ.IsUBitRepresented u' (b 1) →
        ∃ enc : EncodedStrategy τ, enc.Fits u' ∧
          enc.bitSize ≤ ApproxSearch.strategyBits actions signals (b 1) u') ∧
      ApproxSearch.strategyBits actions signals (b 0) u ≤ c * (L + u' + 1) ^ e ∧
      ApproxSearch.strategyBits actions signals (b 1) u' ≤ c * (L + u' + 1) ^ e ∧
      (G.Valid → G.HasANR → G.Represents game →
        (∀ r, ∃ q, G.reward r = InputNumber.binary q) → 0 < ε →
          (∃ eval, TailSearch.ImplementsC G game (fun j l => O.value game cond j l / s) (O.bound cond s)
            b u u' δ eval) ∧
          ∀ eval, TailSearch.ImplementsC G game (fun j l => O.value game cond j l / s) (O.bound cond s)
              b u u' δ eval →
            (∀ σ, ApproxSearch.AchieveAccepts eval b (θ / s) δ u u' σ →
              (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                (θ : ℝ) - ε ≤ O.pay game cond ![σ, π] 0) ∧
            ((∃ ε' : ℝ, 0 ≤ ε' ∧ ε' < (ε : ℝ) / 3 ∧
                ∃ σ, (∃ π, ![σ, π] ∈ boundedProfiles b) ∧ ∀ π, ![σ, π] ∈ boundedProfiles b →
                  (θ : ℝ) - ε' ≤ O.pay game cond ![σ, π] 0) →
              ApproxSearch.AchieveSucceeds eval b (θ / s) δ u u')) := by
  obtain ⟨c5, e5, h5⟩ := hcand
  obtain ⟨c6, e6, h6⟩ := hresp
  refine ⟨20 + (c5 + c6) * 8 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game cond b θ ε L u u' s δ
  set C := 20 + (c5 + c6) * 8 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) +
      O.length cond :=
    rfl
  have hudef : u = C * (L + 1) ^ E := rfl
  have hu'def : u' = C * (L + u + 1) ^ E := rfl
  have hgs := le_gameSize G
  have hLsplit := inputSize_decision G b (InputNumber.binary θ) (InputNumber.binary ε)
  have haL : actions ≤ L := by omega
  have hsL : signals ≤ L := by omega
  have hbL : ∀ i, b i ≤ L := fun i => by have := le_boundSum b i; omega
  have huu' : u ≤ u' := by
    rw [hu'def]
    calc u ≤ L + u + 1 := by omega
      _ ≤ (L + u + 1) ^ E := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hY5 : (L + u' + 1) ^ 5 ≤ (L + u' + 1) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hYc : 16 * (L + u' + 1) ^ E ≤ C * (L + u' + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hσ (le_refl u)
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hσ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · intro τ hτ
    obtain ⟨enc, hfit⟩ := exists_encoding_fits hτ (le_refl u')
    refine ⟨enc, hfit, ?_⟩
    have hb := ApproxSearch.bitSize_le_strategyBits enc hτ.1 hfit
    simpa only [Fintype.card_fin] using hb
  · have := strategyBits_le (a := actions) (sg := signals) (bb := b 0) (v := u)
      (Y := L + u' + 1) (by omega) (by omega) (by have := hbL 0; omega) (by omega) (by omega)
    omega
  · have := strategyBits_le (a := actions) (sg := signals) (bb := b 1) (v := u')
      (Y := L + u' + 1) (by omega) (by omega) (by have := hbL 1; omega) (by omega) (by omega)
    omega
  intro hv _hanr hRep hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by
    have : (0 : ℚ) < s := by linarith
    exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  have hθs : ((θ / s : ℚ) : ℝ) = (θ : ℝ) / s := by push_cast; rfl
  refine ⟨tail_exists_implementsC hv hRep _ (O.bound_nonneg cond s) b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => eval_bounds O cond (σ := σ) hv hRep hs1 heval hδ hδ2 j hσ
  -- precisions
  have hL3 : G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) ≤ L + 2 := by
    have := bitSize_div_three ε
    rw [inputSize_decision]; omega
  have hu5 : c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) + O.length cond + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
          (InputNumber.binary (ε / 3))) + O.length cond + 1) ^ e5
        ≤ c5 * (8 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 8 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 8 ^ e5 ≤ 8 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + O.length cond + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h4 : G.inputSize b ![InputNumber.binary (θ - ε)] ≤ 2 * L + 4 := by
      have := bitSize_sub_le θ ε
      rw [inputSize_single]; omega
    calc c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + O.length cond + u +
          ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (8 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 8 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ C * (L + u + 1) ^ E := poly_mono (by
          have : 8 ^ e6 ≤ 8 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c6 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hpair : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)},
      σ.IsUBitRepresented u (b 0) → τ.IsUBitRepresented u' (b 1) →
      ∀ i, (![σ, τ] i).IsUBitRepresented u (b i) ∨ (![σ, τ] i).IsUBitRepresented u' (b i) := by
    intro σ τ hσ hτ i
    fin_cases i
    · left; simpa using hσ
    · right; simpa using hτ
  have hadm : ∀ {σ τ : FMStrategy (Fin actions) (Fin signals)}, σ ∈ boundedStrategies (b 0) →
      τ ∈ boundedStrategies (b 1) → ![σ, τ] ∈ boundedProfiles b := by
    intro σ τ hσ hτ i
    fin_cases i
    · simpa using hσ
    · simpa using hτ
  refine ⟨?_, ?_⟩
  · -- soundness: every accepted strategy `ε`-achieves `θ`
    rintro σ ⟨hσrep, ⟨τ0, hτ0⟩, hnot⟩
    refine ⟨⟨τ0, hadm hσrep.1 hτ0⟩, ?_⟩
    intro π hπ
    by_contra hlt
    push Not at hlt
    apply hnot
    have hupd : ∀ τ : FMStrategy (Fin actions) (Fin signals),
        Function.update ![σ, π] 1 τ = ![σ, τ] := by
      intro τ
      funext i
      fin_cases i <;> simp
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game cond b u 1 0 ![σ, π]
      (InputNumber.binary (θ - ε)) ((θ : ℝ) - ε) ((ε : ℝ) / 9) hv hRep hrew
      (fun l hl => by
        fin_cases l
        · simpa using hσrep
        · exact absurd rfl hl)
      (Or.inl (by simp [InputNumber.value])) (by positivity)
      u' hu'6).2 ⟨π, hπ 1, by rw [hupd]; linarith⟩
    rw [hupd] at hτpay
    refine ⟨τ, hτ, ?_⟩
    have hB := (hbd 0 (hpair hσrep hτ)).2
    have hdiv : O.pay game cond ![σ, τ] 0 / s + 8 * δ / 3 < (θ : ℝ) / s := by
      rw [div_add' _ _ _ hsR.ne', div_lt_div_iff_of_pos_right hsR]
      have : 8 * (δ : ℝ) / 3 * s = 8 * ε / 9 := by rw [← h3δR]; ring
      linarith
    have : ((7 / 3 : ℚ) * δ : ℝ) < ((θ / s - eval ![σ, τ] 0 : ℚ) : ℝ) := by
      push_cast
      rw [show ((θ : ℝ) / (s : ℝ)) = (θ : ℝ) / s from rfl]
      linarith
    exact_mod_cast this
  · -- completeness: an `ε'`-achieving strategy with `ε' < ε/3` gives an accepting guess
    rintro ⟨ε', hε'0, hε'lt, σ0, ⟨π0, hπ0⟩, hσ0⟩
    have hε3R : ((InputNumber.binary (ε / 3)).value : ℝ) = (ε : ℝ) / 3 := by
      simp [InputNumber.value]
    obtain ⟨σ, hσrep, ⟨π1, hπ1⟩, hσge⟩ := h5 states actions signals rewards entries G game cond b
      (InputNumber.binary θ) (InputNumber.binary (ε / 3)) hv hRep hrew ⟨_, rfl⟩
      (by simp only [InputNumber.value]; positivity) u hu5
      ⟨σ0, ⟨π0, hπ0⟩, fun π hπ => by
        have := hσ0 π hπ
        rw [hε3R]; simp only [InputNumber.value]; linarith⟩
    refine ⟨σ, hσrep, ⟨π1, by simpa using hπ1 1⟩, ?_⟩
    rintro ⟨τ, hτ, hgt⟩
    have hle := hσge τ (hadm hσrep.1 hτ.1)
    rw [hε3R] at hle
    simp only [InputNumber.value] at hle
    have hA := (hbd 0 (hpair hσrep hτ)).1
    have : 7 / 3 * (δ : ℝ) < (θ : ℝ) / s - (eval ![σ, τ] 0 : ℝ) := by
      have h' := (Rat.cast_lt (K := ℝ)).mpr hgt
      rw [Rat.cast_mul, Rat.cast_sub, hθs] at h'
      have h73 : ((7 / 3 : ℚ) : ℝ) = 7 / 3 := by norm_num
      rwa [h73] at h'
    have hdiv : (θ : ℝ) / s ≤ O.pay game cond ![σ, τ] 0 / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
    linarith

end FMS.Sec8.TailApproxAssembly

end
