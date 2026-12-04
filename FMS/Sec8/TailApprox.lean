module

public import FMS.Sec8.TailBestResponse
public import FMS.Sec8.TailEvaluator
public import FMS.Sec7.MainTwo
public import FMS.Statements.Sec8.TailComplexity

/-!
# Theorem 3.3 for parity objectives

`parity_transfer_approx_nash` and `parity_transfer_approx_achieve`: the proofs of Lemma 7.15
(`FMS/Sec7/ApproxCorrect.lean`) and Theorem 3.3 (`FMS/Sec7/MainTwo.lean`) with the parity
payoff. Priorities are not rescaled; the component values are (`parityValue / s`), so the
evaluator estimates `parityPayoff / s` within `[w, w + δ/3)` (`parity_eval_bounds`, from the tail
evaluator and `parity_tailPayoff_div`). In units of the parity payoff the search tolerance is
`3 δ s = ε`:

* Nash, soundness: if an accepted `σ` had a bounded deviation of player `j` above
  `parityPayoff σ j + ε`, Lemma 7.6 for parity (threshold `θ = ε` above the `u`-bit `σ`, error
  `ε/9`) gives a `u'`-bit deviation above `parityPayoff σ j + 8ε/9`, whose estimate exceeds that of
  `σ` by more than `7δ/3`, so the oracle rejects `σ`.
* Nash, completeness: an `ε'`-NE with `ε' < ε/3` gives by Lemma 7.5 for parity (at `ε/3`) a
  `u`-bit `2ε/3`-NE, which no `u'`-bit deviation beats by more than `7δ/3` in the estimates.
* Achieve: the same with Lemma 7.6 (player 2 against `![σ, π]`, threshold `θ - ε`) and
  Lemma 7.5 (achieving, at `ε/3`).

Lemmas 7.2, 7.5 and 7.6 for parity use the frozen `tail_payoff_formula_stmt` and the exact
transfer statements (truth, size and matrix bounds of the parity sentences), so the theorems are
intermediate in those statements; the BPR hypotheses are explicit arguments.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

/-! ### The evaluator on parity values -/

section Eval

variable {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}

/-- Dividing the component values by `s` divides the tail payoff by `s`. -/
theorem tailPayoff_div (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k)
    (value : Finset (Fin k → game.rewards) → ℝ) (s : ℝ) :
    game.tailPayoff σ j (fun l => value l / s) = game.tailPayoff σ j value / s := by
  unfold Game.tailPayoff
  refine MarkovChain.expectedMPR_div (M := game.tailChain σ j value)
    (M' := game.tailChain σ j (fun l => value l / s)) rfl rfl s (fun x y => ?_) _
  simp only [Game.tailChain]
  split_ifs <;> simp

theorem parity_tailPayoff_div (σ : FMProfile k (Fin actions) (Fin signals)) (j : Fin k)
    (s : ℚ) :
    game.tailPayoff σ j (fun l => (((fun j l => game.parityValue j l / s) j l : ℚ) : ℝ)) =
      game.parityPayoff σ j / s := by
  rw [Game.parityPayoff, ← tailPayoff_div]
  congr 1
  funext l
  simp only [Game.parityValue]
  split_ifs <;> push_cast <;> rfl

theorem parity_valueBounded {s : ℚ} (hs : 1 ≤ s) (j : Fin k) :
    ValueBounded G (fun l => (fun j l => game.parityValue j l / s) j l) := by
  intro l
  obtain ⟨hR0, -⟩ := induced_maxReward_spec G
  have hs0 : 0 < s := by linarith
  simp only [Game.parityValue]
  split_ifs
  · constructor
    · have : (0 : ℚ) ≤ 1 / s := by positivity
      linarith
    · have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
      linarith
  · simp only [zero_div]; constructor <;> linarith

/-- The tail evaluator on parity values estimates `parityPayoff / s` within `[w, w + δ/3)`. -/
theorem parity_eval_bounds (hv : G.Valid) (hRep : G.Represents game) {b : Fin k → ℕ}
    {u u' : ℕ} {s δ : ℚ} (hs : 1 ≤ s) {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    (heval : TailSearch.Implements G game (fun j l => game.parityValue j l / s) b u u' δ eval)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {σ : FMProfile k (Fin actions) (Fin signals)} (j : Fin k)
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    game.parityPayoff σ j / s ≤ (eval σ j : ℝ) ∧
      (eval σ j : ℝ) < game.parityPayoff σ j / s + (δ : ℝ) / 3 := by
  have h := tail_implements_bounds hv hRep heval hδ hδ2 j (parity_valueBounded hs j) hσ
  rw [parity_tailPayoff_div] at h
  exact h

end Eval

/-! ### Arithmetic -/

theorem ceil_logb_nine_le (ε : ℚ) (hε : 0 < ε) :
    ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ ≤ (InputNumber.binary ε).bitSize + 2 := by
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hx : 0 < ((ε : ℝ) / 3)⁻¹ := by positivity
  have h1 : ((ε : ℝ) / 9)⁻¹ = 3 * ((ε : ℝ) / 3)⁻¹ := by field_simp; ring
  have h3 : Real.logb 2 3 ≤ 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_two]
    norm_num
  have h4 := Nat.le_ceil (Real.logb 2 ((ε : ℝ) / 3)⁻¹)
  have h5 : (⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ : ℝ) ≤ (InputNumber.binary ε).bitSize := by
    exact_mod_cast ceil_logb_le ε hε
  refine Nat.ceil_le.mpr ?_
  rw [h1, Real.logb_mul (by norm_num) hx.ne']
  push_cast
  linarith

theorem scale_facts {ε : ℚ} (hε : 0 < ε) :
    let s : ℚ := if ε < 1/2 then 1 else 4 * ε
    let δ := ε / (3 * s)
    1 ≤ s ∧ 0 < δ ∧ δ < 1/2 ∧ 3 * δ * s = ε := by
  intro s δ
  have hs : 1 ≤ s := by
    simp only [s]; split_ifs with h
    · exact le_rfl
    · push Not at h; linarith
  refine ⟨hs, by positivity, ?_, by simp only [δ]; field_simp⟩
  simp only [δ, s]
  split_ifs with h
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by push Not at h; nlinarith)]; push Not at h; nlinarith

theorem inputSize_single_le (G : GameInput k states actions signals rewards entries)
    (b : Fin k → ℕ) {x y : InputNumber} {d : ℕ} (h : x.bitSize ≤ y.bitSize + d) :
    G.inputSize b ![x] ≤ G.inputSize b ![y] + d := by
  rw [inputSize_single, inputSize_single]; omega

/-! ### Theorem 3.3 (1) for parity -/

/-- **Theorem 3.3 for parity objectives**, item (1), intermediate in the frozen
`tail_payoff_formula_stmt` and `parity_transfer_exact_nash_stmt`. -/
theorem parity_transfer_approx_nash_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_nash_stmt) :
    Statements.parity_transfer_approx_nash_stmt := by
  intro k hk
  obtain ⟨c5, e5, h5⟩ := parity_small_candidates_nash hQE hS htail hexact k hk
  obtain ⟨c6, e6, h6⟩ := parity_best_response hQE hS htail k
  refine ⟨20 + (c5 + c6) * 4 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game b ε L u u' s δ
  set C := 20 + (c5 + c6) * 4 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b ![InputNumber.binary ε] := rfl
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
  intro hv _hanr hRep hnat _hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by have : (0 : ℚ) < s := by linarith
                               exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  refine ⟨tail_exists_implements hv hRep _ b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => parity_eval_bounds (σ := σ) hv hRep hs1 heval hδ hδ2 j hσ
  -- precisions
  have hε3 : (InputNumber.binary (ε / 3)).bitSize ≤ (InputNumber.binary ε).bitSize + 2 :=
    bitSize_div_three ε
  have hL3 : G.inputSize b ![InputNumber.binary (ε / 3)] ≤ L + 2 :=
    inputSize_single_le G b hε3
  have hu5 : c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b ![InputNumber.binary (ε / 3)] + 1) ^ e5
        ≤ c5 * (4 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 4 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 4 ^ e5 ≤ 4 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary ε] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h3 : (InputNumber.binary ε).bitSize ≤ L := by omega
    have hinv : ((ε : ℝ) / 9)⁻¹ = ((((ε / 9 : ℚ) : ℝ)))⁻¹ := by push_cast; rfl
    calc c6 * (G.inputSize b ![InputNumber.binary ε] + u +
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
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game b u j j σ
      (InputNumber.binary ε) (game.parityPayoff σ j + ε) ((ε : ℝ) / 9) hv hRep
      (fun l _ => hσrep l)
      (Or.inr ⟨σ, j, hσrep, by simp [InputNumber.value]⟩) (by positivity)
      u' hu'6).1 ⟨σ' j, hσ' j, by rw [← hσ'eq]; exact hlt⟩
    refine ⟨j, τ, hτ, ?_⟩
    have hA := (hbd j (update_mixed hσrep j hτ)).1
    have hB := (hbd (σ := σ) j (fun l => Or.inl (hσrep l))).2
    have hdiv : game.parityPayoff σ j / s + 8 * δ / 3 <
        game.parityPayoff (Function.update σ j τ) j / s := by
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
    obtain ⟨σ, hσrep, hσnash⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary (ε / 3)) hv hRep hnat ⟨_, rfl⟩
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
    have hdiv : game.parityPayoff (Function.update σ i τ) i / s ≤
        game.parityPayoff σ i / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    linarith

/-! ### Theorem 3.3 (2) for parity -/

theorem bitSize_sub_le (θ ε : ℚ) :
    (InputNumber.binary (θ - ε)).bitSize ≤
      2 * ((InputNumber.binary θ).bitSize + (InputNumber.binary ε).bitSize) + 4 := by
  have h1 : θ - ε = θ - 3 * (ε / 3) := by ring
  rw [h1]
  have := bitSize_sub_three_mul θ (ε / 3)
  have := bitSize_div_three ε
  omega

/-- **Theorem 3.3 for parity objectives**, item (2), intermediate in the frozen
`tail_payoff_formula_stmt` and `parity_transfer_exact_achieve_stmt`. -/
theorem parity_transfer_approx_achieve_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (htail : Statements.tail_payoff_formula_stmt)
    (hexact : Statements.parity_transfer_exact_achieve_stmt) :
    Statements.parity_transfer_approx_achieve_stmt := by
  obtain ⟨c5, e5, h5⟩ := parity_small_candidates_achieve hQE hS htail hexact
  obtain ⟨c6, e6, h6⟩ := parity_best_response hQE hS htail 2
  refine ⟨20 + (c5 + c6) * 8 ^ (e5 + e6), e5 + e6 + 6, ?_⟩
  intro states actions signals rewards entries G game b θ ε L u u' s δ
  set C := 20 + (c5 + c6) * 8 ^ (e5 + e6) with hCdef
  set E := e5 + e6 + 6 with hEdef
  have hLdef : L = G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) :=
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
  intro hv _hanr hRep hnat _hrew hε
  obtain ⟨hs1, hδ, hδ2, h3δ⟩ := scale_facts hε
  have hsR : (0 : ℝ) < s := by
    have : (0 : ℚ) < s := by linarith
    exact_mod_cast this
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have h3δR : 3 * (δ : ℝ) * s = ε := by exact_mod_cast h3δ
  have hθs : ((θ / s : ℚ) : ℝ) = (θ : ℝ) / s := by push_cast; rfl
  refine ⟨tail_exists_implements hv hRep _ b u u' hδ hδ2, fun eval heval => ?_⟩
  have hbd := fun {σ} j hσ => parity_eval_bounds (σ := σ) hv hRep hs1 heval hδ hδ2 j hσ
  -- precisions
  have hL3 : G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) ≤ L + 2 := by
    have := bitSize_div_three ε
    rw [inputSize_decision]; omega
  have hu5 : c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
      (InputNumber.binary (ε / 3))) + 1) ^ e5 ≤ u := by
    rw [hudef]
    calc c5 * (G.inputSize b (decisionNumbers (InputNumber.binary θ)
          (InputNumber.binary (ε / 3))) + 1) ^ e5
        ≤ c5 * (8 * (L + 1)) ^ e5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = c5 * 8 ^ e5 * (L + 1) ^ e5 := by rw [mul_pow]; ring
      _ ≤ C * (L + 1) ^ E := poly_mono (by
          have : 8 ^ e5 ≤ 8 ^ (e5 + e6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show c5 ≤ c5 + c6 by omega) this
          omega) (by omega) le_rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 9)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    rw [hu'def]
    have h2 := ceil_logb_nine_le ε hε
    have h4 : G.inputSize b ![InputNumber.binary (θ - ε)] ≤ 2 * L + 4 := by
      have := bitSize_sub_le θ ε
      rw [inputSize_single]; omega
    calc c6 * (G.inputSize b ![InputNumber.binary (θ - ε)] + u +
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
    obtain ⟨τ, hτ, hτpay⟩ := (h6 states actions signals rewards entries G game b u 1 0 ![σ, π]
      (InputNumber.binary (θ - ε)) ((θ : ℝ) - ε) ((ε : ℝ) / 9) hv hRep
      (fun l hl => by
        fin_cases l
        · simpa using hσrep
        · exact absurd rfl hl)
      (Or.inl (by simp [InputNumber.value])) (by positivity)
      u' hu'6).2 ⟨π, hπ 1, by rw [hupd]; linarith⟩
    rw [hupd] at hτpay
    refine ⟨τ, hτ, ?_⟩
    have hB := (hbd 0 (hpair hσrep hτ)).2
    have hdiv : game.parityPayoff ![σ, τ] 0 / s + 8 * δ / 3 < (θ : ℝ) / s := by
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
    obtain ⟨σ, hσrep, ⟨π1, hπ1⟩, hσge⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary θ) (InputNumber.binary (ε / 3)) hv hRep hnat ⟨_, rfl⟩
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
    have hdiv : (θ : ℝ) / s ≤ game.parityPayoff ![σ, τ] 0 / s + 2 * δ := by
      rw [div_add' _ _ _ hsR.ne', div_le_div_iff_of_pos_right hsR]
      have : 2 * (δ : ℝ) * s = 2 * (ε / 3) := by rw [← h3δR]; ring
      linarith
    have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
    linarith

end FMS.Sec8

end
