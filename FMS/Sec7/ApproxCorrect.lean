module

public import FMS.Sec7.Evaluator
public import FMS.Sec7.SmallCandidates
public import FMS.Sec7.BestResponse

/-!
# Lemma 7.15: correctness of the two searches

Paper: the proof of Lemma 7.15.

The proof follows the paper. The evaluator is sound (`approx_evaluator_sound_of`): every value
lies in `[w, w + ε/3)` for the exact payoff `w`.

* Nash, item 2: Lemma 7.5 gives a `u`-bit represented `2ε`-NE `σ`. For every `u'`-bit
  deviation `τ` of player `i`, `ŵ₂ - ŵ₁ < w₂ + ε/3 - w₁ ≤ 7ε/3`, so `σ` is accepted.
* Nash, item 1: if an accepted `σ` is not a `3ε`-NE, some bounded deviation of a player `i`
  beats `t = w₁ + 3ε`. Lemma 7.6 (part 1, threshold `θ = 3ε` offset from the `u`-bit profile
  `σ`, error `ε/3`) gives a `u'`-bit deviation with value `> w₁ + 8ε/3`, so
  `ŵ₂ - ŵ₁ > 7ε/3` and the oracle rejects `σ`.
* Achieve: the same with Lemma 7.5 (achieving) and Lemma 7.6 (part 2, `i = 2`, `j = 1`,
  threshold `θ - 3ε`).

The precisions: `u ≥ c(L+1)^e` dominates Lemma 7.5's threshold, and `u' ≥ c(L+u+1)^e`
dominates Lemma 7.6's threshold, as the encodings of `3ε` and `θ - 3ε` are linear in `L`
(`bitSize_binary_le_of_eq`) and `⌈log₂(3/ε)⌉ ≤ L` (`ceil_logb_le`).

Lemmas 7.13 and 7.14 are premises, so the theorems are intermediate:
`lemma_7_15_nash_of`, `lemma_7_15_achieve_of`. Lemmas 7.5 and 7.6 take the BPR
hypotheses `QuantifierEliminationBound`, `SamplePointBound`.
-/

@[expose] public section

namespace FMS.Sec7

open FMS FMS.FOR.ExFOR

/-! ### Encoding lengths of derived binary rationals -/

section Sizes

/-- A rational `n / d` has a binary encoding of length at most `2 + A + B` when
`|n| < 2^A` and `|d| < 2^B`. -/
theorem bitSize_binary_le_of_eq {q : ℚ} (n d : ℤ) (hd : d ≠ 0) (hq : q = n / d) {A B : ℕ}
    (hn : n.natAbs < 2 ^ A) (hd' : d.natAbs < 2 ^ B) :
    (InputNumber.binary q).bitSize ≤ 2 + A + B := by
  have hq' : q = Rat.divInt n d := by rw [hq, Rat.divInt_eq_div]
  have hnum : q.num.natAbs ≤ n.natAbs := by
    by_cases hn0 : n = 0
    · subst hn0; simp [hq']
    · rw [hq']
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn0)
        (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd))
  have hden : q.den ≤ d.natAbs := by
    rw [hq']
    refine Nat.le_of_dvd (Int.natAbs_pos.mpr hd) ?_
    have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)
    simpa using this
  have h1 : q.num.natAbs.size ≤ A := Nat.size_le.mpr (lt_of_le_of_lt hnum hn)
  have h2 : q.den.size ≤ B := Nat.size_le.mpr (lt_of_le_of_lt hden hd')
  simp only [InputNumber.bitSize]
  omega

theorem natAbs_num_lt (q : ℚ) : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _

theorem den_lt (q : ℚ) : ((q.den : ℤ)).natAbs < 2 ^ q.den.size := by
  simpa using Nat.lt_size_self q.den

theorem bitSize_binary_eq (q : ℚ) :
    (InputNumber.binary q).bitSize = 2 + q.num.natAbs.size + q.den.size := rfl

theorem bitSize_three_mul (q : ℚ) :
    (InputNumber.binary (3 * q)).bitSize ≤ (InputNumber.binary q).bitSize + 2 := by
  have h := bitSize_binary_le_of_eq (q := 3 * q) (3 * q.num) q.den (by exact_mod_cast q.den_ne_zero)
    (by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; ring)
    (A := q.num.natAbs.size + 2) (B := q.den.size)
    (by
      have := natAbs_num_lt q
      rw [Int.natAbs_mul, pow_add]
      norm_num
      omega)
    (den_lt q)
  simp only [bitSize_binary_eq] at h ⊢
  omega

theorem bitSize_div_three (q : ℚ) :
    (InputNumber.binary (q / 3)).bitSize ≤ (InputNumber.binary q).bitSize + 2 := by
  have h := bitSize_binary_le_of_eq (q := q / 3) q.num (3 * q.den)
    (by have := q.den_ne_zero; omega)
    (by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; ring)
    (A := q.num.natAbs.size) (B := q.den.size + 2)
    (natAbs_num_lt q)
    (by
      have := Nat.lt_size_self q.den
      rw [Int.natAbs_mul, pow_add]
      norm_num
      omega)
  simp only [bitSize_binary_eq] at h ⊢
  omega

theorem bitSize_sub_three_mul (θ ε : ℚ) :
    (InputNumber.binary (θ - 3 * ε)).bitSize ≤
      2 * ((InputNumber.binary θ).bitSize + (InputNumber.binary ε).bitSize) := by
  set A := θ.num.natAbs.size
  set C := θ.den.size
  set B := ε.num.natAbs.size
  set D := ε.den.size
  have hA := natAbs_num_lt θ
  have hB := natAbs_num_lt ε
  have hC := Nat.lt_size_self θ.den
  have hD := Nat.lt_size_self ε.den
  have h := bitSize_binary_le_of_eq (q := θ - 3 * ε)
    (θ.num * ε.den - 3 * ε.num * θ.den) (θ.den * ε.den)
    (by have := θ.den_ne_zero; have := ε.den_ne_zero; positivity)
    (by
      conv_lhs => rw [← Rat.num_div_den θ, ← Rat.num_div_den ε]
      have := θ.den_ne_zero; have := ε.den_ne_zero
      push_cast
      field_simp)
    (A := A + B + C + D + 3) (B := C + D)
    (by
      calc (θ.num * ε.den - 3 * ε.num * θ.den).natAbs
          ≤ θ.num.natAbs * ε.den + 3 * ε.num.natAbs * θ.den := by
            refine (Int.natAbs_sub_le _ _).trans ?_
            simp [Int.natAbs_mul]
        _ < 2 ^ (A + B + C + D + 3) := by
            have h1 : θ.num.natAbs * ε.den < 2 ^ (A + D) := by
              rw [pow_add]
              exact Nat.mul_lt_mul'' hA hD
            have h2 : ε.num.natAbs * θ.den < 2 ^ (B + C) := by
              rw [pow_add]
              exact Nat.mul_lt_mul'' hB hC
            have h3 : 2 ^ (A + D) ≤ 2 ^ (A + B + C + D) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h4 : 2 ^ (B + C) ≤ 2 ^ (A + B + C + D) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h5 : 2 ^ (A + B + C + D + 3) = 8 * 2 ^ (A + B + C + D) := by ring
            have h6 : 3 * ε.num.natAbs * θ.den = 3 * (ε.num.natAbs * θ.den) := by ring
            omega)
    (by
      rw [Int.natAbs_mul, pow_add]
      simpa using Nat.mul_lt_mul'' hC hD)
  simp only [bitSize_binary_eq] at h ⊢
  omega

/-- `⌈log₂ (3/ε)⌉` is bounded by the encoding length of the binary rational `ε > 0`. -/
theorem ceil_logb_le (ε : ℚ) (hε : 0 < ε) :
    ⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ ≤ (InputNumber.binary ε).bitSize := by
  rw [bitSize_binary_eq]
  have hnum : (1 : ℝ) ≤ ε.num := by exact_mod_cast Rat.num_pos.mpr hε
  have hden := Nat.lt_size_self ε.den
  have hεeq : (ε : ℝ) = ε.num / ε.den := by
    exact_mod_cast (Rat.num_div_den ε).symm
  have hdpos : (0 : ℝ) < ε.den := by exact_mod_cast ε.den_pos
  have hεpos : (0 : ℝ) < ε := by exact_mod_cast hε
  refine Nat.ceil_le.mpr ?_
  have hx : 0 < ((ε : ℝ) / 3)⁻¹ := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx]
  have : ((ε : ℝ) / 3)⁻¹ ≤ 3 * ε.den := by
    rw [inv_div, div_le_iff₀ hεpos, hεeq, mul_div_assoc', le_div_iff₀ hdpos]
    nlinarith
  refine this.trans ?_
  have h2 : (3 : ℝ) * ε.den ≤ (2 : ℝ) ^ (ε.den.size + 2) := by
    have : 3 * ε.den ≤ 2 ^ (ε.den.size + 2) := by rw [pow_add]; omega
    exact_mod_cast this
  refine h2.trans ?_
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  linarith [show (0 : ℝ) ≤ (ε.num.natAbs.size : ℝ) from Nat.cast_nonneg _]

theorem inputSize_single {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (x : InputNumber) :
    G.inputSize b ![x] = G.gameSize + (List.ofFn fun i => 1 + b i).sum + x.bitSize := by
  simp [GameInput.inputSize]

theorem inputSize_decision {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ) (θ ε : InputNumber) :
    G.inputSize b (decisionNumbers θ ε) =
      G.gameSize + (List.ofFn fun i => 1 + b i).sum + (θ.bitSize + ε.bitSize) := by
  simp [GameInput.inputSize, decisionNumbers, List.ofFn_succ]

/-- Monotonicity of `c * (x + 1) ^ e` in all three parameters. -/
theorem poly_mono {c c' e e' x x' : ℕ} (hc : c ≤ c') (he : e ≤ e') (hx : x ≤ x') :
    c * (x + 1) ^ e ≤ c' * (x' + 1) ^ e' := by
  apply Nat.mul_le_mul hc
  calc (x + 1) ^ e ≤ (x' + 1) ^ e := Nat.pow_le_pow_left (by omega) _
    _ ≤ (x' + 1) ^ e' := Nat.pow_le_pow_right (by omega) he

end Sizes

/-! ### The evaluator on the search profiles -/

section Eval

variable {k states actions signals rewards entries : ℕ}
  {G : GameInput k states actions signals rewards entries}
  {game : Game k (Fin states) (Fin actions) (Fin signals)}

/-- An implementing evaluator exists. -/
theorem exists_implements (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) (b : Fin k → ℕ) (u u' : ℕ) (ε : ℚ)
    (hv : G.Valid) (hanr : G.HasANR) (hRep : G.Represents game)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) (hε : 0 < ε) (hε2 : ε < 1/2) :
    ∃ eval, ApproxSearch.Implements G game b u u' ε eval := by
  classical
  have hex := approx_evaluator_exists_of h713 h714
  refine ⟨fun σ j => if h : ∀ i, (σ i).IsUBitRepresented u (b i) ∨
      (σ i).IsUBitRepresented u' (b i) then
      (hex k states actions signals rewards entries G game b u u' ε σ j hv hanr hRep hrew hε hε2
        h).choose else 0, ?_⟩
  intro σ j h
  simp only [dif_pos h]
  exact Exists.choose_spec _

/-- An implementing evaluator is within `[w, w + ε/3)` on the search profiles. -/
theorem implements_bounds (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) {b : Fin k → ℕ} {u u' : ℕ} {ε : ℚ}
    {eval : ApproxSearch.Evaluator k (Fin actions) (Fin signals)}
    (heval : ApproxSearch.Implements G game b u u' ε eval)
    (hv : G.Valid) (hanr : G.HasANR) (hRep : G.Represents game)
    (hrew : ∀ r, ∃ q, G.reward r = InputNumber.binary q) (hε : 0 < ε) (hε2 : ε < 1/2)
    {σ : FMProfile k (Fin actions) (Fin signals)} (j : Fin k)
    (hσ : ∀ i, (σ i).IsUBitRepresented u (b i) ∨ (σ i).IsUBitRepresented u' (b i)) :
    game.payoff σ j ≤ (eval σ j : ℝ) ∧ (eval σ j : ℝ) < game.payoff σ j + (ε : ℝ) / 3 :=
  approx_evaluator_sound_of h713 h714 k states actions signals rewards entries G game ε
    (max u u') σ j (eval σ j) hv hanr hRep hrew hε hε2 (heval σ j hσ)

end Eval

theorem update_mixed {k : ℕ} {A Sig : Type} [Fintype A] {σ : FMProfile k A Sig} {u u' : ℕ}
    {b : Fin k → ℕ} (hσ : FMProfile.IsUBitRepresented σ u b) (i : Fin k) {τ : FMStrategy A Sig}
    (hτ : τ.IsUBitRepresented u' (b i)) :
    ∀ l, (Function.update σ i τ l).IsUBitRepresented u (b l) ∨
      (Function.update σ i τ l).IsUBitRepresented u' (b l) := by
  intro l
  by_cases hl : l = i
  · subst hl; right; simpa using hτ
  · left; rw [Function.update_of_ne hl]; exact hσ l

/-! ### Lemma 7.15, Nash search -/

theorem lemma_7_15_nash_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.lemma_7_15_nash_stmt := by
  intro k
  obtain ⟨c5, e5, h5⟩ := lemma_7_5_nash hQE hS k
  obtain ⟨c6, e6, h6⟩ := lemma_7_6 hQE hS k
  refine ⟨c5 + c6 * 4 ^ e6, e5 + e6, ?_⟩
  intro states actions signals rewards entries G game b ε u u' L hv hanr hRep hrew hε hε2 hu hu'
  refine ⟨exists_implements h713 h714 b u u' ε hv hanr hRep hrew hε hε2, ?_⟩
  intro eval heval
  have hbd := fun {σ} j hσ => implements_bounds h713 h714 heval hv hanr hRep hrew hε hε2
    (σ := σ) j hσ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεR2 : (ε : ℝ) < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hε2
    simpa using this
  -- precision for Lemma 7.6 at threshold offset `3ε` and error `ε/3`
  have hL : G.inputSize b ![InputNumber.binary ε] = L := rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary (3 * ε)] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    refine le_trans ?_ hu'
    have h1 := bitSize_three_mul ε
    have h2 := ceil_logb_le ε hε
    have h3 : (InputNumber.binary ε).bitSize ≤ L := by
      rw [← hL, inputSize_single]; omega
    have h4 : G.inputSize b ![InputNumber.binary (3 * ε)] ≤ L + 2 := by
      rw [← hL, inputSize_single, inputSize_single]; omega
    calc c6 * (G.inputSize b ![InputNumber.binary (3 * ε)] + u +
          ⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (4 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 4 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ (c5 + c6 * 4 ^ e6) * (L + u + 1) ^ (e5 + e6) :=
          poly_mono (by omega) (by omega) le_rfl
  refine ⟨?_, ?_⟩
  · -- item 1: every output is a `3ε`-NE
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
      (InputNumber.binary (3 * ε)) (game.payoff σ j + 3 * ε) ((ε : ℝ) / 3) hv hRep hrew
      ⟨_, rfl⟩ (fun l _ => hσrep l)
      (Or.inr ⟨σ, j, hσrep, by simp [InputNumber.value]⟩) (by positivity) (by linarith)
      u' hu'6).1 ⟨σ' j, hσ' j, by rw [← hσ'eq]; linarith⟩
    refine ⟨j, τ, hτ, ?_⟩
    have hA := (hbd j (update_mixed hσrep j hτ)).1
    have hB := (hbd (σ := σ) j (fun l => Or.inl (hσrep l))).2
    have : ((7 / 3 : ℚ) * ε : ℝ) < ((eval (Function.update σ j τ) j - eval σ j : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · -- item 2: an `ε`-NE gives an accepting guess
    rintro ⟨σ0, hσ0⟩
    obtain ⟨σ, hσrep, hσnash⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary ε) hv hRep hrew ⟨ε, rfl⟩ hε u
      (le_trans (poly_mono (by omega) (by omega) le_rfl) hu) ⟨σ0, hσ0⟩
    refine ⟨σ, hσrep, ?_⟩
    rintro ⟨i, τ, hτ, hgt⟩
    have hle := hσnash.2 (Function.update σ i τ)
      (fun l => by
        by_cases hl : l = i
        · subst hl; simpa using hτ.1
        · rw [Function.update_of_ne hl]; exact (hσrep l).1)
      i (fun l hl => Function.update_of_ne hl _ _)
    have hA := (hbd i (update_mixed hσrep i hτ)).2
    have hB := (hbd (σ := σ) i (fun l => Or.inl (hσrep l))).1
    have : ((7 / 3 : ℚ) * ε : ℝ) < ((eval (Function.update σ i τ) i - eval σ i : ℚ) : ℝ) := by
      exact_mod_cast hgt
    push_cast at this
    simp only [InputNumber.value] at hle
    linarith

/-! ### Lemma 7.15, threshold search -/

theorem lemma_7_15_achieve_of (hQE : FMS.Hypotheses.QuantifierEliminationBound)
    (hS : FMS.Hypotheses.SamplePointBound) (h713 : Statements.lemma_7_13_stmt)
    (h714 : Statements.lemma_7_14_stmt) :
    Statements.lemma_7_15_achieve_stmt := by
  obtain ⟨c5, e5, h5⟩ := lemma_7_5_achieve hQE hS
  obtain ⟨c6, e6, h6⟩ := lemma_7_6 hQE hS 2
  refine ⟨c5 + c6 * 4 ^ e6, e5 + e6, ?_⟩
  intro states actions signals rewards entries G game b θ ε u u' L hv hanr hRep hzs hrew hε hε2
    hu hu'
  refine ⟨exists_implements h713 h714 b u u' ε hv hanr hRep hrew hε hε2, ?_⟩
  intro eval heval
  have hbd := fun {σ} j hσ => implements_bounds h713 h714 heval hv hanr hRep hrew hε hε2
    (σ := σ) j hσ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hεR2 : (ε : ℝ) < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hε2
    simpa using this
  have hL : G.inputSize b (decisionNumbers (InputNumber.binary θ) (InputNumber.binary ε)) = L :=
    rfl
  have hu'6 : c6 * (G.inputSize b ![InputNumber.binary (θ - 3 * ε)] + u +
      ⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ + 1) ^ e6 ≤ u' := by
    refine le_trans ?_ hu'
    have h1 := bitSize_sub_three_mul θ ε
    have h2 := ceil_logb_le ε hε
    have h3 : (InputNumber.binary ε).bitSize ≤ L := by
      rw [← hL, inputSize_decision]; omega
    have h4 : G.inputSize b ![InputNumber.binary (θ - 3 * ε)] ≤ 2 * L := by
      rw [← hL, inputSize_single, inputSize_decision]; omega
    calc c6 * (G.inputSize b ![InputNumber.binary (θ - 3 * ε)] + u +
          ⌈Real.logb 2 ((ε : ℝ) / 3)⁻¹⌉₊ + 1) ^ e6
        ≤ c6 * (4 * (L + u + 1)) ^ e6 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
      _ = c6 * 4 ^ e6 * (L + u + 1) ^ e6 := by rw [mul_pow]; ring
      _ ≤ (c5 + c6 * 4 ^ e6) * (L + u + 1) ^ (e5 + e6) :=
          poly_mono (by omega) (by omega) le_rfl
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
  · -- item 1: every output `3ε`-achieves `θ`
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
      (InputNumber.binary (θ - 3 * ε)) ((θ : ℝ) - 3 * ε) ((ε : ℝ) / 3) hv hRep hrew
      ⟨_, rfl⟩ (fun l hl => by
        fin_cases l
        · simpa using hσrep
        · exact absurd rfl hl)
      (Or.inl (by simp [InputNumber.value])) (by positivity) (by linarith)
      u' hu'6).2 ⟨π, hπ 1, by rw [hupd]; linarith⟩
    rw [hupd] at hτpay
    refine ⟨τ, hτ, ?_⟩
    have hB := (hbd 0 (hpair hσrep hτ)).2
    have : ((7 / 3 : ℚ) * ε : ℝ) < ((θ - eval ![σ, τ] 0 : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · -- item 2: an `ε`-achieving strategy gives an accepting guess
    rintro ⟨σ0, hσ0⟩
    obtain ⟨σ, hσrep, hσach⟩ := h5 states actions signals rewards entries G game b
      (InputNumber.binary θ) (InputNumber.binary ε) hv hRep hzs hrew ⟨θ, rfl⟩ ⟨ε, rfl⟩ hε u
      (le_trans (poly_mono (by omega) (by omega) le_rfl) hu) ⟨σ0, hσ0⟩
    obtain ⟨⟨π0, hπ0⟩, hσge⟩ := hσach
    refine ⟨σ, hσrep, ⟨π0, by simpa using hπ0 1⟩, ?_⟩
    rintro ⟨τ, hτ, hgt⟩
    have hle := hσge τ (hadm hσrep.1 hτ.1)
    have hA := (hbd 0 (hpair hσrep hτ)).1
    have : ((7 / 3 : ℚ) * ε : ℝ) < ((θ - eval ![σ, τ] 0 : ℚ) : ℝ) := by
      exact_mod_cast hgt
    push_cast at this
    simp only [InputNumber.value] at hle
    linarith

end FMS.Sec7

end
