module

public import FMS.Sec7.MainTwo
public import FMS.Defs.Applications.TailSearch

/-!
# Precision and arithmetic for rounded tail-payoff searches

The liminf and weighted Emerson–Lei searches use these inequalities to choose precisions and bound the approximation error.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8

open FMS FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Sec7

variable {k states actions signals rewards entries : ℕ}

/-! ### Scaling the payoff -/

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

theorem bitSize_sub_le (θ ε : ℚ) :
    (InputNumber.binary (θ - ε)).bitSize ≤
      2 * ((InputNumber.binary θ).bitSize + (InputNumber.binary ε).bitSize) + 4 := by
  have h1 : θ - ε = θ - 3 * (ε / 3) := by ring
  rw [h1]
  have := bitSize_sub_three_mul θ (ε / 3)
  have := bitSize_div_three ε
  omega

end FMS.Sec8

end
