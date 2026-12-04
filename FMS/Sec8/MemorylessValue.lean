module

public import FMS.Sec8.MemorylessBits
public import FMS.Sec7.MainTwo

/-!
# The nested Corollary 8.6 run of Corollary 8.7(2)

The proof of Corollary 8.7(2): the value estimate `z` of the rescaled game `G'` (rewards
divided by `s`) comes from an accepted run of the Corollary 8.6 search on the absorbing game
`H' = G'.discountInput Q`.

The absorbing game of `G'` is the absorbing game of `G` with rewards divided by `s`
(`discount_mapRewards`, definitional), so its payoffs are those of the absorbing game `h` of `G`
divided by `s` (`Sec7.payoff_scaled`). The semantic facts of Corollary 8.6 (`nash_facts`,
Shapley; Gillette's rate) are therefore used for the original `game`, and only rescaled here:

* `nested_exists`: `h'` has a `0`-equilibrium in `𝓑(1)`;
* `nested_close`: for a `d`-equilibrium `σH` of `h'` in `𝓑(1)` and an upper estimate `w` of its
  payoff with error below `d/9`, the rounded output `z` satisfies `|z - valM/s| < 3d`, provided
  the Gillette error `|valM - valD|` is at most `d/2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace FMS.Sec8.ZeroSum

open FMS FMS.FOR.ExFOR FMS.FOR.ExFOR.GameInput FMS.Sec7

variable {states actions signals rewards entries : ℕ}

theorem discount_mapRewards (G : GameInput 2 states actions signals rewards entries) (Q : ℕ)
    (s : ℚ) : (G.mapRewards fun q => q / s).discountInput Q =
      Statements.main2ScaledInput (G.discountInput Q) s := rfl

theorem memorylessInput_eq (G : GameInput 2 states actions signals rewards entries) (ε : ℚ) :
    G.memorylessInput ε = Statements.main2ScaledInput G (memorylessScale ε) := rfl

variable (G : GameInput 2 states actions signals rewards entries)
  (game : Game 2 (Fin states) (Fin actions) (Fin signals))
  (h h' : Game 2 (Fin (states + entries)) (Fin actions) (Fin signals)) (Q : ℕ) {s : ℚ}

theorem nested_exists (hs : 0 < s) (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents h)
    (hH' : (Statements.main2ScaledInput (G.discountInput Q) s).Represents h')
    (hZS : game.IsZeroSum) (hSh : Hypotheses.ShapleyDiscounted)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions) :
    ∃ σ, h'.IsEpsNashBounded (fun _ => 1) 0 σ := by
  obtain ⟨⟨σ0, hσ0⟩, -⟩ := nash_facts G game h Q hv hRep hH hZS hSh hSR hact
  refine ⟨σ0, ?_⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [nash_scaled hsR (fun σ j => payoff_scaled hH hH' σ j), zero_mul]
  exact hσ0

theorem nested_close (hs : 1 ≤ s) (hv : G.Valid) (hRep : G.Represents game)
    (hH : (G.discountInput Q).Represents h)
    (hH' : (Statements.main2ScaledInput (G.discountInput Q) s).Represents h')
    (hZS : game.IsZeroSum) (hSh : Hypotheses.ShapleyDiscounted)
    (hSR : game.SignalRevealsPublicObservation) (hact : 0 < actions)
    {d : ℚ} (hd : 0 < d)
    (hgill : |valM game - valD game (discountHazard Q)| ≤ (d : ℝ) / 2)
    (σH : FMProfile 2 (Fin actions) (Fin signals))
    (hNE : h'.IsEpsNashBounded (fun _ => 1) (d : ℝ) σH) (w : ℚ)
    (hw1 : h'.payoff σH 0 ≤ w) (hw2 : (w : ℝ) < h'.payoff σH 0 + (d : ℝ) / 9) :
    |((valueOutput d w).value : ℝ) - valM game / s| < 3 * d := by
  have hs0 : (0 : ℚ) < s := by linarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hpay := fun σ j => payoff_scaled (s := s) hH hH' σ j
  have hNE' := (nash_scaled hsR hpay _ _ σH).1 hNE
  obtain ⟨-, hNEv⟩ := nash_facts G game h Q hv hRep hH hZS hSh hSR hact
  have hc := hNEv σH _ hNE'
  rw [hpay] at hw1 hw2
  set p := h.payoff σH 0
  set vD := valD game (discountHazard Q)
  set vM := valM game
  -- rescale the two estimates
  have e1 : |p / s - vD / s| ≤ d := by
    rw [← sub_div, abs_div, abs_of_pos hsR, div_le_iff₀ hsR]; exact hc
  have e2 : |vM / s - vD / s| ≤ (d : ℝ) / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hsR, div_le_iff₀ hsR]
    have : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
    nlinarith [abs_nonneg (vM - vD)]
  -- rounding
  set t := valueOutputBits d
  have hfl := floorTo_value t w
  have ht : 1 / (2 : ℚ) ^ t ≤ d := by
    have h1 := le_two_pow_ceilLog₂ (1 / d)
    change 1 / d ≤ 2 ^ t at h1
    have h2 := (div_le_iff₀ hd).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have r1 : ((valueOutput d w).value : ℝ) ≤ w := by exact_mod_cast hfl.1
  have r2 : (w : ℝ) - d < (valueOutput d w).value := by
    have : w - d < (valueOutput d w).value := by
      have := hfl.2
      change w - 1 / 2 ^ t < (valueOutput d w).value at this
      linarith
    exact_mod_cast this
  rw [abs_le] at e1 e2
  rw [abs_lt]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor <;> linarith

end FMS.Sec8.ZeroSum

end
