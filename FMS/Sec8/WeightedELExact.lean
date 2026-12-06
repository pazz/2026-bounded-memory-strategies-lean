module

public import FMS.Sec8.BlockTransfer
public import FMS.Sec8.BlockSize
public import FMS.Sec8.WeightedELFormula
public import FMS.Sec8.WeightedELSize
public import FMS.Sec8.TailSolan

@[expose] public section

namespace FMS.Sec8

open FMS.FOR FMS.FOR.ExFOR FMS.Sec6 FMS.Statements

theorem wel_simInvariant {k states actions signals : ℕ}
    (game : Game k (Fin states) (Fin actions) (Fin signals)) (cond : Fin k → WELCondition) :
    SimInvariant (fun σ j => game.welPayoff σ j (cond j)) :=
  fun _ _ e i => tailPayoff_eq_of_simulation game e i _

private theorem inputSize_nash {k states actions signals rewards entries : ℕ}
    (G : GameInput k states actions signals rewards entries) (b : Fin k → ℕ)
    (ε : InputNumber) :
    G.inputSize b (decisionNumbers (.binary 0) ε) =
      G.inputSize b (fun _ : Fin 1 => ε) + 3 := by
  simp [GameInput.inputSize, decisionNumbers, List.ofFn_succ, InputNumber.bitSize]
  omega

theorem wel_transfer_exact_nash : wel_transfer_exact_nash_stmt := by
  intro k _
  let e := 40 * (2 * k + 1)
  let K := (30000000 * 2 ^ 40) * 4 ^ e
  refine ⟨3 * K ^ 2, 2 * e, ?_⟩
  intro states actions signals rewards entries G cond b ε
  let numbers := decisionNumbers (.binary 0) ε
  let extra := ∑ j, (cond j).size
  have hb := WeightedELSize.welBlock_bounds G numbers b cond
  have hc := BlockSize.coreBounds_mono G numbers b
    (Nat.pow_le_pow_left (by omega : G.inputSize b numbers +
      GameInput.stateCount (states := states) (signals := signals) b + 1 ≤
      G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b +
        extra + 1) 5) (coreBounds G numbers b)
  have hp := (BlockSize.nashSentence_size_le G b (G.welBlock cond b) (.binary 0) ε hc hb).trans
    (BlockSize.scale_le G b numbers extra)
  have hp' : (G.welNashSentence cond b (.binary 0) ε).size ≤
      K * (G.inputSize b (fun _ : Fin 1 => ε) + extra + 1) ^ e := by
    refine hp.trans ?_
    change _ * (G.inputSize b (decisionNumbers (.binary 0) ε) + extra + 1) ^ e ≤ _
    rw [inputSize_nash, show K = (30000000 * 2 ^ 40) * 4 ^ e from rfl, mul_assoc _ (4 ^ _), ← mul_pow]
    gcongr
    omega
  have hK : 2 ≤ K := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  obtain ⟨-, hsize, hint, hmatrix⟩ := final_bounds _ hK hp'
    (BlockSize.nashSentence_matrixDegree G b (G.welBlock cond b) (.binary 0) ε hb)
  refine ⟨hsize, hint, hmatrix, ?_, ?_⟩
  · rw [Formula.altDepth_clearDenominators]
    exact G.nashSentenceWith_altDepth_le b _ _ _
  · intro game hV hR _
    rw [Sentence.realize_clearDenominators]
    exact GNash.blockNash_iff hV (welBlock_correct hV hR cond b) (wel_simInvariant game cond)

set_option exponentiation.threshold 512 in
theorem wel_transfer_exact_achieve : wel_transfer_exact_achieve_stmt := by
  let K := 30000000 * 2 ^ 40
  refine ⟨3 * K ^ 2, 2 * (40 * (2 * 2 + 1)), ?_⟩
  intro states actions signals rewards entries G cond b θ ε
  let numbers := decisionNumbers θ ε
  let extra := ∑ j, (cond j).size
  have hb := WeightedELSize.welBlock_bounds G numbers b cond
  have hc := BlockSize.coreBounds_mono G numbers b
    (Nat.pow_le_pow_left (by omega : G.inputSize b numbers +
      GameInput.stateCount (states := states) (signals := signals) b + 1 ≤
      G.inputSize b numbers + GameInput.stateCount (states := states) (signals := signals) b +
        extra + 1) 5) (coreBounds G numbers b)
  have hp := (BlockSize.thresholdSentence_size_le G b (G.welBlock cond b) θ ε hc hb).trans
    (BlockSize.scale_le G b numbers extra)
  obtain ⟨-, hsize, hint, hmatrix⟩ := final_bounds (G.welThresholdSentence cond b θ ε)
    (K := K) (by norm_num [K]) hp
    (BlockSize.thresholdSentence_matrixDegree G b (G.welBlock cond b) θ ε hb)
  refine ⟨hsize, hint, hmatrix, ?_, ?_⟩
  · rw [Formula.altDepth_clearDenominators]
    exact G.thresholdSentenceWith_altDepth_le b _ _ _
  · intro game hV hR _
    rw [Sentence.realize_clearDenominators]
    exact GThr.blockThr_iff hV (welBlock_correct hV hR cond b) (wel_simInvariant game cond)

end FMS.Sec8

end
