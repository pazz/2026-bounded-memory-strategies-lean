module

public import FMS.Sec5.Procedure
public import FMS.Sec2.MeanPayoff

/-!
# Chain facts for the symbolic elimination of §6

The snapshots of the §6 elimination system are read as chains on one fixed state type: rows of
surviving states come from the snapshot, rows of deleted states are arbitrary. This file
provides the value-preservation facts used for each scheduled step on that fixed type.

* `expectedMPR_congr_support`: the value depends only on `P` and on the labels of edges.
* `eliminateStateFull`: state elimination on the full type (the eliminated state keeps its
  row, no other state enters it). It preserves the value of every other state
  (`expectedMPR_eliminateStateFull`), by comparing both chains' `eliminateState` with
  Lemma 5.10.
* `expectedMPR_terminal_of_succ`: the terminal formula when every successor of `s` other than
  `s` is absorbing (other, unreachable, states are unconstrained).
-/

@[expose] public section

namespace FMS.Sec6

open MeasureTheory Filter FMS.MarkovChain

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The expected mean-payoff ratio depends only on the transition matrix and on the labels of
edges (pairs with positive probability). -/
theorem expectedMPR_congr_support {M M' : MarkovChain S} (hP : M'.P = M.P)
    (hl : ∀ i j, 0 < M.P i j → M'.r i j = M.r i j ∧ M'.d i j = M.d i j) (s : S) :
    M'.expectedMPR s = M.expectedMPR s := by
  unfold expectedMPR
  rw [M.runMeasure_congr hP]
  refine integral_congr_ae ?_
  filter_upwards [M.ae_edge s] with ω hω
  have hR : ∀ N, M'.cumReward ω N = M.cumReward ω N := fun N =>
    Finset.sum_congr rfl fun i _ => (hl _ _ (hω i)).1
  have hD : ∀ N, M'.cumDuration ω N = M.cumDuration ω N := fun N =>
    Finset.sum_congr rfl fun i _ => (hl _ _ (hω i)).2
  simp only [MPR, hR, hD]

/-- State elimination on the full state type: rows other than `z` take the eliminated
probabilities and labels and no longer enter `z`; the row of `z` is kept. -/
noncomputable def eliminateStateFull (M : MarkovChain S) (z : S) (hz : M.P z z = 0) :
    MarkovChain S where
  P i j := if i = z then M.P z j else if j = z then 0 else M.stateElimProb z i j
  r i j := if i = z then M.r z j else M.stateElimLabel z M.r i j
  d i j := if i = z then M.d z j else M.stateElimLabel z M.d i j
  P_nonneg i j := by
    split_ifs
    · exact M.P_nonneg _ _
    · exact le_rfl
    · exact add_nonneg (M.P_nonneg i j) (mul_nonneg (M.P_nonneg i z) (M.P_nonneg z j))
  P_row_sum i := by
    by_cases hi : i = z
    · simp only [hi, ite_true]; exact M.P_row_sum z
    · simp only [hi, ite_false]
      rw [FMS.Sec5.sum_ne_add z]
      simp only [ite_true, add_zero]
      have h := (M.stateElimRow z hz ⟨i, hi⟩).sum_eq_one
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
      simp [j.property, stateElimRow]
  d_pos i j h := by
    by_cases hi : i = z
    · simp only [hi, ite_true] at h ⊢; exact M.d_pos z j h
    · by_cases hj : j = z
      · simp [hi, hj] at h
      · simp only [hi, hj, ite_false] at h ⊢
        exact (M.eliminateState z hz).d_pos ⟨i, hi⟩ ⟨j, hj⟩ h

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem eliminateStateFull_P_of_ne (M : MarkovChain S) {z : S} (hz : M.P z z = 0) {i : S}
    (hi : i ≠ z) (j : S) :
    (eliminateStateFull M z hz).P i j = if j = z then 0 else M.P i j + M.P i z * M.P z j := by
  simp [eliminateStateFull, hi, stateElimProb]

/-- `eliminateStateFull` preserves the value of every state other than `z`. -/
theorem expectedMPR_eliminateStateFull (M : MarkovChain S) {z : S} (hz : M.P z z = 0) {s : S}
    (hs : s ≠ z) : (eliminateStateFull M z hz).expectedMPR s = M.expectedMPR s := by
  set M' := eliminateStateFull M z hz
  have hz' : M'.P z z = 0 := by simp [M', eliminateStateFull, hz]
  have hPz (i : {i // i ≠ z}) : M'.P i z = 0 := by simp [M', eliminateStateFull, i.property]
  have hPij (i j : {i // i ≠ z}) : M'.P i j = M.stateElimProb z i j := by
    simp [M', eliminateStateFull, i.property, j.property]
  have hE := FMS.Sec5.lemma_5_10 S M z hz ⟨s, hs⟩
  have hE' := FMS.Sec5.lemma_5_10 S M' z hz' ⟨s, hs⟩
  rw [hE, hE']
  have hP : (M'.eliminateState z hz').P = (M.eliminateState z hz).P := by
    ext i j
    change M'.stateElimProb z i j = M.stateElimProb z i j
    simp [stateElimProb, hPz, hPij]
  refine expectedMPR_congr_support hP (fun i j hij => ?_) _
  change 0 < M.stateElimProb z i j at hij
  have hne : M.stateElimProb z i j ≠ 0 := hij.ne'
  have hlab (L L' : S → S → ℝ) (hL : ∀ a b : {i // i ≠ z}, L' a b = M.stateElimLabel z L a b) :
      M'.stateElimLabel z L' i j = M.stateElimLabel z L i j := by
    simp only [stateElimLabel, hPz, hPij, zero_mul, add_zero, stateElimProb]
    rw [hL, stateElimLabel]
    simp only [stateElimProb] at hne ⊢
    field_simp
  refine ⟨hlab M.r M'.r fun a b => ?_, hlab M.d M'.d fun a b => ?_⟩
  · simp [M', eliminateStateFull, a.property]
  · simp [M', eliminateStateFull, a.property]

/-- The terminal formula of §5.3 when every successor of `s` is absorbing. -/
theorem expectedMPR_terminal_of_succ (M : MarkovChain S) (s : S)
    (hsucc : ∀ j, 0 < M.P s j → M.IsAbsorbing j) :
    M.expectedMPR s = M.terminalValue s := by
  set g : S → ℝ := fun j => M.r j j / M.d j j
  have hae : ∀ᵐ ω ∂(M.runMeasure s), M.MPR ω = g (ω 1) := by
    filter_upwards [M.ae_zero s, M.ae_edge s] with ω h0 he
    have habs : M.IsAbsorbing (ω 1) := hsucc _ (by simpa [h0] using he 0)
    have hconst : ∀ n, 1 ≤ n → ω n = ω 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih =>
        by_contra hne
        have hedge := he n
        rw [ih] at hedge
        exact M.not_edge_of_absorbing habs hne hedge
    exact M.MPR_of_eventually_const hconst (M.d_pos _ _ (by rw [habs]; exact one_pos))
  have hint : M.expectedMPR s = ∑ j, M.P s j * g j := by
    rw [expectedMPR, integral_congr_ae hae]
    have h := M.integral_step s 0 (fun _ j => g j)
    simp only [zero_add] at h
    rw [h]
    have h0 : (fun ω : ℕ → S => ∑ j, M.P (ω 0) j * g j) =ᵐ[M.runMeasure s]
        fun _ => ∑ j, M.P s j * g j := by
      filter_upwards [M.ae_zero s] with ω h0 using by rw [h0]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  rw [hint, terminalValue]
  split_ifs with habs
  · rw [Finset.sum_eq_single s]
    · rw [habs, one_mul]
    · intro j _ hjs
      have := M.not_edge_of_absorbing habs hjs
      rw [Edge, not_lt] at this
      rw [le_antisymm this (M.P_nonneg s j), zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  · have h : M.P s s = 0 := by
      by_contra h
      exact habs (hsucc s (lt_of_le_of_ne (M.P_nonneg s s) (Ne.symm h)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), h, zero_mul, zero_add]

end FMS.Sec6

end
